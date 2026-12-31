/* vy_host.js — loads kernel.wasm and provides host imports.
 *
 * Two import modules:
 *   wasi_snapshot_preview1 — minimal WASI shim, just enough for wasi-libc.
 *                            NOT emscripten; ~8 functions, no file system.
 *   vy_host                — our custom imports driven by pl_* in the kernel.
 *
 * JSPI (JavaScript Promise Integration) is required: async imports are
 * wrapped with `new WebAssembly.Suspending(fn)` and `vy_main` is wrapped
 * with `WebAssembly.promising(fn)` so suspending imports can actually
 * suspend the wasm stack. Chrome 123+, Safari TP, Firefox Nightly (flag),
 * Node with `--experimental-wasm-stack-switching`.
 *
 * The kernel is linked reactor-style (-mexec-model=reactor equivalent via
 * --no-entry + --export=vy_main), so we call `_initialize()` first to run
 * any global ctors / TLS init, then `vy_main()` to run the app.
 *
 * Console output is mirrored into #log for visibility outside devtools. */

/* What the page has to say, set before this script (platform/browser/web/sim/sim.js; the test pages say nothing):
 *   wasm      a function: a promise of the system's bytes          (else <page>.wasm)
 *   pages     how many 64 KiB pages the system's own data takes    (else read out of the bytes)
 *   packed    the imports are in one module, "a" (tools/sim_pack.py)
 *   query     what a parameter is when the address does not say
 *   relay     false: no server to carry the network; the web by fetch() alone
 *   screen    the element the display goes into, and fit(canvas, width, height) its size on the page
 *   quiet     the system's log goes nowhere
 *   gate      a function(waits): sound waits for the first touch   (else a note at the page's top) */
const VY_PAGE = window.vyPage || {};
const logEl = document.getElementById('log');
window._vyLogTs = true;

// Mirror console.log / console.error into the on-page <pre>.
if (logEl) (function() {
  const fmt = (a) => {
    if (a instanceof Error) return a.stack || a.message || String(a);
    if (typeof a === 'string') return a;
    try { return JSON.stringify(a); } catch { return String(a); }
  };
  const mirror = (cls, orig) => (...args) => {
    const ts = window._vyLogTs ? `[${performance.now().toFixed(1)}ms] ` : '';
    const line = args.map(fmt).join(' ');
    const atBottom = logEl.scrollHeight - logEl.scrollTop <= logEl.clientHeight + 2;
    const span = document.createElement('span');
    if (cls) span.className = cls;
    span.textContent = ts + line + '\n';
    logEl.appendChild(span);
    if (atBottom) logEl.scrollTop = logEl.scrollHeight;
    orig.apply(console, ts ? [ts.trimEnd(), ...args] : args);
  };
  console.log = mirror('', console.log);
  console.error = mirror('err', console.error);
  console.warn  = mirror('err', console.warn);   // degradations must be visible on-page
})();

// Shared linear memory. Created once at boot (after the kernel bytes are
// fetched), kernel imports it, and any guest instantiated later imports it too.
// The initial size is DERIVED from the kernel module's __data_end export — the
// end of its static data, which INCLUDES the VY_HEAP_SIZE heap (a static .bss
// array; see platform/browser/src/main.c + tc.cmake). So it tracks VY_HEAP_SIZE
// automatically — no hand-maintained page count. (The memory-import *minimum* is
// useless for this: wasm-ld leaves it tiny under --import-memory.) 64 KiB pages.
const SHARED_MEM_FALLBACK_PAGES = 384;   // ~24 MiB — used only if __data_end can't be read
const SHARED_MEM_HEADROOM_PAGES = 32;    // +2 MiB slack (shadow stack + any runtime grow)
const SHARED_MEM_MAX_PAGES      = 4096;  // 256 MiB cap
let   sharedMem = null;                  // assigned in boot, once kernel bytes are known

// Read the kernel module's __data_end (end of static data, incl. the heap array)
// straight from the wasm binary, and return the 64 KiB-page count needed to hold
// it. Returns null if it can't be determined (caller falls back).
function wasmStaticFootprintPages(bytes) {
  const u8 = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  if (u8.length < 8 || u8[0] !== 0x00 || u8[1] !== 0x61 || u8[2] !== 0x73 || u8[3] !== 0x6d) return null;
  let p = 8;  // magic(4) + version(4)
  const leb = () => { let r = 0, s = 0, b; do { b = u8[p++]; r |= (b & 0x7f) << s; s += 7; } while (b & 0x80); return r >>> 0; };
  let importedGlobals = 0;
  const globalInit = [];   // i32.const init value per DEFINED global (null if not a plain const)
  const exports = [];      // [name, globalIndex] for exported globals
  while (p < u8.length) {
    const id = u8[p++];
    const size = leb();
    const end = p + size;
    if (id === 2) {                       // imports — count imported globals (index-space offset)
      const n = leb();
      for (let i = 0; i < n; i++) {
        const mlen = leb(); p += mlen;    // module name (read len, THEN skip — `p += leb()`
        const flen = leb(); p += flen;    // field name   is wrong: p is read before leb() advances it)
        const kind = u8[p++];
        if (kind === 0)      { leb(); }                                          // func: typeidx
        else if (kind === 1) { p++; const f = u8[p++]; leb(); if (f & 1) leb(); }  // table: elemtype + limits
        else if (kind === 2) { const f = u8[p++]; leb(); if (f & 1) leb(); }       // memory: limits
        else if (kind === 3) { p += 2; importedGlobals++; }                        // global: valtype + mut
        else if (kind === 4) { p++; leb(); }                                       // tag: attribute + typeidx (setjmp)
        else return null;
      }
    } else if (id === 6) {                // globals — capture each init's i32.const value
      const n = leb();
      for (let i = 0; i < n; i++) {
        p++; p++;                         // valtype + mutability
        const op = u8[p++];
        const v = leb();                  // const/index immediate
        globalInit.push(op === 0x41 ? v : null);
        if (u8[p] === 0x0b) p++;          // end of init expr
      }
    } else if (id === 7) {                // exports — find the __data_end global
      const n = leb();
      for (let i = 0; i < n; i++) {
        const l = leb(); let nm = '';
        for (let j = 0; j < l; j++) nm += String.fromCharCode(u8[p + j]);
        p += l;
        const kind = u8[p++];
        const idx = leb();
        if (kind === 3) exports.push([nm, idx]);
      }
    }
    p = end;
  }
  const e = exports.find(([nm]) => nm === '__data_end');
  if (!e) return null;
  const bytesEnd = globalInit[e[1] - importedGlobals];
  if (bytesEnd == null) return null;
  return Math.ceil(bytesEnd / 65536);
}

// UTF-8 decoder used to read NUL-agnostic byte ranges out of linear memory.
const dec = new TextDecoder();

// Memory views. wasi-libc's malloc can call memory.grow() at any time,
// which detaches the prior ArrayBuffer and makes cached Uint8Array/DataView
// views throw. We re-validate at every use — `mem()` returns a view backed
// by the current ArrayBuffer, cheap when not grown (same buffer reference)
// and correct when it has. Do not stash the result across suspensions.
let _mem8 = null;   // lazily bound once sharedMem exists (created at boot)
let _memDV = null;

function mem()  { if (!_mem8  || _mem8.buffer  !== sharedMem.buffer) _mem8  = new Uint8Array(sharedMem.buffer); return _mem8; }
function memDV(){ if (!_memDV || _memDV.buffer !== sharedMem.buffer) _memDV = new DataView (sharedMem.buffer); return _memDV; }

// Kept for callers that want to force-rebind explicitly (no-op with the
// lazy-revalidating helpers but safe to call).
function bindMemory() { mem(); memDV(); }

function readStr(ptr, len) {
  return dec.decode(mem().subarray(ptr, ptr + len));
}

/*----------------------------------------------------------------------------
 * wasi_snapshot_preview1 — minimal shim.
 *
 * wasi-libc routes stdout/stderr through fd_write (fd=1,2). Its srand seed
 * goes through clock_time_get. proc_exit is called on main() return (only
 * if main reaches __wasi_proc_exit; in reactor mode we don't hit this).
 * Other entries stub to ENOSYS-ish returns.
 *--------------------------------------------------------------------------*/

const ENOSYS = 52;

const wasi_preview1 = {
  fd_write(fd, iovs, iovs_len, nwritten_out) {
    let total = 0;
    const chunks = [];
    for (let i = 0; i < iovs_len; i++) {
      const p = memDV().getUint32(iovs + i * 8, true);
      const n = memDV().getUint32(iovs + i * 8 + 4, true);
      chunks.push(readStr(p, n));
      total += n;
    }
    const s = chunks.join('');
    if (fd === 2) console.error(s.replace(/\n$/, ''));
    else          console.log(s.replace(/\n$/, ''));
    memDV().setUint32(nwritten_out, total, true);
    return 0;
  },

  clock_time_get(id, _precision, out) {
    // id 0 = realtime (ms since epoch), 1 = monotonic. Both in ns.
    const ms = (id === 0) ? Date.now() : performance.now();
    memDV().setBigUint64(out, BigInt(Math.floor(ms * 1e6)), true);
    return 0;
  },

  random_get(ptr, len) {
    crypto.getRandomValues(mem().subarray(ptr, ptr + len));
    return 0;
  },

  proc_exit(code) {
    const msg = `[proc_exit ${code}]`;
    (code === 0 ? console.log : console.error)(msg);
    throw new WebAssembly.RuntimeError(msg);
  },

  environ_sizes_get(cnt_out, bufsz_out) {
    memDV().setUint32(cnt_out, 0, true);
    memDV().setUint32(bufsz_out, 0, true);
    return 0;
  },
  environ_get() { return 0; },

  args_sizes_get(cnt_out, bufsz_out) {
    memDV().setUint32(cnt_out, 0, true);
    memDV().setUint32(bufsz_out, 0, true);
    return 0;
  },
  args_get() { return 0; },

  // Unused fd ops — stub so any stray printf path doesn't abort the link.
  fd_close:       () => 0,
  fd_seek:        () => 0,
  fd_read:        () => 0,
  fd_fdstat_get:  () => 0,
  fd_prestat_get: () => ENOSYS,
  fd_prestat_dir_name: () => ENOSYS,
};

/*----------------------------------------------------------------------------
 * vy_host — kernel's pl_* hooks route through here.
 *--------------------------------------------------------------------------*/

/* Feature-detect JSPI up front so failures are obvious instead of
 * mysterious "function signature mismatch" errors at call time. */
const JSPI_OK = typeof WebAssembly.Suspending === 'function'
             && typeof WebAssembly.promising === 'function';
if (!JSPI_OK) {
  console.error('[vy_host] JSPI missing. Needs Chrome 123+, Safari TP, or Node with --experimental-wasm-stack-switching.');
  console.error('  async imports (sleep_async, block_for_events_async, http_get_async) will throw.');
}

// Helper — mark a zero-arg-or-more async JS fn as a suspending wasm import.
const susp = (fn) => JSPI_OK ? new WebAssembly.Suspending(fn) : fn;

/*----------------------------------------------------------------------------
 * Event queue.
 *
 * Kernel calls block_for_events_async(timeout_ms) to idle. We race the
 * timeout against a promise that resolves the moment `pushEvent` is called
 * from outside. The pending-count + resolver pair lets events queued while
 * no one is waiting still wake the next call — no lost-wakeup races.
 *
 * External API: window.vyHost.pushEvent(payload) — call from anywhere
 * (devtools, DOM listeners, fetch callbacks, other scripts).
 *--------------------------------------------------------------------------*/

const eventState = {
  // Payloads are stored as Uint8Array after coercion at push time, in FIFO
  // order. Each push bumps `pending` once; each pl_next_event drain shifts
  // off one entry and decrements `pending`. `wakers` holds Promise
  // resolvers for any block_for_events_async calls currently parked.
  pending: 0,
  wakers: [],
  payloads: [],
};

const enc = new TextEncoder();

// Coerce whatever the caller passed to pushEvent into a byte-array
// payload that pl_next_event can copy directly.
function coercePayload(x) {
  if (x === undefined || x === null) return new Uint8Array(0);
  if (x instanceof Uint8Array) return x;
  if (x instanceof ArrayBuffer) return new Uint8Array(x);
  if (ArrayBuffer.isView(x)) {
    return new Uint8Array(x.buffer, x.byteOffset, x.byteLength);
  }
  if (typeof x === 'string') return enc.encode(x);
  // Objects / numbers / booleans → JSON bytes. Lets callers push structured
  // payloads without caring about serialization.
  return enc.encode(JSON.stringify(x));
}

function wakeOne() {
  if (eventState.wakers.length === 0) return;
  const r = eventState.wakers.shift();
  r();
}

function vyPushEvent(payload) {
  eventState.pending++;
  eventState.payloads.push(coercePayload(payload));
  wakeOne();
}

/*----------------------------------------------------------------------------
 * Peer-instance guest state.
 *
 * Each instantiation gets a small integer handle the kernel passes back
 * on subsequent calls. Function lookups return a per-instance index; the
 * resolved JS function (wrapped with WebAssembly.promising) is cached
 * so each call is O(1). Instances are never freed in phase-2a.
 *--------------------------------------------------------------------------*/

const guestState = {
  nextHandle: 1,
  instances: new Map(),   // handle -> { instance, fns: [] }
};

// ---------------------------------------------------------------------
// Shared LEB128 readers (used by picRewrite below).
// ---------------------------------------------------------------------

function readUleb(u8, p) {
  let v = 0, shift = 0, b;
  do { b = u8[p++]; v |= (b & 0x7f) << shift; shift += 7; } while (b & 0x80);
  return [v >>> 0, p];
}
function readSleb(u8, p) {
  let v = 0, shift = 0, b;
  do {
    b = u8[p++];
    v |= (b & 0x7f) << shift;
    shift += 7;
  } while (b & 0x80);
  if (shift < 32 && (b & 0x40)) v |= (-1) << shift;
  return [v | 0, p];
}

// =====================================================================
// Runtime PIC rewriter — meta-free multi-instance relocation.
//
// To place the same compiled guest at N different bases in one shared
// linear memory, the naive approach shifts every baked address — which
// needs the linker's reloc metadata to know WHICH immediates are
// addresses.  This instead rewrites the module so every memory access
// becomes `$base + addr`, where `$base` is an appended immutable i32
// global set to this instance's base.  No reloc sections needed — it
// works on a plain `.wasm` (and harmlessly on a relocs `.wasm`,
// ignoring the unused reloc/linking customs, which it strips).
//
//   - loads  (0x28..0x35): address is top-of-stack → prepend
//       `global.get $base; i32.add`.
//   - stores (0x36..0x3e): stack is [addr, value] → lift value into a
//       typed scratch local, base-add the addr, push value back.
//   - bulk   (memory.copy/fill/init): address operands aren't on top →
//       pop the trailing operands to scratch locals, base-add the
//       dst (and src for copy), push back.  data-segment src offset
//       (memory.init) and len/val get NO base.
//   - data segments are passive-ified; placement is returned so the
//       host writes the bytes at `base + K` (mirrors the kernel's
//       shared-memory model).
//   - __stack_pointer (the unique mutable i32 global) is rewritten to
//       `newSpInit` — the compact RELATIVE stack top from the loader's
//       lean-style estimate — so the shadow stack lands at the top of the
//       reserved region (the per-access base-add does the rest).  Pass
//       newSpInit=0 for guests with no shadow stack to leave SP untouched.
//
// Returns { bytes, placements:[{K, bytes}] }.  Cost: one extra add per
// access — which collapses into the load/store addressing mode on a JIT
// (measured ~0% on V8, since $base is immutable) — in exchange for a
// single plain artifact and no reloc metadata.  See memory:
// project_browser_runtime_pic_direction.
// =====================================================================
function picEncU(v){v>>>=0;const o=[];do{let x=v&0x7f;v>>>=7;if(v)x|=0x80;o.push(x);}while(v);return o;}
function picEncS(v){const o=[];let more=1;while(more){let x=v&0x7f;v>>=7;if((v===0&&!(x&0x40))||(v===-1&&(x&0x40)))more=0;else x|=0x80;o.push(x);}return o;}
const PIC_VALTYPES = new Set([0x7f,0x7e,0x7d,0x7c,0x7b,0x70,0x6f]);

// Advance past one instruction's immediates; returns the index just past it.
function picSkipInstr(b,p,op){
  if(op>=0x45&&op<=0xc4) return p;                              // numeric/test/cvt/sign-ext
  if(op===0x00||op===0x01||op===0x05||op===0x0b||op===0x0f||op===0x1a||op===0x1b||op===0xd1) return p;
  if(op===0x02||op===0x03||op===0x04){const bt=b[p];if(bt===0x40||PIC_VALTYPES.has(bt))return p+1;return readSleb(b,p)[1];}
  if(op===0x0c||op===0x0d) return readUleb(b,p)[1];
  if(op===0x0e){let n;[n,p]=readUleb(b,p);for(let i=0;i<=n;i++)p=readUleb(b,p)[1];return p;}
  if(op===0x10) return readUleb(b,p)[1];
  if(op===0x11){p=readUleb(b,p)[1];return readUleb(b,p)[1];}
  if(op===0x1c){let n;[n,p]=readUleb(b,p);return p+n;}
  if(op>=0x20&&op<=0x26) return readUleb(b,p)[1];
  if(op>=0x28&&op<=0x3e){p=readUleb(b,p)[1];return readUleb(b,p)[1];}  // loads/stores: align, offset
  if(op===0x3f||op===0x40) return p+1;
  if(op===0x41||op===0x42) return readSleb(b,p)[1];
  if(op===0x43) return p+4;
  if(op===0x44) return p+8;
  if(op===0xd0) return p+1;
  if(op===0xd2) return readUleb(b,p)[1];
  if(op===0xfc){let s;[s,p]=readUleb(b,p);
    if(s<=7)return p;
    if(s===8){p=readUleb(b,p)[1];return p+1;}
    if(s===9)return readUleb(b,p)[1];
    if(s===10)return p+2;
    if(s===11)return p+1;
    if(s>=12&&s<=17){p=readUleb(b,p)[1];if(s===12||s===14)p=readUleb(b,p)[1];return p;}
    throw new Error('picRewrite: unknown 0xfc sub '+s);
  }
  if(op===0xfd) throw new Error('picRewrite: SIMD (0xfd) unsupported');
  if(op===0xfe) throw new Error('picRewrite: atomics (0xfe) unsupported');
  throw new Error('picRewrite: unknown opcode 0x'+op.toString(16));
}
function picSections(b){let p=8;const s=[];while(p<b.length){const id=b[p++];let sz;[sz,p]=readUleb(b,p);s.push({id,start:p,end:p+sz});p+=sz;}return s;}

function picRewrite(srcBytes, base, newSpInit){
  newSpInit = newSpInit >>> 0;
  const b = new Uint8Array(srcBytes), secs = picSections(b);
  const find = id => secs.find(s => s.id === id);
  const typeSec=find(1), funcSec=find(3), impSec=find(2), globSec=find(6), codeSec=find(10), dataSec=find(11);
  // A Code section is required (something must reference the base we append);
  // a Global section is NOT — hand-written testsuite memory modules (e.g.
  // endianness) have a memory but no globals, so we synthesise one below to
  // hold $base.  Compiled guests always carry a __stack_pointer global.
  if(!codeSec) throw new Error('picRewrite: module needs a Code section');
  const pushAll=(d,s)=>{for(let i=0;i<s.length;i++)d.push(s[i]);};

  // Type section: param count per functype (to size scratch-local indices).
  const nparams=[]; { let p=typeSec.start,n;[n,p]=readUleb(b,p);
    for(let i=0;i<n;i++){p++;let np;[np,p]=readUleb(b,p);p+=np;let nr;[nr,p]=readUleb(b,p);p+=nr;nparams.push(np);} }
  const funcTypes=[]; { let p=funcSec.start,n;[n,p]=readUleb(b,p);for(let i=0;i<n;i++){let t;[t,p]=readUleb(b,p);funcTypes.push(t);} }
  // imported globals shift the appended global's index
  let impGlobals=0; if(impSec){let p=impSec.start,n;[n,p]=readUleb(b,p);
    for(let i=0;i<n;i++){let l;[l,p]=readUleb(b,p);p+=l;[l,p]=readUleb(b,p);p+=l;const k=b[p++];
      if(k===0)p=readUleb(b,p)[1];else if(k===1){const fl=b[p++];p=readUleb(b,p)[1];if(fl===1)p=readUleb(b,p)[1];}
      else if(k===2){const fl=b[p++];p=readUleb(b,p)[1];if(fl===1)p=readUleb(b,p)[1];}else if(k===3){p+=2;impGlobals++;}}}
  const existingGlobals = globSec ? readUleb(b, globSec.start)[0] : 0;
  const baseIdx = impGlobals + existingGlobals;             // index of the appended $base
  const GET=i=>[0x20,...picEncU(i)], SET=i=>[0x21,...picEncU(i)], BADD=[0x23,...picEncU(baseIdx),0x6a];
  const storeScratch=(op,sb)=>{
    if(op===0x36||op===0x3a||op===0x3b)return sb+0;            // i32 stores
    if(op===0x37||op===0x3c||op===0x3d||op===0x3e)return sb+2; // i64 stores
    if(op===0x38)return sb+3;                                  // f32.store
    return sb+4;                                               // f64.store
  };

  // Global section: rewrite __stack_pointer's init to newSpInit (the compact
  // RELATIVE stack top — base is added at access, so the shadow stack lands
  // at the top of the reserved region, matching lean / the old reloc patcher)
  // and append the immutable i32 $base = base.  __stack_pointer is the unique
  // mutable i32 global with an i32.const init; rewrite the first such one.
  const globalPayload=[]; pushAll(globalPayload, picEncU(existingGlobals+1));
  let spDone=false;
  if(globSec){
    let gp = readUleb(b, globSec.start)[1];         // skip the count → first global
    for(let i=0;i<existingGlobals;i++){
      const start=gp, vt=b[gp], mut=b[gp+1], op=b[gp+2];
      let q=gp+3;                                  // walk past the init expr to its 0x0b
      if(op===0x41||op===0x42) q=readSleb(b,q)[1]; // i32/i64.const
      else if(op===0x23) q=readUleb(b,q)[1];       // global.get
      else if(op===0x43) q+=4;                     // f32.const
      else if(op===0x44) q+=8;                     // f64.const
      else { while(q<globSec.end && b[q]!==0x0b) q++; }
      if(newSpInit>0 && !spDone && vt===0x7f && mut===1 && op===0x41){
        globalPayload.push(vt,mut,0x41); pushAll(globalPayload, picEncS(newSpInit|0)); globalPayload.push(0x0b);
        spDone=true;
      } else {
        pushAll(globalPayload, b.slice(start, q+1));  // copy verbatim incl 0x0b
      }
      gp=q+1;
    }
  }
  pushAll(globalPayload, [0x7f,0x00,0x41, ...picEncS(base|0), 0x0b]);

  // Code section: base-add every memory access.
  let cp=codeSec.start, fcount;[fcount,cp]=readUleb(b,cp);
  const codePayload=[]; pushAll(codePayload, picEncU(fcount));
  for(let i=0;i<fcount;i++){
    let sz;[sz,cp]=readUleb(b,cp);const bodyEnd=cp+sz; let p=cp;
    let lg;[lg,p]=readUleb(b,p);const groups=[];let declared=0;
    for(let g=0;g<lg;g++){let c;[c,p]=readUleb(b,p);const t=b[p++];groups.push([c,t]);declared+=c;}
    const sb = nparams[funcTypes[i]] + declared;              // first scratch local index
    const out=[]; let q=p;
    while(q<bodyEnd){const op=b[q];const nx=picSkipInstr(b,q+1,op);
      if(op>=0x28&&op<=0x35){ pushAll(out,BADD); for(let k=q;k<nx;k++)out.push(b[k]); }
      else if(op>=0x36&&op<=0x3e){ const sv=storeScratch(op,sb);
        pushAll(out,SET(sv)); pushAll(out,BADD); pushAll(out,GET(sv)); for(let k=q;k<nx;k++)out.push(b[k]); }
      else if(op===0xfc){const sub=readUleb(b,q+1)[0];
        if(sub===11){pushAll(out,SET(sb));pushAll(out,SET(sb+1));pushAll(out,BADD);pushAll(out,GET(sb+1));pushAll(out,GET(sb));pushAll(out,[0xfc,0x0b,b[q+2]]);}
        else if(sub===10){pushAll(out,SET(sb));pushAll(out,SET(sb+1));pushAll(out,BADD);pushAll(out,GET(sb+1));pushAll(out,BADD);pushAll(out,GET(sb));pushAll(out,[0xfc,0x0a,b[q+2],b[q+3]]);}
        else if(sub===8){let pp=q+2,di;[di,pp]=readUleb(b,pp);const m=b[pp];pushAll(out,SET(sb));pushAll(out,SET(sb+1));pushAll(out,BADD);pushAll(out,GET(sb+1));pushAll(out,GET(sb));pushAll(out,[0xfc,0x08,...picEncU(di),m]);}
        else for(let k=q;k<nx;k++)out.push(b[k]);
      }
      // memory.grow (0x40 <memidx>) → drop; i32.const -1.  A guest must not
      // grow the kernel's shared memory: it isn't the guest's to resize, and
      // a real grow would detach every host view mid-call.  Returning -1 is
      // the spec's "grow failed" result and matches the lean interpreter
      // (which doesn't support grow either), so the browser mirrors lean on
      // nop's as-memory.grow cases instead of crashing.  memory.size (0x3f)
      // is left as-is; no module in the subset asserts on it.
      else if(op===0x40){ pushAll(out,[0x1a,0x41,0x7f]); }
      else for(let k=q;k<nx;k++)out.push(b[k]);
      q=nx;
    }
    const locals=[]; pushAll(locals, picEncU(groups.length+4));
    for(const [c,t] of groups){pushAll(locals,picEncU(c));locals.push(t);}
    pushAll(locals,[...picEncU(2),0x7f, ...picEncU(1),0x7e, ...picEncU(1),0x7d, ...picEncU(1),0x7c]);  // i32x2,i64,f32,f64 scratch
    const body=[]; pushAll(body,locals); pushAll(body,out);
    pushAll(codePayload, picEncU(body.length)); pushAll(codePayload, body);
    cp=bodyEnd;
  }

  // Data section: passive-ify active segments; record (K, bytes) for the host.
  const placements=[]; let dataPayload=null;
  if(dataSec){let dp=dataSec.start,dn;[dn,dp]=readUleb(b,dp);dataPayload=[];pushAll(dataPayload,picEncU(dn));
    for(let i=0;i<dn;i++){let fl;[fl,dp]=readUleb(b,dp);let K=0;
      if(fl===0||fl===2){if(fl===2)dp=readUleb(b,dp)[1];if(b[dp++]!==0x41)throw new Error('picRewrite: non-const data offset');[K,dp]=readSleb(b,dp);if(b[dp++]!==0x0b)throw new Error('picRewrite: no end in data offset');}
      let sz;[sz,dp]=readUleb(b,dp);const seg=b.slice(dp,dp+sz);dp+=sz;
      if(fl===0||fl===2)placements.push({K,bytes:Array.from(seg)});
      pushAll(dataPayload,picEncU(1)); pushAll(dataPayload,picEncU(seg.length)); pushAll(dataPayload,seg);
    }
  }

  // Reassemble — dropping now-stale `linking` / `reloc.*` custom sections.
  // The transform shifts code offsets, so any reloc metadata is invalid;
  // the engine ignores customs, but stripping keeps the module clean and
  // makes picRewrite work identically on a plain OR a relocs `.wasm`.
  const out=[0,0x61,0x73,0x6d,1,0,0,0];
  let globalsEmitted = !!globSec;
  const emitGlobalSec = () => { out.push(6); pushAll(out,picEncU(globalPayload.length)); pushAll(out,globalPayload); globalsEmitted=true; };
  for(const s of secs){
    if(s.id===0){
      let nl,np;[nl,np]=readUleb(b,s.start);
      const nm=String.fromCharCode.apply(null, b.slice(np,np+nl));
      if(nm==='linking' || nm.slice(0,6)==='reloc.') continue;
    }
    // Module had no Global section: synthesise one (just $base) in canonical
    // id order — i.e. right before the first section that must follow Global
    // (id > 6: export, start, element, code, data, …).
    if(!globalsEmitted && s.id>6) emitGlobalSec();
    let payload;
    if(s.id===6)payload=globalPayload; else if(s.id===10)payload=codePayload;
    else if(s.id===11&&dataPayload)payload=dataPayload; else payload=b.slice(s.start,s.end);
    out.push(s.id); pushAll(out,picEncU(payload.length)); pushAll(out,payload);
  }
  if(!globalsEmitted) emitGlobalSec();                 // only id≤6 sections present → append
  return { bytes: Uint8Array.from(out), placements };
}

// Convert a module's DEFINED memory into an `(import "env" "memory" …)` so it
// can run through the shared-memory PIC path (picRewrite).  Used to feed the
// official WebAssembly testsuite modules (which define their own memory)
// through picRewrite for compliance coverage.  No-op when the module has no
// Memory section (already imports memory, or is memory-less).  Index-safe:
// adding a memory import doesn't touch the function/global/table index spaces,
// and memidx 0 stays the (now-imported) memory.
function patchMemoryToImport(srcBytes){
  const b = new Uint8Array(srcBytes), secs = picSections(b);
  const memSec = secs.find(s => s.id === 5);
  if(!memSec) return srcBytes;                       // no defined memory → nothing to do
  const pushAll=(d,s)=>{for(let i=0;i<s.length;i++)d.push(s[i]);};
  // read the single memory's limits (count + flags + min [+ max])
  let p=memSec.start, mcount;[mcount,p]=readUleb(b,p);
  const flags=b[p++]; let min;[min,p]=readUleb(b,p); let max=0;
  if(flags&1){[max,p]=readUleb(b,p);}
  // synthesise the import entry: "env" "memory" mem <limits>
  const entry=[3,0x65,0x6e,0x76, 6,0x6d,0x65,0x6d,0x6f,0x72,0x79, 0x02, flags];
  pushAll(entry, picEncU(min)); if(flags&1) pushAll(entry, picEncU(max));
  // rebuild the Import section (id 2): prepend the memory import
  const impSec=secs.find(s=>s.id===2);
  const importPayload=[];
  if(impSec){ let ip=impSec.start,ic;[ic,ip]=readUleb(b,ip);
    pushAll(importPayload, picEncU(ic+1)); pushAll(importPayload, entry); pushAll(importPayload, b.slice(ip, impSec.end));
  } else { pushAll(importPayload, picEncU(1)); pushAll(importPayload, entry); }
  // reassemble: drop Memory (id 5), replace/insert Import (id 2) in id order
  const out=[0,0x61,0x73,0x6d,1,0,0,0]; let inserted=!!impSec;
  for(const s of secs){
    if(s.id===5) continue;                            // drop defined Memory
    if(s.id===2){ out.push(2); pushAll(out,picEncU(importPayload.length)); pushAll(out,importPayload); continue; }
    if(!inserted && s.id!==0 && s.id>=3){ out.push(2); pushAll(out,picEncU(importPayload.length)); pushAll(out,importPayload); inserted=true; }
    out.push(s.id); pushAll(out,picEncU(s.end-s.start)); pushAll(out, b.slice(s.start, s.end));
  }
  if(!inserted){ out.push(2); pushAll(out,picEncU(importPayload.length)); pushAll(out,importPayload); }
  return Uint8Array.from(out);
}

// True if the module owns or imports a linear memory (a defined Memory
// section, id 5, or a memory import, kind 2, in the Import section).
// Memory-less modules — e.g. the pure-arithmetic testsuite modules, which are
// hand-written WAT with no memory and no shadow stack — have nothing to
// base-add and no Global section for picRewrite to append `$base` to, so the
// caller instantiates them as-is instead of running them through picRewrite.
function picModuleHasMemory(srcBytes){
  const b = new Uint8Array(srcBytes), secs = picSections(b);
  if(secs.find(s => s.id === 5)) return true;            // defined Memory section
  const impSec = secs.find(s => s.id === 2);
  if(!impSec) return false;
  let p=impSec.start, n;[n,p]=readUleb(b,p);             // walk imports (mirrors picRewrite)
  for(let i=0;i<n;i++){
    let l;[l,p]=readUleb(b,p);p+=l;[l,p]=readUleb(b,p);p+=l;const k=b[p++];
    if(k===2) return true;                               // memory import
    if(k===0)p=readUleb(b,p)[1];                         // func: typeidx
    else if(k===1){const fl=b[p++];p=readUleb(b,p)[1];if(fl===1)p=readUleb(b,p)[1];} // table
    else if(k===3){p+=2;}                                // global: valtype + mut
  }
  return false;
}

/*----------------------------------------------------------------------------
 * vy_host import table.
 *--------------------------------------------------------------------------*/

// Line-buffered stdout shim. The kernel writes its own newlines via
// vy_printf → pl_stdout_write and may issue partial writes (chunked
// printf, no-newline writes mid-line, etc.). Browser console.log always
// appends a '\n', so doing one console.log per write either swallows
// kernel-managed line endings or doubles them. Instead we accumulate
// bytes in a buffer and only flush a console.log call at each '\n'
// boundary — preserving the kernel's exact newline semantics. The
// trailing partial line stays in the buffer until the next write
// supplies its terminator (so a kernel printf without '\n' shows up
// only once the next one arrives, same as Unix line-buffered stdout).
let _log_buf = '';
let _canvas_ctx = null;

// Framebuffer pixels per CSS pixel (display_point_scale): 1 = a pixel per CSS pixel (the browser doubles it on
// a 2x screen); the screen's ratio = the framebuffer drawn at its density, shown pixel for pixel.
let _canvas_pt_scale = 1;
function _canvas_css_size(canvas) {
  if (VY_PAGE.fit) { VY_PAGE.fit(canvas, canvas.width / _canvas_pt_scale, canvas.height / _canvas_pt_scale); return; }
  if (_canvas_pt_scale > 1) {
    canvas.style.width  = (canvas.width  / _canvas_pt_scale) + 'px';
    canvas.style.height = (canvas.height / _canvas_pt_scale) + 'px';
  } else {
    canvas.style.width  = '';
    canvas.style.height = '';
  }
}


// Pointer state — written by canvas event listeners, read each frame by C.
const _ptr = { x: -1, y: -1, down: false, did_press: false, sx: 0, sy: 0, pending_up: false };
// Contacts: every pointer down on the canvas (fingers, a pen, the mouse
// button) in a slot 1..5 by its pointerId -- the kernel's tracker
// (vy_touch_track_update, pl_display_canvas.c) turns them into touches[] and
// the pointer. A pointer that went up before any frame saw it down stays one
// more poll (seen), so a tap shorter than a frame still presses. _ptr keeps
// the hover position (a mouse's, a pen's above the glass; -1 none: a finger
// has no hover, so a touch clears it) and the wheel.
// The device's motion (DeviceMotion), for the system's simulated sensor (kernel/peri/sensor, VY_SNS_SIM):
// accelerationIncludingGravity as mg, rotationRate as milli-degrees a second, in the screen's frame (the
// device's natural frame turned by screen.orientation.angle). Needs a secure context (localhost is one; a phone
// on a LAN address is not) and, on iOS, DeviceMotionEvent.requestPermission() from a tap (asked at the first
// press). iOS reports gravity with the opposite sign: flipped back here.
const _motion = { have: false, a: [0, 0, 1000], g: [0, 0, 0], on: false };
function _motion_rot(x, y) {
  const ang = (screen.orientation && screen.orientation.angle) || window.orientation || 0;
  switch (((ang % 360) + 360) % 360) {
    case 90:  return [y, -x];
    case 180: return [-x, -y];
    case 270: return [-y, x];
    default:  return [x, y];
  }
}
function _motion_event(e) {
  const ios = /iPhone|iPad|iPod/.test(navigator.userAgent) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1);
  const ag = e.accelerationIncludingGravity, rr = e.rotationRate;
  if (ag && ag.x != null) {
    const k = (ios ? -1 : 1) * 1000 / 9.80665;
    const [x, y] = _motion_rot(ag.x * k, ag.y * k);
    _motion.a = [Math.round(x), Math.round(y), Math.round(ag.z * k)];
    _motion.have = true;
  }
  if (rr && rr.alpha != null) {
    const [x, y] = _motion_rot((rr.beta || 0) * 1000, (rr.gamma || 0) * 1000);   // beta about x, gamma about y
    _motion.g = [Math.round(x), Math.round(y), Math.round((rr.alpha || 0) * 1000)];
  }
}
function _motion_listen() {
  if (_motion.on || typeof window.DeviceMotionEvent === 'undefined') return;
  const start = () => { if (!_motion.on) { _motion.on = true; window.addEventListener('devicemotion', _motion_event); } };
  if (typeof DeviceMotionEvent.requestPermission === 'function') {   // iOS: only from a user gesture
    window.addEventListener('pointerdown', () => {
      DeviceMotionEvent.requestPermission().then((r) => { if (r === 'granted') start(); }).catch(() => {});
    }, { once: true });
  } else {
    start();
  }
}
const _touch = new Map();   // pointerId -> { slot, x, y, seen, up }
const _touch_list = [];     // the contacts as the last poll listed them
function _touch_slot() {
  for (let s = 1; s <= 5; s++) { let used = false; for (const t of _touch.values()) if (t.slot === s) used = true; if (!used) return s; }
  return 0;
}
// A trackpad gesture stands in for two fingers, as on posix (pl_display_metal.m):
// two contacts about the cursor, _gest.d px either side at _gest.a radians,
// spread by the pinch and turned by the rotation as it goes; they lift (one
// poll with none) when it ends, and the pointers are the contacts again.
// Chrome, Edge and Firefox send a pinch as wheel events with ctrlKey, with no
// end (GEST_IDLE_MS without one ends it), and never a rotation: there, a
// scroll with the Option (Alt) key held turns the pair instead (GEST_TURN_PX
// of scrolling a degree, clockwise for down or right), and pinch and turn are
// one gesture. Safari sends gesturestart / gesturechange / gestureend with the
// scale and the rotation since the start. A pointer down (the mouse button, a
// finger) is the contact there is: no gesture then, as a trackpad cannot click
// and pinch at once. Over the canvas the page's own pinch zoom is held off.
const GEST_D0 = 40, GEST_IDLE_MS = 150, GEST_TURN_PX = 4;
const _gest = { on: false, lift: false, d: GEST_D0, a: 0, x: 0, y: 0, safari: false, timer: null };
function _gest_begin(x, y) {
  _gest.on = true; _gest.lift = false; _gest.d = GEST_D0; _gest.a = 0; _gest.x = x; _gest.y = y;
}
function _gest_end() {
  if (_gest.timer) { clearTimeout(_gest.timer); _gest.timer = null; }
  if (_gest.on) _gest.lift = true;
  _gest.on = false; _gest.safari = false;
}
const _gest_clamp = (d) => Math.max(4, Math.min(400, d));
let _ptr_listeners = null;

// Keyboard state — a small per-frame queue of {code, bytes, len, down} drained
// by the C side into display->input.keys[] (mirrors the posix Metal mapping).
// `code` is a VY_KEY_* value for special keys, 0 for printable text; `bytes`
// packs up to 4 UTF-8 bytes LE with `len` set. Capacity matches
// VY_INPUT_KEY_QUEUE (8) in kernel/peri/vy_input.h.
const _keys = [];
let _key_listener = null;
let _keyup_listener = null;
const _key_enc = new TextEncoder();
// Browser e.key → VY_KEY_* (kernel/peri/vy_input.h).
const _VYKEY = {
  ArrowLeft: 0x25, ArrowRight: 0x27, ArrowUp: 0x26, ArrowDown: 0x28,
  Tab: 9, Home: 0x24, PageUp: 0x21, PageDown: 0x22, ContextMenu: 0x5D,
  Enter: 13, Backspace: 8, Escape: 27,
};
// Browser e.key → VY_KEYBIT_* (held-key bitmap; mirrors kernel/peri/vy_input.h).
const _VYKEYBIT = {
  ArrowLeft: 1 << 0, ArrowRight: 1 << 1, ArrowUp: 1 << 2, ArrowDown: 1 << 3,
  ' ': 1 << 4, Spacebar: 1 << 4, Enter: 1 << 5, Escape: 1 << 6, Backspace: 1 << 7,
};
let _keymask = 0;   // currently-held keys (set on keydown, cleared on keyup)
const _flush_complete_lines = (chunk) => {
  _log_buf += chunk;
  let nl;
  while ((nl = _log_buf.indexOf('\n')) !== -1) {
    console.log(_log_buf.slice(0, nl));
    _log_buf = _log_buf.slice(nl + 1);
  }
};

// --- WebAudio state (pl_audio_webaudio.c). One output stream per page. ---
let _audio = null;

function _audio_resume() {
  if (_audio && _audio.ctx.state === 'suspended') _audio.ctx.resume();
}

// --- Flash partitions (platform/browser/src/flash_ops.c): linear-memory
//     image + debounced OPFS write-back. A tab kill between snapshots is a
//     power cut, which the storage formats tolerate by design (NOR write
//     ordering + shadow-protocol compaction), so every snapshot is a valid
//     crash state. Without OPFS this degrades to memory-only (warn once). ---
const _fparts = [];
const _FPART_DEBOUNCE_MS = 500;
const _drops = [];     /* canvas file drops → pl_drop queue */
let   _dropSeq = 0;    /* monotonic id → stable pl_drop handles */

// --- SD-card images (pl_blockdev.c). The browser has no SD hardware, so an
//     image reaches the kernel at the vy_blockdev seam, as posix's
//     sdcard.img does. Registry: name -> Blob (a File is a Blob), or a URL
//     string fetched to a Blob the first time the kernel opens that name.
//     Sources today: `?sdcard=<url>` (registered as "sdcard.img", the name
//     the shell mounts) and `vyRegisterSdImage(name, blobOrUrl)` from
//     page script. Nothing registered -> the kernel shows "No SD card".
//     Reads slice the Blob per request, so a large File-backed image is
//     never held in memory. Read-only. ---
const _sdImages = new Map();   /* name -> Blob | url string */
const _sdOpen   = [];          /* handle -> Blob, null once closed */
function vyRegisterSdImage(name, blobOrUrl) {
  _sdImages.set(String(name), blobOrUrl);
  console.log(`vy_host: SD image '${name}' registered`);
}
if (typeof globalThis !== 'undefined') globalThis.vyRegisterSdImage = vyRegisterSdImage;
if (typeof window !== 'undefined' && window.location && window.location.search) {
  const _sdUrl = new URLSearchParams(window.location.search).get('sdcard');
  if (_sdUrl) vyRegisterSdImage('sdcard.img', _sdUrl);
}
let _fpartWarned = false;
function _fpartOPFS() {
  if (navigator.storage && navigator.storage.getDirectory) {
    return navigator.storage.getDirectory();
  }
  if (!_fpartWarned) {
    _fpartWarned = true;
    console.warn('vy_host: OPFS unavailable — flash partitions are memory-only this session');
  }
  return null;
}
let _fpartGone = false;                     // erased: nothing of this session is written over it
async function _fpartPersist(p) {
  p.dirty = false;
  if (_fpartGone) return;
  const rootP = _fpartOPFS();
  if (!rootP) return;
  const root = await rootP;
  const fh = await root.getFileHandle(p.name, { create: true });
  const w  = await fh.createWritable();          // commits atomically on close
  await w.write(mem().slice(p.base, p.base + p.size)); // snapshot out of wasm memory
  await w.close();
  console.log(`vy_host: fpart '${p.name}' persisted (${p.size} bytes → OPFS)`);
}
function _fpartSchedule(p) {
  if (p.timer) return;
  p.timer = setTimeout(() => {
    p.timer = 0;
    _fpartPersist(p).catch(e => console.error('vy_host: fpart persist failed:', e));
  }, _FPART_DEBOUNCE_MS);
}
window.addEventListener('pagehide', () => {
  for (const p of _fparts) {
    if (!p) continue;
    if (p.timer) { clearTimeout(p.timer); p.timer = 0; }
    if (p.dirty) _fpartPersist(p).catch(() => {});   // best-effort on teardown
  }
});

// ── CLI ⇄ xterm.js bridge (kernel/cli/vy_transport_xterm.c) ──────────────────
// xterm.js is lazy-loaded from a CDN on the FIRST cli_term_write, so only the text
// shell wasm pulls it in; other targets never touch it. Output → term.write;
// keystrokes (term.onData) queue here and the kernel drains them via cli_term_read.
let _cliTerm = null, _cliLoading = false, _cliBuf = '';
const _cliIn = [];
function _cliEnsureTerm() {
  if (_cliTerm || _cliLoading) return;
  _cliLoading = true;
  const base = 'https://cdn.jsdelivr.net/npm/xterm@5.3.0';
  const css = document.createElement('link');
  css.rel = 'stylesheet'; css.href = base + '/css/xterm.css';
  document.head.appendChild(css);
  const js = document.createElement('script');
  js.src = base + '/lib/xterm.js';
  js.onload = () => {
    const wrap = document.createElement('div');
    wrap.id = 'vy-term';
    wrap.style.cssText = 'flex:1;min-height:0;padding:6px;background:#000;overflow:hidden;';
    (document.getElementById('content') || document.body).appendChild(wrap);
    _cliTerm = new Terminal({
      convertEol: false, cursorBlink: true, scrollback: 2000,
      fontFamily: 'ui-monospace, Menlo, Consolas, monospace', fontSize: 13,
      theme: { background: '#000', foreground: '#ddd' },
    });
    _cliTerm.open(wrap);
    _cliTerm.focus();
    _cliTerm.onData(d => { const e = enc.encode(d); for (let i = 0; i < e.length; i++) _cliIn.push(e[i]); });
    if (_cliBuf) { _cliTerm.write(_cliBuf); _cliBuf = ''; }
    console.log('vy_host: xterm.js terminal ready');
  };
  js.onerror = () => console.error('vy_host: failed to load xterm.js from CDN');
  document.head.appendChild(js);
}

/*----------------------------------------------------------------------------
 * Network: the kernel's IPv4 datagrams over a WebSocket to the relay
 * (tools/browser_relay.js), one per binary message each way; the relay NATs
 * them to the internet (platform/browser/src/pl_wsnet.c is the kernel's side).
 * The relay: ?net=<ws(s) url>, else /net on the host that served the page (the
 * relay serves it too); none from file:// or with ?net=0. A dropped socket
 * reconnects (1 s, doubling to 30 s): the kernel's TCP sees a lossy link.
 *--------------------------------------------------------------------------*/
const netState = { url: null, ws: null, state: 0, rx: [], retry: 0, timer: null };
const NET_RX_MAX = 2048;                  // datagrams held for the kernel (beyond: dropped, TCP resends)
const NET_TX_BUFFERED_MAX = 4 << 20;      // bytes queued on the socket before sends are refused

function netUrl() {
  const q = (typeof location !== 'undefined' && location.search) ? new URLSearchParams(location.search).get('net') : null;
  if (q === '0' || q === 'off') return null;
  if (q) return q;
  if (typeof location === 'undefined' || VY_PAGE.relay === false) return null;
  if (location.protocol === 'http:')  return `ws://${location.host}/net`;
  if (location.protocol === 'https:') return `wss://${location.host}/net`;
  return null;                            // file:// -- no relay
}
function netConnect() {
  netState.timer = null;
  let ws;
  try { ws = new WebSocket(netState.url); } catch (e) { console.warn('[vy_host] net: ' + e); return netRetry(); }
  ws.binaryType = 'arraybuffer';
  netState.ws = ws;
  netState.state = 1;
  ws.onopen = () => { netState.state = 2; netState.retry = 0; console.log('[vy_host] net: connected to ' + netState.url); wakeOne(); };
  ws.onmessage = (ev) => {
    if (typeof ev.data === 'string') return;
    if (netState.rx.length < NET_RX_MAX) netState.rx.push(new Uint8Array(ev.data));
    wakeOne();
  };
  ws.onclose = (ev) => {
    if (netState.ws !== ws) return;
    netState.ws = null;
    netState.state = 0;
    console.warn(`[vy_host] net: the relay closed (${ev.code}${ev.reason ? ': ' + ev.reason : ''})`);
    if (ev.code === 4002) return;         // the visitor's daily quota: tries would be refused until it resets
    netRetry();
  };
  ws.onerror = () => {};                  // onclose follows
}
function netRetry() {
  if (netState.timer) return;
  const ms = Math.min(30000, 1000 << Math.min(netState.retry++, 5));
  netState.timer = setTimeout(netConnect, ms);
}

/*----------------------------------------------------------------------------
 * Files from the web, by fetch() (platform/browser/src/pl_http_fetch.c): what
 * the browser lets a page read -- its own server's files, and those of servers
 * that say others may. A body waits here until the kernel reads it.
 *--------------------------------------------------------------------------*/
const _web = new Map();
let   _webSeq = 0;
const _webOff = typeof location !== 'undefined' && /[?&]net=(0|off)(&|$)/.test(location.search);
const NO_SIZE = 0xFFFFFFFF;
function webOpen(url, init) {
  const w = { state: 0, status: 0, size: NO_SIZE, head: null, parts: [], at: 0, n: 0, ac: new AbortController() };
  _web.set(++_webSeq, w);
  (async () => {
    try {
      const r = await fetch(url, Object.assign({ signal: w.ac.signal, credentials: 'omit', referrerPolicy: 'no-referrer' }, init));
      // A size is believed only of a file that came as it is: one that was packed for the way has the packed one's.
      const len = r.type === 'basic' && !r.headers.get('content-encoding') ? r.headers.get('content-length') : null;
      const part = /\/(\d+)$/.exec(r.headers.get('content-range') || '');
      if (r.status === 206) { if (part) w.size = +part[1]; }
      else if (len !== null && /^\d+$/.test(len)) w.size = +len;
      w.head = r.headers;
      w.status = r.status;
      w.state = 1;
      wakeOne();
      for (const rd = r.body && r.body.getReader(); rd;) {
        const { done, value } = await rd.read();
        if (done) break;
        w.parts.push(value);
        w.n += value.length;
        wakeOne();
      }
      w.state = 2;
    } catch (e) {
      w.state = 3;
    }
    wakeOne();
  })();
  return _webSeq;
}
function webTake(w, to) {                    // as many of the waiting bytes as `to` holds
  let n = 0;
  while (n < to.length && w.parts.length) {
    const p = w.parts[0], k = Math.min(p.length - w.at, to.length - n);
    to.set(p.subarray(w.at, w.at + k), n);
    n += k;
    w.at += k;
    if (w.at === p.length) { w.parts.shift(); w.at = 0; }
  }
  w.n -= n;
  return n;
}
function webEnd(id) {
  const w = _web.get(id);
  if (!w) return;
  _web.delete(id);
  if (w.state < 2) w.ac.abort();
}

const vy_host = {
  now_ms()  { return performance.now(); },
  wall_ms() { return Date.now(); },
  tz_min()  { return -new Date().getTimezoneOffset(); },   // the page's zone, minutes east of UTC
  reboot()  { location.reload(); },

  // The page URL's query parameter `name` (?app=Maps), NUL-terminated into out: its length, or -1.
  query(name_ptr, name_len, out_ptr, cap) {
    if (typeof location === 'undefined') return -1;
    const name = readStr(name_ptr, name_len);
    const v = new URLSearchParams(location.search).get(name) ?? (VY_PAGE.query || {})[name] ?? null;
    if (v === null) return -1;
    const b = enc.encode(v).subarray(0, Math.max(0, (cap >>> 0) - 1));
    const m = mem();
    m.set(b, out_ptr >>> 0);
    m[(out_ptr >>> 0) + b.length] = 0;
    return b.length;
  },

  // --- Network (pl_wsnet.c): see netState above. ---
  net_open() {
    netState.url = netUrl();
    if (!netState.url) return VY_PAGE.relay === false && !_webOff ? -2 : -1;
    if (!netState.ws && !netState.timer) netConnect();
    return 0;
  },
  net_send(ptr, len) {
    const ws = netState.ws;
    if (!ws || ws.readyState !== 1) return -1;
    if (ws.bufferedAmount > NET_TX_BUFFERED_MAX) return -2;
    ws.send(mem().slice(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));
    return len;
  },
  net_recv(ptr, cap) {
    const p = netState.rx.shift();
    if (!p) return 0;
    if (p.length > (cap >>> 0)) return -1;
    mem().set(p, ptr >>> 0);
    return p.length;
  },
  net_pending() { return netState.rx.length; },
  net_state()   { return netState.state; },

  // --- Files from the web (pl_http_fetch.c): see webOpen above. ---
  web_get(url_ptr, len, from) {
    if (_webOff) return -1;
    return webOpen(readStr(url_ptr, len), from >>> 0 ? { headers: { Range: `bytes=${from >>> 0}-` } } : {});
  },
  web_look(id, out) {
    const w = _web.get(id);
    if (!w) return 3;
    const dv = memDV();
    dv.setUint32(out >>> 0, w.status, true);
    dv.setUint32((out >>> 0) + 4, w.size, true);
    dv.setUint32((out >>> 0) + 8, w.n, true);
    return w.state;
  },
  web_read(id, ptr, n) {
    const w = _web.get(id);
    return w ? webTake(w, mem().subarray(ptr >>> 0, (ptr >>> 0) + (n >>> 0))) : 0;
  },
  web_end(id) { webEnd(id); },

  log_write(ptr, len) {
    if (VY_PAGE.quiet) return;
    _flush_complete_lines(readStr(ptr, len));
  },

  // text shell over xterm.js
  cli_term_write(ptr, len) {
    const s = readStr(ptr, len);
    _cliEnsureTerm();
    if (_cliTerm) _cliTerm.write(s); else _cliBuf += s;
  },
  cli_term_read(ptr, max) {
    let n = 0; const m = mem(); const base = ptr >>> 0;
    while (n < max && _cliIn.length) m[base + n++] = _cliIn.shift();
    return n;
  },

  // --- Audio (WebAudio) imports. Used by pl_audio_webaudio.c. ---

  // Returns the context's real sample rate (may differ from the request),
  // or 0 when WebAudio is unavailable. block_frames must be a power of two
  // in [256, 16384] (ScriptProcessor rule; the C side sends 2048).
  audio_open(sample_rate, block_frames) {
    try {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (!AC) return 0;
      let ctx;
      try { ctx = new AC({ sampleRate: sample_rate >>> 0 }); }
      catch (e) { ctx = new AC(); } // UA refused the rate — use its default
      // ScriptProcessor runs on the main thread, which is idle while
      // vy_main sits JSPI-suspended — each block re-enters the wasm via
      // the vy_audio_pull export to drain the kernel's PCM ring.
      const sp = ctx.createScriptProcessor(block_frames >>> 0, 0, 2);
      sp.onaudioprocess = (e) => {
        const out = e.outputBuffer;
        const n   = out.length;
        const L   = out.getChannelData(0);
        const R   = out.getChannelData(1);
        const pull = exportsRef && exportsRef.vy_audio_pull;
        const ptr  = pull ? (pull(n * 4) >>> 0) : 0;
        if (!ptr) { L.fill(0); R.fill(0); return; }
        const s16 = new Int16Array(sharedMem.buffer, ptr, n * 2);
        for (let i = 0; i < n; i++) {
          L[i] = s16[2 * i]     / 32768;
          R[i] = s16[2 * i + 1] / 32768;
        }
      };
      _audio = { ctx, sp, connected: false };
      return ctx.sampleRate | 0;
    } catch (e) {
      console.warn('[vy_host] audio_open failed:', e);
      return 0;
    }
  },

  audio_start() {
    if (!_audio || _audio.connected) return;
    _audio.sp.connect(_audio.ctx.destination);
    _audio.connected = true;
    // Autoplay policy: contexts created outside a user gesture start
    // 'suspended'. Try immediately, else resume on the first interaction.
    // A sample-clocked app simply pauses until then, so make the gate
    // visible — a console hint alone reads as a mysterious startup gap.
    _audio_resume();
    if (_audio.ctx.state === 'suspended' && VY_PAGE.gate) {
      const ctx = _audio.ctx;
      VY_PAGE.gate(true);
      ctx.addEventListener('statechange', () => { if (ctx.state === 'running') VY_PAGE.gate(false); });
      window.addEventListener('pointerdown', _audio_resume, { once: true });
      window.addEventListener('keydown',     _audio_resume, { once: true });
    } else if (_audio.ctx.state === 'suspended') {
      console.log('[vy_host] audio waiting for a user gesture — click/tap the page');
      const ov = document.createElement('div');
      ov.id = 'vy-audio-gate';
      ov.textContent = '🔊 click anywhere to enable audio';
      ov.style.cssText = [
        'position:fixed', 'top:8px', 'left:50%', 'transform:translateX(-50%)',
        'z-index:1000', 'background:#c0392b', 'color:#fff', 'padding:6px 14px',
        'border-radius:6px', 'font:13px sans-serif', 'cursor:pointer',
      ].join(';');
      document.body.appendChild(ov);
      _audio.ctx.addEventListener('statechange', () => {
        if (_audio && _audio.ctx.state === 'running') {
          const el = document.getElementById('vy-audio-gate');
          if (el) el.remove();
        }
      });
      window.addEventListener('pointerdown', _audio_resume, { once: true });
      window.addEventListener('keydown',     _audio_resume, { once: true });
    }
  },

  audio_stop() {
    if (_audio && _audio.connected) {
      _audio.sp.disconnect();
      _audio.connected = false;
    }
  },

  audio_close() {
    if (!_audio) return;
    if (_audio.connected) _audio.sp.disconnect();
    _audio.ctx.close().catch(() => {});
    _audio = null;
  },

  // --- Display (canvas) imports. Used by pl_display_canvas.c / gui_display. ---

  // The screen's device pixels per CSS pixel, x1000 (vy_display_host_scale).
  display_dpr() {
    const r = (typeof window !== 'undefined' && window.devicePixelRatio) ? window.devicePixelRatio : 1;
    return Math.round(Math.max(1, r) * 1000);
  },
  // Framebuffer pixels per CSS pixel for the canvas, x1000 (vy_display_set_point_scale): a framebuffer
  // drawn at the screen's density shows at its CSS size, pixel for pixel.
  display_point_scale(milli) {
    _canvas_pt_scale = Math.max(1, (milli >>> 0) / 1000);
    const c = (typeof document !== 'undefined') ? document.getElementById('vy-canvas') : null;
    if (c) _canvas_css_size(c);
  },

  display_open(w, h) {
    // Wrap canvas in a positioned container so the fullscreen button can
    // be absolutely positioned over the top-right corner.
    let wrap = document.getElementById('vy-canvas-wrap');
    let canvas = document.getElementById('vy-canvas');
    if (!wrap) {
      wrap = document.createElement('div');
      wrap.id = 'vy-canvas-wrap';
      canvas = document.createElement('canvas');
      canvas.id = 'vy-canvas';
      wrap.appendChild(canvas);

      // File drops → install queue (pl_drop backend: drop_poll/drop_take).
      canvas.addEventListener('dragover', (e) => { e.preventDefault(); });
      canvas.addEventListener('drop', async (e) => {
        e.preventDefault();
        for (const f of e.dataTransfer.files) {
          if (_drops.length >= 16) break;
          const bytes = new Uint8Array(await f.arrayBuffer());
          _drops.push({ id: ++_dropSeq, name: f.name, bytes });
          console.log(`vy_host: drop queued '${f.name}' (${bytes.length} bytes)`);
        }
      });

      const fsBtn = document.createElement('button');
      fsBtn.id = 'vy-fs-btn';
      fsBtn.title = 'Fullscreen';
      fsBtn.textContent = '⛶';
      fsBtn.style.cssText = [
        'padding:1px 5px;font-size:14px;line-height:1',
        'background:rgba(255,255,255,0.08);color:#ddd',
        'border:1px solid #444;border-radius:4px',
        'cursor:pointer;vertical-align:middle',
      ].join(';');
      fsBtn.addEventListener('click', () => {
        const el = document.fullscreenElement ? null : wrap;
        if (el) el.requestFullscreen().catch(() => {});
        else document.exitFullscreen().catch(() => {});
      });
      const banner = document.getElementById('banner');
      if (banner) banner.append(' · ', fsBtn);

      // Scale canvas to fill the screen on fullscreen change.
      const onFullscreenChange = () => {
        if (document.fullscreenElement === wrap) {
          const sw = wrap.clientWidth, sh = wrap.clientHeight;
          const scale = Math.min(sw / canvas.width, sh / canvas.height);
          canvas.style.width  = Math.round(canvas.width  * scale) + 'px';
          canvas.style.height = Math.round(canvas.height * scale) + 'px';
        } else {
          _canvas_css_size(canvas);   // its CSS size again (points, not pixels, at the screen's density)
        }
      };
      wrap.addEventListener('fullscreenchange', onFullscreenChange);

      if (VY_PAGE.screen) VY_PAGE.screen.appendChild(wrap);
      else document.getElementById('content').insertBefore(wrap, document.getElementById('log'));
    }
    canvas.width  = w >>> 0;
    canvas.height = h >>> 0;
    _canvas_css_size(canvas);
    canvas.style.touchAction = 'none'; // every finger is ours: the shell's two-finger scroll, an app's pinch
    _canvas_ctx = canvas.getContext('2d');

    // Attach pointer listeners — scaled to canvas logical pixels.
    const toCanvasPos = (e) => {
      const r = canvas.getBoundingClientRect();
      return {
        x: Math.max(0, Math.min((w >>> 0) - 1, Math.round((e.clientX - r.left) * (w >>> 0) / r.width))),
        y: Math.max(0, Math.min((h >>> 0) - 1, Math.round((e.clientY - r.top)  * (h >>> 0) / r.height))),
      };
    };
    const onMove   = (e) => {
      e.preventDefault(); e.stopPropagation();
      const p = toCanvasPos(e);
      const t = _touch.get(e.pointerId);
      if (t) { t.x = p.x; t.y = p.y; }
      if (e.pointerType === 'mouse' || (!t && e.pointerType !== 'touch')) { _ptr.x = p.x; _ptr.y = p.y; }
    };
    const onDown   = (e) => {
      e.preventDefault(); e.stopPropagation();
      const p = toCanvasPos(e);
      if (!_touch.has(e.pointerId)) {
        const slot = _touch_slot();
        if (slot) _touch.set(e.pointerId, { slot, x: p.x, y: p.y, seen: false, up: false });
      }
      if (e.pointerType === 'mouse') { _ptr.x = p.x; _ptr.y = p.y; }
      else if (e.pointerType === 'touch') { _ptr.x = -1; _ptr.y = -1; }   // no hover where a finger leaves
      _ptr.down = true; _ptr.did_press = true;   // kept for the imports below; the tracker decides the pointer
      try { canvas.setPointerCapture(e.pointerId); } catch (_) {}
    };
    const onUp     = (e) => {   // pointerup and pointercancel alike: the contact lifts
      e.preventDefault(); e.stopPropagation();
      const p = toCanvasPos(e);
      const t = _touch.get(e.pointerId);
      if (t) { t.x = p.x; t.y = p.y; if (t.seen) _touch.delete(e.pointerId); else t.up = true; }
      if (e.pointerType === 'mouse') { _ptr.x = p.x; _ptr.y = p.y; }
      _ptr.pending_up = true;
    };
    const onLeave  = ()  => { if (!_ptr.down && _touch.size === 0) { _ptr.x = -1; _ptr.y = -1; } };
    const onWheel  = (e) => {
      e.preventDefault(); e.stopPropagation();   // the page neither scrolls nor zooms under the canvas
      if (!e.ctrlKey && !e.altKey) { _ptr.sx -= e.deltaX / 15; _ptr.sy -= e.deltaY / 15; return; }
      // a pinch (ctrl + the wheel) spreads or closes the gesture's two contacts
      // about the cursor; a scroll with Option held turns them
      if (_gest.safari || _touch.size > 0) return;
      const p = toCanvasPos(e);
      if (!_gest.on) _gest_begin(p.x, p.y);
      else { _gest.x = p.x; _gest.y = p.y; }
      const k = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? 400 : 1;   // lines, pages: as pixels
      if (e.ctrlKey) _gest.d = _gest_clamp(_gest.d * Math.exp(-e.deltaY * k / 100));
      else _gest.a += (e.deltaX + e.deltaY) * k / GEST_TURN_PX * Math.PI / 180;
      if (_gest.timer) clearTimeout(_gest.timer);
      _gest.timer = setTimeout(_gest_end, GEST_IDLE_MS);
    };
    const gestPos = (e) => (typeof e.clientX === 'number') ? toCanvasPos(e)
      : { x: _ptr.x >= 0 ? _ptr.x : (w >>> 1), y: _ptr.y >= 0 ? _ptr.y : (h >>> 1) };
    const onGestStart  = (e) => {   // Safari: a trackpad's pinch or rotation begins
      e.preventDefault();
      if (_touch.size > 0) return;   // fingers on a touch screen: their own contacts carry them
      if (_gest.timer) { clearTimeout(_gest.timer); _gest.timer = null; }
      const p = gestPos(e);
      _gest_begin(p.x, p.y);
      _gest.safari = true;
    };
    const onGestChange = (e) => {
      e.preventDefault();
      if (!_gest.on || !_gest.safari) return;
      _gest.d = _gest_clamp(GEST_D0 * (e.scale || 1));
      _gest.a = (e.rotation || 0) * Math.PI / 180;   // degrees since the start, clockwise positive
      const p = gestPos(e);
      _gest.x = p.x; _gest.y = p.y;
    };
    const onGestEnd    = (e) => { e.preventDefault(); if (_gest.safari) _gest_end(); };
    canvas.addEventListener('pointermove',   onMove,  { passive: false });
    canvas.addEventListener('pointerdown',   onDown,  { passive: false });
    canvas.addEventListener('pointerup',     onUp,    { passive: false });
    canvas.addEventListener('pointercancel', onUp,    { passive: false });
    canvas.addEventListener('pointerleave',  onLeave);
    canvas.addEventListener('wheel',         onWheel, { passive: false });
    canvas.addEventListener('gesturestart',  onGestStart,  { passive: false });
    canvas.addEventListener('gesturechange', onGestChange, { passive: false });
    canvas.addEventListener('gestureend',    onGestEnd,    { passive: false });
    _ptr_listeners = { canvas, onMove, onDown, onUp, onLeave, onWheel, onGestStart, onGestChange, onGestEnd };
    _motion_listen();   // the device's motion for the simulated sensor

    // Keyboard — global keydown so arrows/space reach the focused guest even
    // though the canvas isn't focusable. Map special keys to VY_KEY_*, encode
    // printable keys to UTF-8 bytes, and swallow only the keys we consume so
    // the page doesn't scroll/zoom underneath the game.
    const onKey = (e) => {
      if (e.ctrlKey || e.metaKey || e.altKey) return;   // leave browser shortcuts alone
      if (e.target instanceof Element && e.target.closest('input, textarea, select, button, a')) return;   // the page's own
      const bit = _VYKEYBIT[e.key] || 0;
      if (bit) _keymask |= bit;                          // hold (repeat re-sets, harmless)
      let code = _VYKEY[e.key] || 0;
      if (code === 9 && e.shiftKey) code = 0x109;        // Shift+Tab: VY_KEY_BACKTAB
      let bytes = 0, len = 0;
      if (!code && e.key.length === 1) {                 // printable → UTF-8 bytes (1..4)
        const b = _key_enc.encode(e.key);
        len = Math.min(4, b.length);
        for (let i = 0; i < len; i++) bytes |= b[i] << (8 * i);
      }
      if (!code && !len && !bit) return;                 // ignore Shift/Tab/F-keys/etc
      e.preventDefault();
      if (code || len) { if (_keys.length < 8) _keys.push({ code, bytes: bytes >>> 0, len, down: 1 }); }
    };
    const onKeyUp = (e) => {                              // clear held bit — the simultaneous-press fix
      const bit = _VYKEYBIT[e.key] || 0;
      if (bit) { _keymask &= ~bit; e.preventDefault(); }
    };
    window.addEventListener('keydown', onKey, { passive: false });
    window.addEventListener('keyup', onKeyUp, { passive: false });
    _key_listener = onKey; _keyup_listener = onKeyUp;

    const logToggle = document.getElementById('log-toggle');
    if (logToggle) logToggle.click();
  },

  display_blit(fb_ptr, w, h) {
    if (!_canvas_ctx) return;
    const n = (w >>> 0) * (h >>> 0);
    // Wasm memory may have grown since last call — re-bind view each time.
    const src32 = new Uint32Array(sharedMem.buffer, fb_ptr >>> 0, n);
    const dst   = new Uint8ClampedArray(n * 4);
    const dst32 = new Uint32Array(dst.buffer);
    for (let i = 0; i < n; i++) {
      const b = src32[i]; // BGRA little-endian: B|(G<<8)|(R<<16)|(A<<24)
      // Swap R↔B, force A=255. The GUI framebuffer alpha is corrupted by the
      // a*a blend formula (not Porter-Duff over), so sub-255 alpha values
      // are artefacts — the frame is fully composited and must be opaque.
      dst32[i] = 0xFF000000 | (b & 0x0000FF00) | ((b << 16) & 0x00FF0000) | ((b >>> 16) & 0x000000FF);
    }
    _canvas_ctx.putImageData(new ImageData(dst, w >>> 0, h >>> 0), 0, 0);
  },

  // Draw green outlines over each dirty rect (mirrors Metal DIRTY_BOUNDS overlay).
  display_draw_dirty(rects_ptr, count) {
    if (!_canvas_ctx || count === 0) return;
    const n    = count >>> 0;
    const dv   = memDV();
    const base = rects_ptr >>> 0;
    _canvas_ctx.save();
    _canvas_ctx.strokeStyle = 'rgba(144, 238, 144, 1)';  // light green, matches Metal shader
    _canvas_ctx.lineWidth   = 2;
    for (let i = 0; i < n; i++) {
      const x1 = dv.getInt16(base + i * 8,     true);
      const y1 = dv.getInt16(base + i * 8 + 2, true);
      const x2 = dv.getInt16(base + i * 8 + 4, true);
      const y2 = dv.getInt16(base + i * 8 + 6, true);
      _canvas_ctx.strokeRect(x1 + 1, y1 + 1, x2 - x1 - 1, y2 - y1 - 1);
    }
    _canvas_ctx.restore();
  },

  display_close() {
    if (_ptr_listeners) {
      const { canvas, onMove, onDown, onUp, onLeave, onWheel, onGestStart, onGestChange, onGestEnd } = _ptr_listeners;
      canvas.removeEventListener('pointermove',   onMove);
      canvas.removeEventListener('pointerdown',   onDown);
      canvas.removeEventListener('pointerup',     onUp);
      canvas.removeEventListener('pointercancel', onUp);
      canvas.removeEventListener('pointerleave',  onLeave);
      canvas.removeEventListener('wheel',         onWheel);
      canvas.removeEventListener('gesturestart',  onGestStart);
      canvas.removeEventListener('gesturechange', onGestChange);
      canvas.removeEventListener('gestureend',    onGestEnd);
      _ptr_listeners = null;
      _gest_end();
      _gest.lift = false;
    }
    if (_key_listener) { window.removeEventListener('keydown', _key_listener); _key_listener = null; _keys.length = 0; }
    if (_keyup_listener) { window.removeEventListener('keyup', _keyup_listener); _keyup_listener = null; _keymask = 0; }
    const w = document.getElementById('vy-canvas-wrap');
    if (w) w.remove();
    _canvas_ctx = null;
  },

  // --- Pointer/scroll imports (non-suspending, called each frame by C). ---
  input_pointer_x()    { return _ptr.x; },
  input_pointer_y()    { return _ptr.y; },
  input_pointer_down() { return _ptr.down ? 1 : 0; },
  input_did_press()    { return _ptr.did_press ? 1 : 0; },
  // The device's motion since the page heard any: 6 int32 at ptr (accel mg x y z, gyro mdps x y z), 1; or 0.
  motion_read(ptr) {
    if (!_motion.have) return 0;
    const dv = memDV(), p = ptr >>> 0, v = _motion.a.concat(_motion.g);
    for (let i = 0; i < 6; i++) dv.setInt32(p + 4 * i, v[i] | 0, true);
    return 1;
  },
  input_scroll_x()     { return Math.round(_ptr.sx * 100); },
  input_scroll_y()     { return Math.round(_ptr.sy * 100); },
  // The contacts this frame (count, then id / x / y by index), as a panel's
  // poll: pl_display_canvas.c hands them to the tracker. A trackpad gesture's
  // two while it goes (the pointer then follows the first), none for the poll
  // after it ends (the lift), then the pointers again.
  input_touch_count()  {
    _touch_list.length = 0;
    if (_gest.on) {
      const dx = _gest.d * Math.cos(_gest.a), dy = _gest.d * Math.sin(_gest.a);
      _touch_list.push({ slot: 1, x: Math.round(_gest.x - dx), y: Math.round(_gest.y - dy) },
                       { slot: 2, x: Math.round(_gest.x + dx), y: Math.round(_gest.y + dy) });
      return 2;
    }
    if (_gest.lift) { _gest.lift = false; return 0; }
    for (const t of _touch.values()) _touch_list.push(t);
    return _touch_list.length;
  },
  input_touch_id(i)    { const t = _touch_list[i >>> 0]; return t ? t.slot : 0; },
  input_touch_x(i)     { const t = _touch_list[i >>> 0]; return t ? t.x : 0; },
  input_touch_y(i)     { const t = _touch_list[i >>> 0]; return t ? t.y : 0; },

  // --- Keyboard queue (drained by C into display->input.keys[] each frame). ---
  input_key_mask()         { return _keymask | 0; },   // held-key bitmap (simultaneous presses)
  input_key_count()        { return _keys.length; },
  input_key_code(i)        { const k = _keys[i >>> 0]; return k ? k.code  | 0 : 0; },
  input_key_text(i)        { const k = _keys[i >>> 0]; return k ? k.bytes | 0 : 0; },  // up to 4 UTF-8 bytes, LE
  input_key_textlen(i)     { const k = _keys[i >>> 0]; return k ? k.len   | 0 : 0; },
  input_key_down(i)        { const k = _keys[i >>> 0]; return k ? k.down  | 0 : 0; },

  // --- File drops (pl_drop backend; queue filled by the canvas listener). ---
  drop_poll(namePtr, nameCap) {
    if (!_drops.length) return 0;
    const d = _drops[0];
    const enc = new TextEncoder().encode(d.name);
    const n = Math.min(enc.length, (nameCap >>> 0) - 1);
    mem().set(enc.subarray(0, n), namePtr >>> 0);
    mem()[(namePtr >>> 0) + n] = 0;
    return d.bytes.length;
  },
  drop_take(bufPtr, cap) {
    if (!_drops.length) return 0;
    const d = _drops[0];
    if (d.bytes.length > (cap >>> 0)) { _drops.shift(); return 0; }  /* dequeue+discard */
    mem().set(d.bytes, bufPtr >>> 0);
    _drops.shift();
    return d.bytes.length;
  },
  drop_count() { return _drops.length; },
  drop_at(index, namePtr, nameCap) {            /* name + size of entry [index], no dequeue */
    const i = index >>> 0;
    if (i >= _drops.length) return 0;
    const d = _drops[i];
    const enc = new TextEncoder().encode(d.name);
    const n = Math.min(enc.length, (nameCap >>> 0) - 1);
    mem().set(enc.subarray(0, n), namePtr >>> 0);
    mem()[(namePtr >>> 0) + n] = 0;
    return d.bytes.length;
  },
  drop_handle(index) {                           /* stable id of entry [index] */
    const i = index >>> 0;
    return i < _drops.length ? _drops[i].id : 0;
  },
  drop_fetch(handle, bufPtr, cap) {              /* copy bytes by handle, no dequeue */
    const d = _drops.find(x => x.id === (handle >>> 0));
    if (!d || d.bytes.length > (cap >>> 0)) return 0;
    mem().set(d.bytes, bufPtr >>> 0);
    return d.bytes.length;
  },
  drop_discard(handle) {                          /* remove entry by handle */
    const i = _drops.findIndex(x => x.id === (handle >>> 0));
    if (i < 0) return 0;
    _drops.splice(i, 1);
    return 1;
  },

  input_clear_frame()  {
    _ptr.did_press = false;
    _ptr.sx = 0; _ptr.sy = 0;
    if (_ptr.pending_up) { _ptr.down = false; _ptr.pending_up = false; }
    for (const [id, t] of _touch) { if (t.up) _touch.delete(id); else t.seen = true; }   // a frame saw them
    _keys.length = 0;
  },

  // --- Suspending imports. The wasm stack suspends on call and resumes
  //     when the returned Promise settles. vy_main must be invoked via
  //     WebAssembly.promising(...) below for this to work. ---

  raf_async: susp(async () => {
    await new Promise(r => requestAnimationFrame(r));
  }),

  // --- Flash partition imports (suspending hydrate/flush + sync dirty). ---
  fpart_open_async: susp(async (namePtr, nameLen, base, size) => {
    const name = 'fpart_' + readStr(namePtr, nameLen);
    const p = { name, base: base >>> 0, size: size >>> 0, dirty: false, timer: 0 };
    const rootP = _fpartOPFS();
    if (rootP) {
      try {
        const root = await rootP;
        const fh   = await root.getFileHandle(name);     // throws when absent
        const file = await fh.getFile();
        const bytes = new Uint8Array(await file.arrayBuffer());
        const n = Math.min(bytes.length, p.size);
        mem().set(bytes.subarray(0, n), p.base);         // hydrate the image
        console.log(`vy_host: fpart '${name}' hydrated (${n} bytes)`);
      } catch (e) {
        /* Absent file = first boot (image stays erased 0xFF). Anything else
         * is a real hydrate failure — same harmless outcome, but say so. */
        if (e && e.name === 'NotFoundError') {
          console.log(`vy_host: fpart '${name}' no persisted image — starting erased`);
        } else {
          console.error(`vy_host: fpart '${name}' hydrate failed:`, e);
        }
      }
    }
    _fparts.push(p);
    return _fparts.length - 1;
  }),

  // --- SD-card image imports (pl_blockdev.c). ---
  sdimg_open_async: susp(async (namePtr, nameLen, sizeLoPtr, sizeHiPtr) => {
    const name = readStr(namePtr, nameLen);
    let src = _sdImages.get(name);
    if (src === undefined) return -1;
    try {
      if (typeof src === 'string') {          // URL: fetch once, keep the Blob
        const resp = await fetch(src);
        if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
        src = await resp.blob();
        _sdImages.set(name, src);
      }
    } catch (e) {
      console.error(`vy_host: SD image '${name}' fetch failed:`, e);
      return -1;
    }
    const size = src.size;
    const dv = new DataView(sharedMem.buffer);
    dv.setUint32(sizeLoPtr >>> 0, size % 0x100000000, true);
    dv.setUint32(sizeHiPtr >>> 0, Math.floor(size / 0x100000000), true);
    _sdOpen.push(src);
    console.log(`vy_host: SD image '${name}' opened (${size} bytes)`);
    return _sdOpen.length - 1;
  }),

  sdimg_read_async: susp(async (id, lbaLo, lbaHi, count, dst) => {
    const blob = _sdOpen[id];
    if (!blob) return 0;
    const off = ((lbaHi >>> 0) * 0x100000000 + (lbaLo >>> 0)) * 512;   // sector -> byte
    const len = (count >>> 0) * 512;
    if (off + len > blob.size) return 0;
    try {
      const bytes = new Uint8Array(await blob.slice(off, off + len).arrayBuffer());
      mem().set(bytes, dst >>> 0);           // mem() re-binds if memory grew meanwhile
      return 1;
    } catch (e) {
      console.error('vy_host: SD image read failed:', e);
      return 0;
    }
  }),

  sdimg_close(id) {
    if (_sdOpen[id] !== undefined) _sdOpen[id] = null;
  },

  fpart_dirty(id, off, len) {
    const p = _fparts[id];
    if (!p) return;
    p.dirty = true;
    _fpartSchedule(p);
  },

  fpart_close_async: susp(async (id) => {
    const p = _fparts[id];
    if (!p) return;
    if (p.timer) { clearTimeout(p.timer); p.timer = 0; }
    if (p.dirty) await _fpartPersist(p).catch(() => {});
    _fparts[id] = null;
  }),

  sleep_async: susp(async (ms) => {
    await new Promise(r => setTimeout(r, Math.max(0, ms | 0)));
  }),

  block_for_events_async: susp(async (timeout_ms) => {
    // Block is a pure "wait until there's work or timeout"; event
    // ownership transfers to next_event which pops payloads and
    // decrements `pending`. Consequence: block can be called any number
    // of times before a single next_event and will fast-path return
    // each time as long as the queue is non-empty.
    //
    // The fast path must still yield ONE task tick: resuming a JSPI
    // suspension off an already-settled promise is a microtask, so a
    // caller that loops on pl_run_loop without ever consuming events
    // (e.g. audio_tone) would otherwise become a microtask-chained busy
    // loop — input handlers, timers and WebAudio callbacks never run and
    // the page freezes. setTimeout(0) keeps the event loop breathing.
    if (eventState.pending > 0) {
      await new Promise(r => setTimeout(r, 0));
      return;
    }
    let timer = 0;
    const timeoutP = new Promise(r => { timer = setTimeout(r, Math.max(0, timeout_ms | 0)); });
    const wakeP   = new Promise(r => eventState.wakers.push(r));
    await Promise.race([timeoutP, wakeP]);
    clearTimeout(timer);
  }),

  // Non-suspending drain of the event queue.
  //   > 0 : bytes written, event popped
  //   == 0: queue empty
  //   < 0 : front event is (-ret) bytes — doesn't fit, NOT popped.
  next_event(out_ptr, out_max) {
    if (eventState.payloads.length === 0) return 0;
    const front = eventState.payloads[0];
    const size = front.byteLength;
    const cap = out_max >>> 0;
    if (size > cap) return -size;
    // The `mem()` accessor rebinds the Uint8Array if memory grew since
    // the last call (detaches the prior ArrayBuffer).
    mem().set(front, out_ptr >>> 0);
    eventState.payloads.shift();
    if (eventState.pending > 0) eventState.pending--;
    return size;
  },

  // ---- Peer-instance guest executor. ----
  //
  // `guest_instantiate_async(bytes_ptr, bytes_len) → handle`
  //   Copies the guest wasm bytes out of shared memory, instantiates it
  //   as a peer WebAssembly.Instance that imports env.memory (same Memory
  //   as the kernel — kernel can deref guest memory via plain C pointers
  //   at offsets that live below kernel's --global-base=4MiB).
  //
  // `guest_lookup_fn(inst_handle, name_ptr, name_len) → fn_handle`
  //   Resolve an exported function. Caches the fn ref per-instance.
  //   Returns -1 if missing.
  //
  // `guest_call_void(inst_handle, fn_handle)`
  //   Invoke a cached void→void function (event_handler). Wrapped as
  //   `promising` so the guest can call suspending imports if needed.

  guest_instantiate_async: susp(async (bytes_ptr, bytes_len) => {
    const src = mem().slice(bytes_ptr >>> 0, (bytes_ptr >>> 0) + (bytes_len >>> 0));
    // `slice` detaches a copy — safe to hand to instantiate even if memory
    // grows during the suspend.
    try {
      const { instance } = await WebAssembly.instantiate(src, {
        'env': { 'memory': sharedMem },
        // `vy.syscall` — guest's host trap mechanism (see guests/include/
        // vy_guest.h).  Routes into the kernel-side dispatcher; the kernel
        // looks up the active inst (set by vy_vm_enter for the duration
        // of this call) and resolves the syscall buffer at the bare
        // offset (shared-memory model: kernel & guest see the same
        // ArrayBuffer).  Bench guests never call this — pure-compute
        // workloads write the result directly into the syscall buffer —
        // but full apps (calc, lvgl, clv3 widgets) need it.
        'vy': {
          'syscall': () => {
            const fn = exportsRef && exportsRef.vy_browser_dispatch_syscall;
            if (fn) fn();
          },
        },
      });
      const handle = guestState.nextHandle++;
      guestState.instances.set(handle, { instance, fns: [] });
      return handle;
    } catch (e) {
      console.error('[vy_host] guest_instantiate failed:', e);
      return -1;
    }
  }),

  guest_lookup_fn(inst_handle, name_ptr, name_len) {
    const rec = guestState.instances.get(inst_handle);
    if (!rec) return -1;
    const name = readStr(name_ptr, name_len);
    const fn = rec.instance.exports[name];
    if (typeof fn !== 'function') return -1;
    // Wrap every guest function with `promising` so the guest can suspend
    // if it ever calls one of our suspending imports. For pure-compute
    // guests this is zero cost on the non-suspending path.
    const id = rec.fns.length;
    rec.fns.push(JSPI_OK ? WebAssembly.promising(fn) : fn);
    return id;
  },

  guest_call_void: susp(async (inst_handle, fn_handle) => {
    const rec = guestState.instances.get(inst_handle);
    if (!rec) return;
    const fn = rec.fns[fn_handle];
    if (!fn) return;
    await fn();
  }),

  // `guest_get_global_i32(inst_handle, name_ptr, name_len) → value`
  //   Read the i32 value of an exported wasm global. Used by the
  //   vy_vm_browser loader to auto-resolve the guest's `vy_scbuf_off`
  //   global (the syscall-buffer address probe — same contract as the
  //   lean / wasm3 paths).  Returns 0 if the export is missing or the
  //   wrong type.  0 is a valid scbuf address too (C guests place the
  //   buffer at data-segment offset 0), so callers gate on "did the
  //   export exist" via a second probe if they need to distinguish
  //   "absent" from "0".
  guest_get_global_i32(inst_handle, name_ptr, name_len) {
    const rec = guestState.instances.get(inst_handle);
    if (!rec) return 0;
    const name = readStr(name_ptr, name_len);
    const g = rec.instance.exports[name];
    if (!(g instanceof WebAssembly.Global)) return 0;
    return g.value | 0;
  },

  // ---- Runtime-PIC multi-instance instantiate. ----
  //
  // Standard guest_instantiate_async above bakes the data segment at the
  // wasm-ld link-time addresses (--global-base=8), so two instances of
  // the same guest would overlap in shared linear memory.  picRewrite
  // (above) instead rewrites the module so every memory access is
  // `$base + addr`, appends an immutable `$base` global = `base`, and
  // passive-ifies the data segments — letting N instances of the SAME
  // plain `.wasm` coexist at N different bases in the kernel's shared
  // WebAssembly.Memory.  No `-fPIC`, no PIC wasi-libc, no --emit-relocs.
  // We write the (passive-ified) data segments at `base + K` here (the
  // shared-memory model — kernel & guest see one ArrayBuffer).  Both the
  // main loader (vm/wasm/vy_vm_browser.c) and tests/multi_browser_relocs.c
  // go through this.
  //
  // `guest_instantiate_pic_async(bytes_ptr, bytes_len, base, new_sp_init) → handle`
  //   new_sp_init: compact RELATIVE __stack_pointer top (picRewrite rewrites
  //   the SP global to it); 0 leaves the guest's SP at its link-time value.
  guest_instantiate_pic_async: susp(async (bytes_ptr, bytes_len, base, new_sp_init) => {
    let src = mem().slice(bytes_ptr >>> 0, (bytes_ptr >>> 0) + (bytes_len >>> 0));
    base = base >>> 0;
    try {
      // Memory-less modules (the pure-arithmetic testsuite modules) have no
      // accesses to base-add and no shadow stack — picRewrite has nothing to
      // do and would reject them outright (no Global section to append $base
      // to).  Instantiate them verbatim; the unused env.memory / vy.syscall
      // imports we offer are simply ignored by a module that doesn't import
      // them.  Only the kernel<->guest shared-memory model needs the rewrite.
      if (!picModuleHasMemory(src)) {
        const { instance } = await WebAssembly.instantiate(src, {
          'env': { 'memory': sharedMem },
          'vy': {
            'syscall': () => {
              const fn = exportsRef && exportsRef.vy_browser_dispatch_syscall;
              if (fn) fn();
            },
          },
        });
        const handle = guestState.nextHandle++;
        guestState.instances.set(handle, { instance, fns: [], base: 0 });
        return handle;
      }
      // Testsuite modules define their own memory; convert it to an
      // env.memory import so they run through the same shared-memory PIC
      // path.  No-op for VayuOS guests (which already import env.memory).
      src = patchMemoryToImport(src);
      const { bytes, placements } = picRewrite(src, base, new_sp_init >>> 0);
      const { instance } = await WebAssembly.instantiate(bytes, {
        'env': { 'memory': sharedMem },
        'vy': {
          'syscall': () => {
            const fn = exportsRef && exportsRef.vy_browser_dispatch_syscall;
            if (fn) fn();
          },
        },
      });
      // Host-place the (passive-ified) data segments at base + K.  Done
      // after instantiate; the guest's baked accesses reach them via the
      // appended $base.  No zeroing needed when segments carry their bss
      // bytes (the padded relocs build does); add an explicit memset of
      // [base, base+__data_end) here if a guest leaves .bss segment-less.
      const dst = new Uint8Array(sharedMem.buffer);
      for (const { K, bytes: seg } of placements) dst.set(seg, base + K);
      const handle = guestState.nextHandle++;
      guestState.instances.set(handle, { instance, fns: [], base });
      return handle;
    } catch (e) {
      console.error('[vy_host] guest_instantiate_pic failed:', e);
      return -1;
    }
  }),

  // ---- Typed invoke (wasm_compliance runs the suite on the native engine). ----
  //
  // `guest_call_typed(inst, fn, args_ptr, arg_types_ptr, argc,
  //                   results_ptr, res_types_ptr, resc) → trapped`
  //   Reads `argc` arg cells (i64 bit-patterns) + their types from shared
  //   memory, marshals each to a JS value (i32→Number, i64→BigInt,
  //   f32/f64→reinterpret), calls the export, writes `resc` result cells back
  //   (per res_types), and returns 1 if the call trapped (exception), 0 on a
  //   clean return.  Types match vy_wc_type_t: 1=i32 2=i64 3=f32 4=f64.
  guest_call_typed: susp(async (inst_h, fn_h, args_ptr, arg_types_ptr, argc,
                                results_ptr, res_types_ptr, resc) => {
    const rec = guestState.instances.get(inst_h);
    if (!rec) return 1;
    const fn = rec.fns[fn_h];
    if (typeof fn !== 'function') return 1;
    const dv = new DataView(sharedMem.buffer);
    const u8 = new Uint8Array(sharedMem.buffer);
    // scratch for f32/f64 <-> bits reinterpretation
    const sb = new ArrayBuffer(8);
    const sF32 = new Float32Array(sb), sF64 = new Float64Array(sb);
    const sU32 = new Uint32Array(sb),  sU64 = new BigUint64Array(sb);
    const args = [];
    for (let i = 0; i < argc; i++) {
      const cell = dv.getBigUint64((args_ptr >>> 0) + i * 8, true);
      const t = u8[(arg_types_ptr >>> 0) + i];
      if (t === 1)      args.push(Number(BigInt.asIntN(32, cell & 0xffffffffn)));   // i32
      else if (t === 2) args.push(BigInt.asIntN(64, cell));                         // i64
      else if (t === 3) { sU32[0] = Number(cell & 0xffffffffn); args.push(sF32[0]); } // f32
      else              { sU64[0] = cell; args.push(sF64[0]); }                     // f64
    }
    let r;
    try { r = await fn(...args); }
    catch (e) { return 1; }                                                         // trap
    if ((resc >>> 0) > 0) {
      const rs = (resc === 1) ? [r] : r;                                            // multi-value → array
      for (let i = 0; i < resc; i++) {
        const t = u8[(res_types_ptr >>> 0) + i];
        let cell;
        if (t === 1)      cell = BigInt(rs[i] >>> 0);                               // i32 bits
        else if (t === 2) cell = BigInt.asUintN(64, rs[i]);                         // i64
        else if (t === 3) { sF32[0] = rs[i]; cell = BigInt(sU32[0]); }              // f32 bits
        else              { sF64[0] = rs[i]; cell = sU64[0]; }                      // f64 bits
        dv.setBigUint64((results_ptr >>> 0) + i * 8, cell, true);
      }
    }
    return 0;
  }),

  // Blocking HTTP GET. Reads url from memory at (url_ptr, url_len), fetches
  // it, writes up to out_max bytes to (out_ptr, out_max), and returns the
  // actual byte count or a negative error code. Failures that don't have
  // an obvious numeric code return -1.
  http_get_async: susp(async (url_ptr, url_len, out_ptr, out_max) => {
    try {
      const url = readStr(url_ptr, url_len);
      const resp = await fetch(url);
      if (!resp.ok) {
        console.warn(`[vy_host] http_get ${url} → HTTP ${resp.status}`);
        return -resp.status;
      }
      const body = new Uint8Array(await resp.arrayBuffer());
      const n = Math.min(body.byteLength, out_max >>> 0);
      // The `mem()` accessor re-binds if memory grew during the suspend
      // (the prior ArrayBuffer would have been detached).
      mem().set(body.subarray(0, n), out_ptr >>> 0);
      return n;
    } catch (e) {
      console.error('[vy_host] http_get error:', e);
      return -1;
    }
  }),
};

// Stashed so http_get can re-bind the memory view post-fetch (wasm may
// have grown linear memory during the suspend; our cached view would
// detach).
let exportsRef = null;

/*----------------------------------------------------------------------------
 * Boot.
 *--------------------------------------------------------------------------*/

// External façade, accessible from devtools / other page scripts.
// Add methods here as new host-side capabilities land.
window.vyHost = {
  pushEvent: vyPushEvent,
  /* a file as if it were dropped on the display: an app is put in, or listed in the tray (the setting x.drop) */
  drop(name, bytes) { if (_drops.length < 16) _drops.push({ id: ++_dropSeq, name, bytes }); },
  /* the device as new: what it kept (settings, apps, their files) is gone; the page is to be loaded again */
  async erase() {
    _fpartGone = true;
    const root = _fpartOPFS() && await _fpartOPFS();
    if (root) for (const p of _fparts) if (p) await root.removeEntry(p.name).catch(() => {});
  },
  get pendingEvents() { return eventState.pending; },
  takePayloads() { const out = eventState.payloads; eventState.payloads = []; return out; },
};

// Derive the wasm filename from the current HTML's basename so the same
// byte-identical HTML + JS pair can drive any target. `bench.html` →
// `bench.wasm`, `gui_display.html` → `gui_display.wasm`, etc. Falls back
// to `kernel.wasm` when the page is served as `index.html` or as a bare
// directory (legacy compat with the prior server-mode flow).
function _vyResolveWasmUrl(){
  const path = (typeof window !== 'undefined' && window.location && window.location.pathname) || '';
  const base = path.substring(path.lastIndexOf('/') + 1).replace(/\.html$/i, '');
  if (!base || base.toLowerCase() === 'index') return 'kernel.wasm';
  return base + '.wasm';
}

// fetch() on file:// triggers CORS in Chrome even for sibling paths and
// rejects with "CORS error".  XMLHttpRequest is more permissive on
// file:// — it reports status=0 on success, and allows sibling reads
// without a CORS preflight.  Only used for the wasm load below; the
// http_get_async import above stays on fetch() because guest-initiated
// HTTP is meaningless on file:// anyway.
function _vyLoadWasmBytes(url){
  if (typeof window !== 'undefined' && window.location && window.location.protocol === 'file:') {
    return new Promise((resolve, reject) => {
      const xhr = new XMLHttpRequest();
      xhr.open('GET', url, true);
      xhr.responseType = 'arraybuffer';
      xhr.onload  = () => (xhr.status === 200 || xhr.status === 0 && xhr.response)
                            ? resolve(xhr.response)
                            : reject(new Error(`XHR ${xhr.status}: ${url}`));
      xhr.onerror = () => reject(new Error(`XHR network error: ${url}`));
      xhr.send();
    });
  }
  return fetch(url).then(r => r.arrayBuffer());
}

(async () => {
  try {
    const _wasmUrl = VY_PAGE.wasm ? 'the system' : _vyResolveWasmUrl();
    console.log(`[vy_host] fetching ${_wasmUrl}…`);
    const bytes = VY_PAGE.wasm ? await VY_PAGE.wasm() : await _vyLoadWasmBytes(_wasmUrl);
    // Size the shared linear memory from the kernel's static footprint
    // (__data_end, which includes the VY_HEAP_SIZE heap), so it tracks the build
    // automatically — no hand-maintained page count.
    const footprintPages = VY_PAGE.pages || wasmStaticFootprintPages(bytes);
    const initialPages = Math.min(
      SHARED_MEM_MAX_PAGES,
      footprintPages ? footprintPages + SHARED_MEM_HEADROOM_PAGES : SHARED_MEM_FALLBACK_PAGES);
    sharedMem = new WebAssembly.Memory({ initial: initialPages, maximum: SHARED_MEM_MAX_PAGES });
    console.log(`[vy_host] linear memory: ${initialPages} pages = ${(initialPages / 16).toFixed(1)} MiB` +
                (footprintPages ? ` (kernel __data_end = ${footprintPages} pages + ${SHARED_MEM_HEADROOM_PAGES} headroom)`
                                : ` (FALLBACK — could not read __data_end)`));
    console.log(`[vy_host] instantiating (${bytes.byteLength} bytes) with shared Memory…`);
    const { instance } = await WebAssembly.instantiate(bytes, VY_PAGE.packed
      ? { a: Object.assign({ memory: sharedMem }, wasi_preview1, vy_host) }
      : { wasi_snapshot_preview1: wasi_preview1, vy_host, env: { memory: sharedMem } });
    const exp = instance.exports;
    exportsRef = exp;
    // Kernel's `memory` export is the imported one (re-exported by wasi-libc).
    // If not re-exported we fall back to the sharedMem we created.
    bindMemory(exp.memory || sharedMem);

    // Reactor init — runs global ctors, TLS init, wasi libc setup. No
    // suspending imports on this path, so plain invocation is fine.
    if (typeof exp._initialize === 'function') {
      exp._initialize();
    }

    // vy_main may call suspending imports (pl_run_loop, http_get_async, etc.),
    // so it must be driven through a `promising` wrapper that turns the
    // wasm call into a Promise. Without this, a Suspending import would
    // throw "not suspendable" at the call site.
    console.log('[vy_host] calling vy_main() via JSPI promising wrapper…');
    const vy_main_async = JSPI_OK
      ? WebAssembly.promising(exp.vy_main)
      : exp.vy_main;  // no-JSPI fallback — will throw if kernel actually suspends
    const rc = await vy_main_async();
    console.log(`[vy_host] vy_main returned ${rc}`);
  } catch (e) {
    // Default error stringification loses stack traces for custom errors.
    // Print everything we can get at.
    console.error('[vy_host] boot failed:', e?.stack || e?.message || String(e) || '(unknown)');
    console.error(e);
    if (VY_PAGE.failed) VY_PAGE.failed(e);
  }
})();
