/* sim.js -- the simulator's page: VayuOS in the browser and, beside it, the apps of the public store. A tap on one fetches its
 * .wasm from the store and drops it on the device, which puts it in and opens it (the setting x.drop=2), as a file dropped by
 * hand. The device's own Store does the same from inside. Before vy_host.js, which reads window.vyPage.
 *
 * ?app=<package> opens that app, ?profile=<display> chooses the display (sys/ui/vy_ui_profile.c), ?set= a setting. */
(() => {
  const $ = (id) => document.getElementById(id);
  const args = new URLSearchParams(location.search);
  const STORE = '..';                                        // the store's files: this page stands in a directory of it
  const PACK = window.vyPack || null;                        // {file, size, pages}, by tools/sim_pack.py; none: the build's own .wasm

  /* ── the system's own file ── */
  async function system() {
    if (!PACK) return (await fetch('vy_ui_demo.wasm')).arrayBuffer();
    const r = await fetch(PACK.file);
    if (!r.ok) throw new Error(`${PACK.file}: ${r.status}`);
    const b = new Uint8Array(PACK.size);
    let n = 0, x = PACK.size | 1;
    for (const rd = r.body.getReader(); ;) {
      const { done, value } = await rd.read();
      if (done) break;
      if (n + value.length > b.length) throw new Error('the file is too long');
      for (let i = 0; i < value.length; i++) {               // as tools/sim_pack.py wrote it
        x ^= x << 13; x ^= x >>> 17; x ^= x << 5;
        b[n + i] = value[i] ^ (x & 255);
      }
      n += value.length;
      $('bar').value = n / PACK.size;
    }
    if (n !== PACK.size) throw new Error('the file is too short');
    return new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('deflate-raw'))).arrayBuffer();
  }

  const can = typeof WebAssembly === 'object' && typeof WebAssembly.Suspending === 'function' && typeof WebAssembly.promising === 'function';
  function failed(e) {
    $('start').hidden = false;
    $('start').querySelector('b').textContent = can ? 'It did not start' : 'This browser cannot run it';
    $('bar').hidden = true;
    $('why').textContent = can ? `${e && e.message || e}. Load the page again; if that does not help, erase the device.`
      : 'The simulator needs a browser with WebAssembly promise integration: a recent Chrome, Edge or another browser made from Chromium.';
  }

  /* ── the display on the page: never larger than there is room for ── */
  const shape = args.get('profile') || '';
  let shown = null;
  function fit(canvas, w, h) {
    if (canvas) shown = { canvas, w, h };
    if (!shown) return;
    $('start').hidden = true;
    const full = document.fullscreenElement === $('screen');
    const narrow = innerWidth <= 820;
    const roomW = full ? innerWidth : narrow ? innerWidth - 52 : Math.max(260, innerWidth * 0.62 - 40);
    const roomH = full ? innerHeight : Math.max(300, innerHeight - (narrow ? 150 : 190));
    const k = Math.min(full ? 8 : 1, roomW / shown.w, roomH / shown.h);
    shown.canvas.style.width = `${Math.round(shown.w * k)}px`;
    shown.canvas.style.height = `${Math.round(shown.h * k)}px`;
  }
  addEventListener('resize', () => fit());
  document.addEventListener('fullscreenchange', () => fit());

  window.vyPage = {
    wasm: can ? system : () => new Promise(() => failed()),
    pages: PACK && PACK.pages, packed: !!(PACK && PACK.minified), relay: false, quiet: !args.has('log'), screen: $('screen'), fit, failed,
    query: { set: 'x.drop=2' },
    gate(waits) { $('sound').hidden = !waits; },
  };
  $('screen').classList.toggle('round', shape === 'round466');
  $('screen').classList.toggle('soft', shape === 'sq480' || shape === 'r410x502');
  $('display').value = shape;
  $('display').onchange = () => {
    const q = new URLSearchParams(location.search);
    if ($('display').value) q.set('profile', $('display').value); else q.delete('profile');
    q.delete('app');
    location.search = q;
  };
  $('full').onclick = () => $('screen').requestFullscreen().catch(() => {});
  $('open').onclick = () => $('file').click();
  $('file').onchange = async () => {
    for (const f of $('file').files) vyHost.drop(f.name, new Uint8Array(await f.arrayBuffer()));
    $('file').value = '';
  };
  $('erase').onclick = async () => {
    if (!confirm('Erase the device? Its settings and apps, and what they keep, are gone.')) return;
    await vyHost.erase();
    location.reload();
  };

  /* ── the store: its list and pages (their form: tools/vyhost/storefile.py) ── */
  const KINDS = ['Other', 'Games', 'Tools', 'Music', 'Reading', 'Health', 'Travel', 'Home', 'Learning', 'Art', 'Social', 'For developers'];
  const COLOURS = ['', '#d0392b', '#e07b24', '#e0a800', '#2e9e5b', '#16a085', '#1e9bc8', '#2a6fd0', '#3f51b5', '#8e44ad', '#d6457a', '#8d6e63', '#7f8c8d', '#5d6d7e',
    '#202020', '#f5f5f5'];
  const HUES = ['#2a6fd0', '#2e9e5b', '#d0602a', '#8e44ad', '#c0392b', '#16a085', '#b7950b', '#5d6d7e'];
  const hue = (name) => HUES[new TextEncoder().encode(name).reduce((h, c) => Math.imul(h ^ c, 16777619), 0x811c9dc5) & 7];     // (as the launcher picks it)
  const hex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('');
  const text = new TextDecoder();
  async function file(sha) {                                 // a file of the store is what its name says, or it is none
    const r = await fetch(`${STORE}/file/${sha}`);
    if (!r.ok) throw new Error(`the store answered ${r.status}`);
    const b = new Uint8Array(await r.arrayBuffer());
    if (hex(new Uint8Array(await crypto.subtle.digest('SHA-256', b))) !== sha) throw new Error('a file of the store came damaged');
    return b;
  }
  async function apps() {
    const r = await fetch(`${STORE}/list`);
    if (!r.ok) throw new Error(`the store answered ${r.status}`);
    const b = new Uint8Array(await r.arrayBuffer()), v = new DataView(b.buffer), out = [];
    if (text.decode(b.subarray(0, 4)) !== 'VYSL' || v.getUint16(4, true) !== 1) throw new Error('the store has a newer form than this page knows');
    const at = v.getUint16(6, true), n = v.getUint32(16, true);
    const pages = await Promise.all(Array.from({ length: n }, (_, i) => file(hex(b.subarray(at + 36 * i + 4, at + 36 * i + 36)))));
    for (const p of pages) {
      const d = new DataView(p.buffer);
      for (let o = 0; o + 80 <= p.length; o += d.getUint16(o, true)) {
        const a = { gone: d.getUint8(o + 4) & 1, kind: d.getUint8(o + 5), type: d.getUint8(o + 6), sign: d.getUint16(o + 12, true), fg: d.getUint8(o + 14),
          bg: d.getUint8(o + 15), version: d.getUint32(o + 16, true), about: hex(p.subarray(o + 48, o + 80)) };
        let q = o + d.getUint16(o + 2, true) + 8 * d.getUint8(o + 7);
        for (const k of ['id', 'name', 'by', 'does']) { a[k] = text.decode(p.subarray(q + 1, q + 1 + p[q])); q += 1 + p[q]; }
        out.push(a);
      }
    }
    return out.filter((a) => !a.gone && a.type === 0);
  }
  async function wasm(a) {                                   // which of the app's files is the one that runs everywhere
    const b = await file(a.about), v = new DataView(b.buffer);
    for (let o = 8; o + 4 <= b.length; o += 4 + v.getUint16(o + 2, true))
      if (b[o] === 16 && b[o + 4] === 0) return file(hex(b.subarray(o + 16, o + 48)));
    throw new Error('the store has no build of it for this');
  }

  const note = (s) => { $('note').textContent = s; };
  async function run(a, button) {
    if (button) button.setAttribute('aria-busy', 'true');
    note(`Fetching ${a.name}…`);
    try {
      vyHost.drop(`${a.id}.wasm`, await wasm(a));
      note(`${a.name} opens on the device.`);
      const q = new URLSearchParams(location.search);
      q.set('app', a.id);
      history.replaceState(null, '', `?${q}`);
      if (innerWidth <= 820) $('device').scrollIntoView({ behavior: 'smooth' });
    } catch (e) {
      note(`${a.name}: ${e.message}. Try again.`);
    }
    if (button) button.removeAttribute('aria-busy');
  }
  function tile(a) {
    const li = document.createElement('li'), b = document.createElement('button'), i = document.createElement('i'), t = document.createElement('span');
    const name = document.createElement('b'), does = document.createElement('small');
    b.type = 'button';
    i.textContent = a.sign ? String.fromCharCode(a.sign) : a.name[0];
    i.ariaHidden = 'true';
    i.style.background = COLOURS[a.bg] || hue(a.name);
    if (a.fg) i.style.color = COLOURS[a.fg];
    name.textContent = a.name;
    does.textContent = a.does;
    t.append(name, does);
    b.append(i, t);
    b.onclick = () => run(a, b);
    li.append(b);
    return li;
  }
  (async () => {
    let all;
    try { all = await apps(); } catch (e) { note(`The store cannot be read: ${e.message}. A .wasm file of your own still runs.`); return; }
    all.sort((x, y) => x.name.localeCompare(y.name));
    for (const k of [...new Set(all.map((a) => a.kind))].sort((x, y) => x - y)) $('kind').append(new Option(KINDS[k] || KINDS[0], k));
    const show = () => {
      const want = $('search').value.trim().toLowerCase(), kind = $('kind').value;
      const some = all.filter((a) => (!kind || a.kind === +kind) && (!want || `${a.name} ${a.does} ${a.by}`.toLowerCase().includes(want)));
      $('list').replaceChildren(...some.map(tile));
      note(some.length ? 'Choose an app to install it and open it.' : 'No app like that.');
    };
    $('search').oninput = $('kind').onchange = show;
    show();
    const first = all.find((a) => a.id === args.get('app'));
    if (first) run(first);
  })();
})();
