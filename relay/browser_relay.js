#!/usr/bin/env node
/* browser_relay.js -- the network for the browser target. The page's kernel
 * (platform/browser/src/pl_wsnet.c) sends its IPv4 datagrams over a WebSocket
 * (/net, one binary message per datagram, each way), and this relay answers
 * them as the internet would: it terminates each of the page's TCP connections
 * (as posix's pl_slirp.c does, plus retransmits: the page can drop what it
 * cannot take) and carries it on a socket of its own, and it answers DNS at
 * 10.0.2.3 itself. It serves the page too (the browser build's files), so one
 * port is the whole demo.
 *
 * On a public address it is a proxy for whoever opens the page, so it reaches
 * only public addresses (never private, loopback, link-local -- cloud metadata
 * -- or reserved ones), only addresses its own DNS handed out, only the ports
 * allowed (80, 443, 8080), and with --allow-domains only the names listed (and
 * their subdomains), checked again in each connection's TLS SNI or HTTP Host.
 * Visitors get capped sessions per IP, connections per session and bytes per
 * day. It refuses to bind a non-loopback address without --allow-domains
 * unless told --open.
 *
 * Node 16 or later, built-in modules only (nothing to npm install):
 *   node tools/browser_relay.js --root <browser build dir>      # http://127.0.0.1:8080/
 *   node tools/browser_relay.js --root <dir> --host 0.0.0.0 --port 443 \
 *        --cert fullchain.pem --key privkey.pem --allow-domains @tools/browser_relay_domains.txt
 * Behind a reverse proxy (Caddy, nginx) that terminates TLS: keep the default
 * --host 127.0.0.1, pass --trust-proxy, and forward / and /net (WebSocket). */
'use strict';

const http = require('http');
const https = require('https');
const net = require('net');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const dns = require('dns');
const os = require('os');
const zlib = require('zlib');

const USAGE = `usage: node tools/browser_relay.js --root <dir> [options]

  --root DIR            the files to serve: the browser build (vy_ui_demo.html, vy_host.js, vy_ui_demo.wasm)
  --index FILE          where / sends visitors, with its query (default vy_ui_demo.html; /?app=Maps works)
  --no-static           serve only the WebSocket (/net): the page comes from elsewhere,
                        opened with ?net=wss://<this relay>/net
  --host ADDR           the address to listen on (default 127.0.0.1)
  --port N              (default 8080)
  --cert FILE --key FILE  HTTPS and WSS (SIGHUP reloads them)
  --trust-proxy         behind a reverse proxy: the visitor's IP from X-Forwarded-For (its last entry)
  --ip-header NAME      ... from this header instead, where more than one proxy is in front and the last entry
                        is one of theirs (Render, Cloudflare: cf-connecting-ip). Only one the proxy itself sets

  --allow-domains LIST  names the pages may reach, comma-separated or @file (one per line, # comments);
                        each allows its subdomains too. Required on a non-loopback --host unless --open
  --open                no name list on a non-loopback --host: an open proxy (not recommended)
  --allow-ports LIST    destination ports (default 80,443,8080; ranges like 8000-8100)
  --any-ip              also addresses the relay's DNS did not hand out (IP literals)
  --origin LIST         page origins allowed besides the relay's own host (comma-separated; * for any)
  --dns LIST            DNS servers to ask (default: the system's)

  --max-sessions N      pages connected at once (default 50)
  --per-ip N            pages per visitor IP (default 3)
  --max-flows N         TCP connections per page (default 32)
  --max-flows-total N   TCP connections in all (default 1000; mind ulimit -n)
  --quota-mb N          bytes per visitor IP per day, both ways (default 500; 0 = none)
  -v, --verbose         log every connection and DNS answer
`;

/*===========================================================================*/
/* Options                                                                   */
/*===========================================================================*/

const DEF = {
  root: null, index: 'vy_ui_demo.html', noStatic: false, host: '127.0.0.1', port: 8080,
  cert: null, key: null, trustProxy: false, ipHeader: '', allowDomains: null, open: false,
  allowPorts: '80,443,8080', anyIp: false, origin: '', dns: '',
  maxSessions: 50, perIp: 3, maxFlows: 32, maxFlowsTotal: 1000, quotaMb: 500, verbose: false,
};
const VALUED = {
  '--root': 'root', '--index': 'index', '--host': 'host', '--port': 'port', '--cert': 'cert', '--key': 'key',
  '--allow-domains': 'allowDomains', '--allow-ports': 'allowPorts', '--origin': 'origin', '--dns': 'dns', '--ip-header': 'ipHeader',
  '--max-sessions': 'maxSessions', '--per-ip': 'perIp', '--max-flows': 'maxFlows',
  '--max-flows-total': 'maxFlowsTotal', '--quota-mb': 'quotaMb',
};
const BOOLS = {
  '--no-static': 'noStatic', '--trust-proxy': 'trustProxy', '--open': 'open', '--any-ip': 'anyIp',
  '-v': 'verbose', '--verbose': 'verbose',
};

function die(msg) { console.error(`browser_relay: ${msg}`); process.exit(2); }

function parseArgs(argv) {
  const o = Object.assign({}, DEF);
  for (let i = 0; i < argv.length; i++) {
    let a = argv[i], v = null;
    const eq = a.indexOf('=');
    if (a.startsWith('--') && eq > 0) { v = a.slice(eq + 1); a = a.slice(0, eq); }
    if (a === '-h' || a === '--help') { process.stdout.write(USAGE); process.exit(0); }
    if (BOOLS[a] && v === null) { o[BOOLS[a]] = true; continue; }
    const k = VALUED[a];
    if (!k) die(`unknown option ${a} (--help lists them)`);
    if (v === null) { if (i + 1 >= argv.length) die(`${a} needs a value`); v = argv[++i]; }
    if (typeof DEF[k] === 'number') {
      const n = Number(v);
      if (!Number.isInteger(n) || n < 0) die(`${a}: not a count: ${v}`);
      o[k] = n;
    } else o[k] = v;
  }
  return o;
}

const o = parseArgs(process.argv.slice(2));
const VERBOSE = o.verbose;

function log(msg) { console.log(`${new Date().toISOString()} ${msg}`); }

/* --allow-domains: a set of names, each allowing its subdomains. */
function loadNames(spec) {
  if (!spec) return null;
  let text;
  try { text = spec.startsWith('@') ? fs.readFileSync(spec.slice(1), 'utf8') : spec.replace(/,/g, '\n'); }
  catch (e) { die(`--allow-domains: ${e.message}`); }
  const out = new Set();
  for (let line of text.split('\n')) {
    line = line.replace(/#.*/, '').trim().toLowerCase();
    if (!line) continue;
    if (line.startsWith('*.')) line = line.slice(2);
    if (line.endsWith('.')) line = line.slice(0, -1);
    if (!/^[a-z0-9_-]+(\.[a-z0-9_-]+)*$/.test(line)) die(`--allow-domains: not a name: ${line}`);
    out.add(line);
  }
  if (!out.size) die('--allow-domains: the list is empty');
  return out;
}
const ALLOW = loadNames(o.allowDomains);

function nameAllowed(name) {
  if (!ALLOW) return true;
  for (let n = name; ;) {
    if (ALLOW.has(n)) return true;
    const dot = n.indexOf('.');
    if (dot < 0) return false;
    n = n.slice(dot + 1);
  }
}

function parsePorts(spec) {
  const s = new Set();
  for (const part of spec.split(',')) {
    const m = /^\s*(\d+)(?:\s*-\s*(\d+))?\s*$/.exec(part);
    if (!m) die(`--allow-ports: not a port or range: ${part}`);
    const a = Number(m[1]), b = m[2] ? Number(m[2]) : a;
    if (a < 1 || b > 65535 || a > b) die(`--allow-ports: bad range: ${part}`);
    for (let p = a; p <= b; p++) s.add(p);
  }
  return s;
}
const PORTS = parsePorts(o.allowPorts);
const ORIGINS = new Set(o.origin.split(',').map((s) => s.trim()).filter(Boolean));

/*===========================================================================*/
/* Addresses                                                                 */
/*===========================================================================*/

function ipToInt(s) {
  const m = /^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/.exec(s);
  if (!m) return -1;
  let n = 0;
  for (let i = 1; i <= 4; i++) { const b = Number(m[i]); if (b > 255) return -1; n = n * 256 + b; }
  return n;
}
function intToIp(n) { return `${n >>> 24}.${(n >>> 16) & 255}.${(n >>> 8) & 255}.${n & 255}`; }

/* Never reached, never handed to a page: this network, private, shared (CGNAT), loopback,
 * link-local (cloud metadata at 169.254.169.254), IETF/documentation/benchmark, multicast,
 * reserved -- and the relay host's own addresses. */
const DENY = [
  ['0.0.0.0', 8], ['10.0.0.0', 8], ['100.64.0.0', 10], ['127.0.0.0', 8], ['169.254.0.0', 16],
  ['172.16.0.0', 12], ['192.0.0.0', 24], ['192.0.2.0', 24], ['192.88.99.0', 24], ['192.168.0.0', 16],
  ['198.18.0.0', 15], ['198.51.100.0', 24], ['203.0.113.0', 24], ['224.0.0.0', 4], ['240.0.0.0', 4],
].map(([a, bits]) => [ipToInt(a), (~0 << (32 - bits)) >>> 0]);
const OWN = new Set();
for (const list of Object.values(os.networkInterfaces())) {
  for (const i of list || []) if (i.family === 'IPv4' || i.family === 4) OWN.add(ipToInt(i.address));
}
function isPublic(n) {
  if (n < 0 || OWN.has(n)) return false;
  for (const [base, mask] of DENY) if (((n & mask) >>> 0) === base) return false;
  return true;
}

/* The page side of the NAT (QEMU-slirp's numbers, as pl_wsnet.c sets them). */
const GW_IP = ipToInt('10.0.2.2');
const DNS_IP = ipToInt('10.0.2.3');

/*===========================================================================*/
/* DNS: answered here, so the relay knows which addresses a page may reach   */
/*===========================================================================*/

const resolver = new dns.promises.Resolver({ timeout: 4000 });
if (o.dns) {
  try { resolver.setServers(o.dns.split(',').map((s) => s.trim()).filter(Boolean)); }
  catch (e) { die(`--dns: ${e.message}`); }
}

const DNS_CACHE = new Map();           // name -> { rcode, ips, ttl, exp, private } | { pending }
const DNS_CACHE_MAX = 20000;
const RESOLVED = new Map();            // address -> { name, exp }: what pages may connect to
const RESOLVED_KEEP_MS = 2 * 3600e3;   // a page's resolver may keep an answer past its TTL
const RESOLVED_MAX = 100000;

function resolve4(name) {
  const e = DNS_CACHE.get(name);
  if (e) { if (e.pending) return e.pending; if (e.exp > Date.now()) return Promise.resolve(e); }
  const p = resolver.resolve4(name, { ttl: true }).then((recs) => {
    const all = recs.map((r) => ipToInt(r.address));
    const ips = all.filter(isPublic);
    const ttl = Math.max(30, Math.min(300, Math.min(...recs.map((r) => r.ttl))));
    return { rcode: 0, ips, ttl, private: ips.length === 0 && all.length > 0 };
  }, (err) => {
    const c = err && err.code;
    if (c === dns.NOTFOUND) return { rcode: 3, ips: [], ttl: 60 };
    if (c === dns.NODATA) return { rcode: 0, ips: [], ttl: 60 };
    return { rcode: 2, ips: [], ttl: 5 };
  }).then((r) => {
    r.exp = Date.now() + r.ttl * 1000;
    DNS_CACHE.delete(name);
    DNS_CACHE.set(name, r);
    if (DNS_CACHE.size > DNS_CACHE_MAX) DNS_CACHE.delete(DNS_CACHE.keys().next().value);
    return r;
  });
  DNS_CACHE.set(name, { pending: p });
  return p;
}

function noteResolved(ip, name) {
  RESOLVED.delete(ip);
  RESOLVED.set(ip, { name, exp: Date.now() + RESOLVED_KEEP_MS });
  if (RESOLVED.size > RESOLVED_MAX) RESOLVED.delete(RESOLVED.keys().next().value);
}
function resolvedName(ip) {
  const e = RESOLVED.get(ip);
  if (!e) return null;
  if (e.exp < Date.now()) { RESOLVED.delete(ip); return null; }
  return e.name;
}

/* Names no public resolver should answer for a page. */
const LOCAL_NAME = /(^|\.)(localhost|local|internal|intranet|lan|home|corp|arpa)$/;

/*===========================================================================*/
/* Checksums and headers                                                     */
/*===========================================================================*/

function sum16(b, off, len, acc) {
  let s = acc;
  const end = off + (len & ~1);
  for (let i = off; i < end; i += 2) s += (b[i] << 8) | b[i + 1];
  if (len & 1) s += b[off + len - 1] << 8;
  return s;
}
function fold(s) {
  while (s > 0xffff) s = (s & 0xffff) + Math.floor(s / 65536);
  return (~s) & 0xffff;
}
function pseudo(src, dst, proto, len) {
  return (src >>> 16) + (src & 0xffff) + (dst >>> 16) + (dst & 0xffff) + proto + len;
}

const seqDiff = (a, b) => (a - b) | 0;   // a - b as a signed 32-bit distance

/* The host name a connection's first bytes carry: a TLS ClientHello's SNI, or the
 * first HTTP request's Host. undefined: not enough bytes yet; null: none there. */
function peekHostName(b) {
  if (b[0] === 0x16) {                                 // a TLS handshake record
    if (b.length < 5) return undefined;
    const end = 5 + b.readUInt16BE(3);
    if (b.length < end) return end > 5 + 16384 ? null : undefined;
    let p = 5;
    if (b[p] !== 1) return null;                       // not a ClientHello
    p += 4 + 2 + 32;                                   // type + length, version, random
    if (p + 1 > end) return null; p += 1 + b[p];                    // session id
    if (p + 2 > end) return null; p += 2 + b.readUInt16BE(p);       // cipher suites
    if (p + 1 > end) return null; p += 1 + b[p];                    // compression methods
    if (p + 2 > end) return null;
    const extEnd = Math.min(end, p + 2 + b.readUInt16BE(p));
    p += 2;
    while (p + 4 <= extEnd) {
      const type = b.readUInt16BE(p), len = b.readUInt16BE(p + 2);
      p += 4;
      if (p + len > extEnd) return null;
      if (type === 0) {                                // server_name
        for (let q = p + 2; q + 3 <= p + len;) {
          const nt = b[q], nl = b.readUInt16BE(q + 1);
          q += 3;
          if (q + nl > p + len) return null;
          if (nt === 0) return b.toString('latin1', q, q + nl).toLowerCase().replace(/\.$/, '');
          q += nl;
        }
        return null;
      }
      p += len;
    }
    return null;
  }
  const head = b.indexOf('\r\n\r\n');
  if (head < 0) return b.length > 8192 ? null : undefined;
  const m = /\r\nhost:[ \t]*([^\r\n]*)/i.exec(b.toString('latin1', 0, head + 2));
  if (!m) return null;
  return m[1].trim().toLowerCase().replace(/:\d+$/, '').replace(/\.$/, '');
}

/*===========================================================================*/
/* TCP: the page's connections, each carried on a socket of the relay's     */
/*===========================================================================*/

const FIN = 0x01, SYN = 0x02, RST = 0x04, PSH = 0x08, ACK = 0x10;
const MSS_OURS = 1460;
const RX_CAP = 65535;                  // page->server bytes held (our window; we do not scale it)
const Q_HIGH = 256 * 1024;             // server->page bytes held: pause the server's socket above,
const Q_LOW = 64 * 1024;               // resume below
const RTO_INIT = 1000, RTO_MIN = 1000, RTO_MAX = 30000, RETRIES_MAX = 10;
const CONNECT_MS = 10000, LINGER_MS = 10000, IDLE_MS = 30 * 60000;

let FLOWS_TOTAL = 0;

/* A handler that, if it throws, closes its page (logged) instead of the relay. */
function guard(sess, fn) {
  return (...a) => { try { fn(...a); } catch (e) { sess.crash(e); } };
}

function tcpOptions(b) {
  const r = { mss: 0, ws: -1 };
  for (let i = 0; i < b.length;) {
    const kind = b[i];
    if (kind === 0) break;
    if (kind === 1) { i++; continue; }
    if (i + 1 >= b.length) break;
    const len = b[i + 1];
    if (len < 2 || i + len > b.length) break;
    if (kind === 2 && len === 4) r.mss = b.readUInt16BE(i + 2);
    if (kind === 3 && len === 3) r.ws = Math.min(14, b[i + 2]);
    i += len;
  }
  return r;
}

class Flow {
  constructor(sess, key, seg) {
    this.s = sess;
    this.key = key;
    this.gip = seg.src; this.gport = seg.sport;      // the page's end
    this.dip = seg.dst; this.dport = seg.dport;      // the server
    this.name = resolvedName(seg.dst) || intToIp(seg.dst);
    this.irs = seg.seq;
    this.rcv_nxt = (seg.seq + 1) >>> 0;
    this.iss = crypto.randomBytes(4).readUInt32BE(0);
    this.snd_una = this.snd_nxt = this.snd_max = this.iss;
    const opt = tcpOptions(seg.opts);
    this.mss = Math.max(536, Math.min(opt.mss || 536, MSS_OURS));
    this.gws = opt.ws;                               // the page's window scale; -1: none
    this.gwnd = seg.win;                             // a SYN's window is never scaled
    this.q = []; this.qOff = 0; this.qLen = 0;       // server bytes from snd_una on (in flight, then unsent)
    this.finQueued = false; this.finSent = false; this.finAcked = false; this.guestFin = false;
    this.rto = RTO_INIT; this.srtt = 0; this.rttvar = 0; this.retries = 0; this.timer = null;
    this.rttSeq = -1; this.rttT = 0; this.dup = 0;
    this.resent = 0; this.probes = 0;                // retransmit rounds; probes of a closed window
    this.held = null; this.heldLen = 0;              // first bytes held for the SNI/Host check
    this.checked = !ALLOW;
    this.up = 0; this.down = 0; this.t0 = Date.now(); this.last = this.t0;
    this.state = 'connecting';                       // -> synrcvd -> est -> linger
    this.paused = false; this.advWnd = RX_CAP; this.dead = false;
    FLOWS_TOTAL++;
    const sock = this.sock = net.connect({ host: intToIp(this.dip), port: this.dport, family: 4, allowHalfOpen: true });
    sock.setNoDelay(true);
    const g = (fn) => guard(sess, fn);
    sock.setTimeout(CONNECT_MS, g(() => { if (this.state === 'connecting') this.fail('connect timed out', true); }));
    sock.on('connect', g(() => this.onConnect()));
    sock.on('data', g((d) => this.onServerData(d)));
    sock.on('end', g(() => { this.finQueued = true; this.pump(false); this.maybeDone(); }));
    sock.on('drain', g(() => { if (this.state === 'est' && this.advWnd < 2 * this.mss) this.sendAck(); }));
    sock.on('error', g((e) => this.fail(e.code || e.message, true)));
    sock.on('close', g(() => { if (!this.finQueued) this.fail('the server closed', true); }));
  }

  label() { return `${this.name}:${this.dport}`; }
  inflight() { return seqDiff(this.snd_nxt, this.snd_una); }
  dataInFlight() {                                   // without our FIN while it is unacknowledged
    const n = this.inflight();
    return this.finSent && !this.finAcked ? Math.max(0, n - 1) : n;
  }
  rwnd() {
    const used = (this.sock ? this.sock.writableLength : 0) + this.heldLen;
    return Math.max(0, Math.min(65535, RX_CAP - used));
  }

  emit(seq, flags, opts, data) {
    this.advWnd = this.rwnd();
    this.s.tcpEmit(this.dip, this.dport, this.gip, this.gport, seq, (flags & ACK) ? this.rcv_nxt : 0,
      flags, this.advWnd, opts, data);
  }
  sendAck() { this.emit(this.snd_nxt, ACK, null, null); }

  onConnect() {
    if (this.dead || this.state !== 'connecting') return;
    this.sock.setTimeout(0);
    this.sock.setKeepAlive(true, 60000);
    this.state = 'synrcvd';
    this.sendSynAck();
  }

  sendSynAck() {
    const mss = [2, 4, MSS_OURS >> 8, MSS_OURS & 255];
    this.emit(this.iss, SYN | ACK, Buffer.from(this.gws >= 0 ? mss.concat([1, 3, 3, 0]) : mss), null);
    this.snd_nxt = (this.iss + 1) >>> 0;
    if (seqDiff(this.snd_nxt, this.snd_max) > 0) this.snd_max = this.snd_nxt;
    this.arm(false);
  }

  /* A segment from the page. */
  input(seg) {
    this.last = Date.now();
    const fl = seg.flags;
    if (fl & RST) return this.destroy('reset by the page');
    if (this.state === 'linger') { if (seg.data.length || (fl & FIN)) this.sendAck(); return; }
    if (fl & SYN) {
      if (seg.seq === this.irs) { if (this.state === 'synrcvd') this.sendSynAck(); return; }
      if (this.state !== 'connecting') this.sendAck();   // a SYN inside the connection: say where we are
      return;
    }
    if (this.state === 'connecting' || !(fl & ACK)) return;
    this.onAck(seg.ack, this.gws >= 0 ? seg.win * (1 << this.gws) : seg.win,
      seg.data.length === 0 && !(fl & FIN));
    if (this.dead) return;
    if (this.state === 'synrcvd') {
      if (seqDiff(this.snd_una, this.iss) <= 0) return;
      this.state = 'est';
      if (VERBOSE) this.s.note(`tcp ${this.label()} (${intToIp(this.dip)}) open`);
    }
    const dl = seg.data.length;
    if (dl || (fl & FIN)) {
      const skip = seqDiff(this.rcv_nxt, seg.seq);      // bytes of it we already have
      if (skip >= 0) {
        if (skip < dl && !this.guestFin) {
          const take = Math.min(dl - skip, this.rwnd());
          if (take > 0) {
            this.rcv_nxt = (this.rcv_nxt + take) >>> 0;
            this.toServer(seg.data.subarray(skip, skip + take));
            if (this.dead) return;
          }
        }
        if ((fl & FIN) && !this.guestFin && seqDiff((seg.seq + dl) >>> 0, this.rcv_nxt) === 0) {
          this.guestFin = true;
          this.rcv_nxt = (this.rcv_nxt + 1) >>> 0;
          if (!this.checked && this.heldLen) return this.refuse(null);
          this.sock.end();
        }
      }
      this.sendAck();                                   // also for a gap: the page sends again
    }
    this.pump(false);
    this.maybeDone();
  }

  onAck(ack, win, pure) {
    const acked = seqDiff(ack, this.snd_una);
    if (acked < 0) return;                              // an old one
    if (seqDiff(ack, this.snd_max) > 0) { this.sendAck(); return; }   // acks what was never sent
    if (this.state === 'synrcvd') {
      if (acked > 0) {
        this.snd_una = ack;
        if (seqDiff(this.snd_nxt, ack) < 0) this.snd_nxt = ack;
        this.retries = 0; this.rto = RTO_INIT; this.disarm();
      }
      this.gwnd = win;
      return;
    }
    if (acked > 0) {
      if (acked > this.qLen) this.finAcked = true;      // past the data: our FIN
      this.drop(Math.min(acked, this.qLen));
      this.snd_una = ack;
      if (seqDiff(this.snd_nxt, ack) < 0) this.snd_nxt = ack;   // after a rewind the page had more
      if (this.rttSeq >= 0 && seqDiff(ack, this.rttSeq) >= 0) { this.rttSample(Date.now() - this.rttT); this.rttSeq = -1; }
      this.retries = 0; this.dup = 0;
      if (this.paused && this.qLen < Q_LOW) { this.paused = false; this.sock.resume(); }
      if (this.inflight() > 0) this.arm(true); else this.disarm();
    } else if (pure && win === this.gwnd && this.inflight() > 0) {
      if (++this.dup === 3) this.fastRetransmit();
    }
    this.gwnd = win;
  }

  rttSample(ms) {
    if (!this.srtt) { this.srtt = ms; this.rttvar = ms / 2; }
    else { this.rttvar = 0.75 * this.rttvar + 0.25 * Math.abs(this.srtt - ms); this.srtt = 0.875 * this.srtt + 0.125 * ms; }
    this.rto = Math.max(RTO_MIN, Math.min(RTO_MAX, Math.round(this.srtt + 4 * this.rttvar)));
  }

  drop(n) {
    this.qLen -= n;
    while (n > 0) {
      const avail = this.q[0].length - this.qOff;
      if (n >= avail) { n -= avail; this.q.shift(); this.qOff = 0; }
      else { this.qOff += n; n = 0; }
    }
  }

  /* n queued bytes from off (relative to snd_una). */
  peek(off, n) {
    let i = 0, p = this.qOff + off;
    while (p >= this.q[i].length) { p -= this.q[i].length; i++; }
    if (p + n <= this.q[i].length) return this.q[i].subarray(p, p + n);
    const out = Buffer.allocUnsafe(n);
    for (let w = 0; w < n; i++, p = 0) {
      const k = Math.min(n - w, this.q[i].length - p);
      this.q[i].copy(out, w, p, p + k);
      w += k;
    }
    return out;
  }

  /* Send what the page's window allows; force: at least one byte (a probe of a closed window). */
  pump(force) {
    if (this.dead || this.state !== 'est') return;
    if (!force && this.s.backlogged()) return;          // the WebSocket's 'drain' pumps again
    let inflight = this.inflight();
    let dataIn = this.dataInFlight();
    let unsent = this.qLen - dataIn;
    let sent = false;
    while (unsent > 0) {
      let room = this.gwnd - inflight;
      if (room <= 0) { if (!force || sent) break; room = 1; }
      const n = Math.min(unsent, this.mss, room);
      this.emit(this.snd_nxt, ACK | PSH, null, this.peek(dataIn, n));
      if (this.rttSeq < 0) { this.rttSeq = (this.snd_nxt + n) >>> 0; this.rttT = Date.now(); }
      this.snd_nxt = (this.snd_nxt + n) >>> 0;
      inflight += n; dataIn += n; unsent -= n; sent = true;
      if (this.s.backlogged()) break;
    }
    if (unsent === 0 && this.finQueued && !this.finSent) {
      this.emit(this.snd_nxt, FIN | ACK, null, null);
      this.snd_nxt = (this.snd_nxt + 1) >>> 0;
      this.finSent = true;
    }
    if (seqDiff(this.snd_nxt, this.snd_max) > 0) this.snd_max = this.snd_nxt;
    if (this.inflight() > 0 || unsent > 0) this.arm(false); else this.disarm();
  }

  fastRetransmit() {
    this.rttSeq = -1;
    this.resent++;
    const dataIn = this.dataInFlight();
    if (dataIn > 0) this.emit(this.snd_una, ACK | PSH, null, this.peek(0, Math.min(this.mss, dataIn)));
    else if (this.finSent && !this.finAcked) this.emit(this.snd_una, FIN | ACK, null, null);
  }

  arm(restart) {
    if (this.timer && !restart) return;
    clearTimeout(this.timer);
    this.timer = setTimeout(guard(this.s, () => this.onRto()), this.rto);
  }
  disarm() { clearTimeout(this.timer); this.timer = null; }

  /* Nothing acknowledged in time: send it all again from the oldest (go-back-N).
   * A closed window is probed without limit; silence ends the connection. */
  onRto() {
    this.timer = null;
    if (this.dead) return;
    if (this.gwnd > 0 || this.state === 'synrcvd') {
      if (++this.retries > RETRIES_MAX) return this.fail('the page stopped acknowledging', true);
    }
    this.rto = Math.min(this.rto * 2, RTO_MAX);
    this.rttSeq = -1;
    if (this.state === 'synrcvd') return this.sendSynAck();
    if (this.gwnd === 0) this.probes++; else if (this.inflight() > 0) this.resent++;
    this.snd_nxt = this.snd_una;
    this.finSent = false;
    this.dup = 0;
    this.pump(true);
  }

  /* Bytes from the page for the server: with a name list, held until the first
   * bytes name an allowed host (TLS SNI or HTTP Host). */
  toServer(buf) {
    this.up += buf.length;
    if (!this.checked) {
      this.held = this.held ? Buffer.concat([this.held, buf]) : Buffer.from(buf);
      this.heldLen = this.held.length;
      const name = peekHostName(this.held);
      if (name === undefined) { if (this.heldLen > 16384) this.refuse(null); return; }
      if (!name || !nameAllowed(name)) return this.refuse(name);
      this.checked = true;
      buf = this.held;
      this.held = null; this.heldLen = 0;
    }
    this.sock.write(buf);
  }

  refuse(name) {
    this.s.deny(`${this.label()}${name ? ' as ' + name : ''}`,
      name ? 'the name it asks for is not in --allow-domains' : 'no host name in its first bytes (TLS SNI or HTTP Host)');
    this.fail(null, true);
  }

  onServerData(d) {
    this.last = Date.now();
    this.q.push(d);
    this.qLen += d.length;
    this.down += d.length;
    if (this.qLen > Q_HIGH && !this.paused) { this.paused = true; this.sock.pause(); }
    this.pump(false);
  }

  maybeDone() {
    if (this.dead || this.state === 'linger' || !this.guestFin || !this.finAcked) return;
    this.state = 'linger';                              // both sides closed: re-ACK late FINs a while
    this.disarm();
    if (!this.sock.writableLength) this.sock.destroy();   // else it closes once flushed (end() was called)
    this.closeNote('closed');
    this.timer = setTimeout(guard(this.s, () => this.destroy(null)), LINGER_MS);
  }

  fail(why, rst) {
    if (this.dead || this.state === 'linger') return;
    if (rst) {
      if (this.state === 'connecting') {               // the answer to the page's SYN
        this.s.tcpEmit(this.dip, this.dport, this.gip, this.gport, 0, this.rcv_nxt, RST | ACK, 0, null, null);
      } else this.emit(this.snd_max, RST | ACK, null, null);
    }
    this.destroy(why || 'refused');
  }

  closeNote(why) {
    if (this.noted) return;
    this.noted = true;
    const s = ((Date.now() - this.t0) / 1000).toFixed(1);
    if (VERBOSE || (why !== 'closed' && why !== 'reset by the page' && why !== 'refused' && why !== 'session closed'))
      this.s.note(`tcp ${this.label()} ${why}: up ${fmtBytes(this.up)}, down ${fmtBytes(this.down)}, ${s} s` +
        (this.resent ? `, ${this.resent} resends` : '') + (this.probes ? `, ${this.probes} window probes` : ''));
  }

  destroy(why) {
    if (this.dead) return;
    this.dead = true;
    clearTimeout(this.timer);
    this.timer = null;
    if (why) this.closeNote(why);
    if (this.sock) this.sock.destroy();
    FLOWS_TOTAL--;
    this.s.flows.delete(this.key);
  }
}

/*===========================================================================*/
/* A page: its WebSocket and its NAT                                         */
/*===========================================================================*/

const WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const WS_MSG_MAX = 65536, TOLD_MS = 4000;
const WS_BACKLOG = 1 << 20;            // queued to the page: stop sending new data above
const WS_DROP = 8 << 20;               // queued to the page: drop datagrams above (TCP resends)
const DNS_INFLIGHT_MAX = 16;

const SESSIONS = new Set();
const PER_IP = new Map();
const USAGE_DAY = new Map();           // visitor IP -> { bytes, t0 }
let nextSession = 1;

function usage(ip) {
  const now = Date.now();
  let u = USAGE_DAY.get(ip);
  if (!u || now - u.t0 > 86400e3) { u = { bytes: 0, t0: now }; USAGE_DAY.set(ip, u); }
  return u;
}
function overQuota(ip) { return o.quotaMb > 0 && usage(ip).bytes >= o.quotaMb * 1048576; }

function fmtBytes(n) {
  if (n < 1024) return `${n} B`;
  if (n < 1048576) return `${(n / 1024).toFixed(1)} KB`;
  return `${(n / 1048576).toFixed(1)} MB`;
}

class Session {
  constructor(sock, head, ip) {
    this.id = nextSession++;
    this.sock = sock;
    this.ip = ip;
    this.t0 = Date.now();
    this.lastRx = this.t0;
    this.rx = null;                    // bytes of a frame not yet whole
    this.frag = null; this.fragLen = 0; this.fragOp = 0;
    this.flows = new Map();
    this.opened = 0;
    this.dnsInFlight = 0;
    this.ipId = 0;
    this.bytesIn = 0; this.bytesOut = 0; this.badSums = 0;
    this.denied = new Set();
    this.closed = false; this.dead = false; this.corked = false; this.quotaHit = false;
    SESSIONS.add(this);
    PER_IP.set(ip, (PER_IP.get(ip) || 0) + 1);
    sock.setNoDelay(true);
    sock.setTimeout(0);
    sock.on('data', guard(this, (d) => this.onData(d)));
    sock.on('drain', guard(this, () => { for (const f of [...this.flows.values()]) f.pump(false); }));
    sock.on('end', () => { this.teardown('the page went away'); sock.destroy(); });   // the HTTP server's sockets are half-open
    sock.on('close', () => this.teardown('the page went away'));
    sock.on('error', () => {});
    this.tick = setInterval(guard(this, () => this.onTick()), 25000);
    log(`s${this.id} ${ip} connected (${SESSIONS.size} page${SESSIONS.size === 1 ? '' : 's'})`);
    if (head && head.length) this.onData(head);
  }

  note(msg) { log(`s${this.id} ${msg}`); }
  crash(e) {
    this.note(`internal error, closing the page: ${(e && e.stack) || e}`);
    try { this.close(1011, 'relay error'); } catch (x) { this.teardown('relay error'); }
  }
  deny(what, why) {
    const k = `${what}|${why}`;
    if (this.denied.has(k) || this.denied.size > 200) return;
    this.denied.add(k);
    this.note(`denied ${what}: ${why}`);
  }

  /* WebSocket frames from the page (RFC 6455; the page's are masked). */
  onData(d) {
    if (this.closed) return;
    this.lastRx = Date.now();
    let b = this.rx ? Buffer.concat([this.rx, d]) : d;
    let off = 0;
    for (;;) {
      if (this.closed) return;
      if (b.length - off < 2) break;
      const b0 = b[off], b1 = b[off + 1];
      const fin = (b0 & 0x80) !== 0, op = b0 & 0x0f;
      if (b0 & 0x70) return this.close(1002, 'reserved bits set');
      if (!(b1 & 0x80)) return this.close(1002, 'unmasked frame');
      let len = b1 & 0x7f, hdr = 2;
      if (len === 126) { if (b.length - off < 4) break; len = b.readUInt16BE(off + 2); hdr = 4; }
      else if (len === 127) {
        if (b.length - off < 10) break;
        if (b.readUInt32BE(off + 2) !== 0) return this.close(1009, 'message too big');
        len = b.readUInt32BE(off + 6); hdr = 10;
      }
      if (len > WS_MSG_MAX) return this.close(1009, 'message too big');
      if (b.length - off < hdr + 4 + len) break;
      const mk = off + hdr;
      const pl = Buffer.allocUnsafe(len);
      for (let i = 0; i < len; i++) pl[i] = b[mk + 4 + i] ^ b[mk + (i & 3)];
      off += hdr + 4 + len;
      if (op >= 8) {
        if (!fin || len > 125) return this.close(1002, 'bad control frame');
        if (op === 8) return this.close(1000, '');
        if (op === 9) this.wsWrite(0x8a, pl);
        continue;                                       // a pong: lastRx says it is alive
      }
      if (op === 0) {
        if (!this.frag) return this.close(1002, 'continuation without a message');
        this.frag.push(pl); this.fragLen += len;
        if (this.fragLen > WS_MSG_MAX) return this.close(1009, 'message too big');
        if (fin) { const m = Buffer.concat(this.frag); const fop = this.fragOp; this.frag = null; if (fop === 2) this.onDatagram(m); }
        continue;
      }
      if (op !== 1 && op !== 2) return this.close(1002, 'unknown opcode');
      if (this.frag) return this.close(1002, 'a message inside a message');
      if (!fin) { this.frag = [pl]; this.fragLen = len; this.fragOp = op; continue; }
      if (op === 2) this.onDatagram(pl);
    }
    this.rx = off < b.length ? b.subarray(off) : null;
  }

  wsWrite(b0, payload) {
    if (this.sock.destroyed) return;
    const n = payload.length;
    const hdr = n < 126 ? 2 : n < 65536 ? 4 : 10;
    const f = Buffer.allocUnsafe(hdr + n);
    f[0] = b0;
    if (hdr === 2) f[1] = n;
    else if (hdr === 4) { f[1] = 126; f.writeUInt16BE(n, 2); }
    else { f[1] = 127; f.writeUInt32BE(0, 2); f.writeUInt32BE(n, 6); }
    payload.copy(f, hdr);
    if (!this.corked) {
      this.corked = true;
      this.sock.cork();
      process.nextTick(() => { this.corked = false; this.sock.uncork(); });
    }
    this.sock.write(f);
  }

  backlogged() { return this.sock.writableLength > WS_BACKLOG; }

  charge(n) {
    if (o.quotaMb <= 0) return;
    const u = usage(this.ip);
    u.bytes += n;
    if (u.bytes >= o.quotaMb * 1048576 && !this.quotaHit) {
      this.quotaHit = true;
      setImmediate(() => {
        for (const s of SESSIONS) if (s.ip === this.ip) s.close(4002, `the daily quota (${o.quotaMb} MB) is used up`);
      });
    }
  }

  sendIp(p) {
    if (this.closed || this.sock.writableLength > WS_DROP) return;
    this.bytesOut += p.length;
    this.charge(p.length);
    this.wsWrite(0x82, p);
  }

  ipHeader(p, len, proto, src, dst) {
    this.ipId = (this.ipId + 1) & 0xffff;
    p[0] = 0x45; p[1] = 0;
    p.writeUInt16BE(len, 2); p.writeUInt16BE(this.ipId, 4); p.writeUInt16BE(0x4000, 6);   // DF
    p[8] = 64; p[9] = proto; p.writeUInt16BE(0, 10);
    p.writeUInt32BE(src >>> 0, 12); p.writeUInt32BE(dst >>> 0, 16);
    p.writeUInt16BE(fold(sum16(p, 0, 20, 0)), 10);
  }

  tcpEmit(sip, sp, dip, dp, seq, ack, flags, win, opts, data) {
    const ol = opts ? opts.length : 0, dl = data ? data.length : 0;
    const tl = 20 + ol + dl, len = 20 + tl;
    const p = Buffer.allocUnsafe(len);
    p.writeUInt16BE(sp, 20); p.writeUInt16BE(dp, 22);
    p.writeUInt32BE(seq >>> 0, 24); p.writeUInt32BE(ack >>> 0, 28);
    p[32] = ((20 + ol) / 4) << 4; p[33] = flags;
    p.writeUInt16BE(win, 34); p.writeUInt16BE(0, 36); p.writeUInt16BE(0, 38);
    if (ol) opts.copy(p, 40);
    if (dl) data.copy(p, 40 + ol);
    p.writeUInt16BE(fold(sum16(p, 20, tl, pseudo(sip, dip, 6, tl))), 36);
    this.ipHeader(p, len, 6, sip, dip);
    this.sendIp(p);
  }

  udpEmit(sip, sp, dip, dp, data) {
    const ul = 8 + data.length, len = 20 + ul;
    const p = Buffer.allocUnsafe(len);
    p.writeUInt16BE(sp, 20); p.writeUInt16BE(dp, 22); p.writeUInt16BE(ul, 24); p.writeUInt16BE(0, 26);
    data.copy(p, 28);
    p.writeUInt16BE(fold(sum16(p, 20, ul, pseudo(sip, dip, 17, ul))) || 0xffff, 26);
    this.ipHeader(p, len, 17, sip, dip);
    this.sendIp(p);
  }

  /* One IPv4 datagram from the page's kernel. */
  onDatagram(d) {
    this.bytesIn += d.length;
    this.charge(d.length);
    if (d.length < 20 || (d[0] >> 4) !== 4) return;
    const ihl = (d[0] & 15) * 4, tot = d.readUInt16BE(2);
    if (ihl < 20 || tot < ihl || tot > d.length) return;
    if (fold(sum16(d, 0, ihl, 0)) !== 0) return this.badSum('IPv4 header');
    if (d.readUInt16BE(6) & 0x3fff) return;             // a fragment: the page's stack does not send them
    const src = d.readUInt32BE(12), dst = d.readUInt32BE(16), l4 = d.subarray(ihl, tot);
    switch (d[9]) {
      case 6: this.tcpIn(src, dst, l4); break;
      case 17: this.udpIn(src, dst, l4); break;
      case 1: this.icmpIn(src, dst, l4); break;
      default: break;
    }
  }

  badSum(what) {
    if (this.badSums++ === 0) this.note(`dropping datagrams with a bad ${what} checksum (logged once)`);
  }

  tcpIn(src, dst, t) {
    if (t.length < 20) return;
    if (fold(sum16(t, 0, t.length, pseudo(src, dst, 6, t.length))) !== 0) return this.badSum('TCP');
    const doff = (t[12] >> 4) * 4;
    if (doff < 20 || doff > t.length) return;
    const seg = {
      src, dst, sport: t.readUInt16BE(0), dport: t.readUInt16BE(2), seq: t.readUInt32BE(4),
      ack: t.readUInt32BE(8), flags: t[13], win: t.readUInt16BE(14), opts: t.subarray(20, doff),
      data: t.subarray(doff),
    };
    const key = `${src}:${seg.sport}>${dst}:${seg.dport}`;
    let f = this.flows.get(key);
    if (f && f.state === 'linger' && (seg.flags & (SYN | ACK)) === SYN) { f.destroy(null); f = null; }   // the port reused
    if (f) return f.input(seg);
    if ((seg.flags & (SYN | ACK | RST)) === SYN) return this.tcpOpen(key, seg);
    if (!(seg.flags & RST)) this.tcpReset(seg);         // e.g. a connection of a previous session
  }

  /* RST for a segment no connection owns (RFC 793 "reset generation"). */
  tcpReset(seg) {
    const len = seg.data.length + ((seg.flags & SYN) ? 1 : 0) + ((seg.flags & FIN) ? 1 : 0);
    if (seg.flags & ACK) this.tcpEmit(seg.dst, seg.dport, seg.src, seg.sport, seg.ack, 0, RST, 0, null, null);
    else this.tcpEmit(seg.dst, seg.dport, seg.src, seg.sport, 0, (seg.seq + len) >>> 0, RST | ACK, 0, null, null);
  }

  tcpOpen(key, seg) {
    const what = `${resolvedName(seg.dst) || intToIp(seg.dst)}:${seg.dport}`;
    let why = null;
    if (!PORTS.has(seg.dport)) why = 'the port is not in --allow-ports';
    else if (!isPublic(seg.dst)) why = 'not a public address';
    else if (!o.anyIp && !resolvedName(seg.dst)) why = "not an address the relay's DNS handed out (--any-ip allows it)";
    else if (this.activeFlows() >= o.maxFlows) why = `the page has ${o.maxFlows} connections open (--max-flows)`;
    else if (FLOWS_TOTAL >= o.maxFlowsTotal) why = `the relay has ${o.maxFlowsTotal} connections open (--max-flows-total)`;
    if (why) { this.deny(what, why); return this.tcpReset(seg); }
    this.opened++;
    this.flows.set(key, new Flow(this, key, seg));
  }

  activeFlows() {
    let n = 0;
    for (const f of this.flows.values()) if (f.state !== 'linger') n++;
    return n;
  }

  udpIn(src, dst, u) {
    if (u.length < 8) return;
    const ulen = u.readUInt16BE(4);
    if (ulen < 8 || ulen > u.length) return;
    if (u.readUInt16BE(6) !== 0 && fold(sum16(u, 0, ulen, pseudo(src, dst, 17, ulen))) !== 0) return this.badSum('UDP');
    if (u.readUInt16BE(2) === 53 && (dst === DNS_IP || dst === GW_IP)) this.dnsIn(src, u.readUInt16BE(0), dst, u.subarray(8, ulen));
    /* nothing else over UDP: the relay carries TCP */
  }

  dnsIn(gip, gport, from, q) {
    if (q.length < 12 || q.length > 512) return;
    const id = q.readUInt16BE(0), flags = q.readUInt16BE(2);
    if (flags & 0x8000) return;                         // a response
    const reply = (rcode, ips, ttl, question) => this.dnsReply(gip, gport, from, id, flags & 0x0100, question, rcode, ips, ttl);
    if (((flags >> 11) & 15) !== 0 || q.readUInt16BE(4) !== 1) return reply(4, null, 0, Buffer.alloc(0));
    let p = 12;
    const labels = [];
    for (;;) {
      if (p >= q.length) return;
      const l = q[p++];
      if (l === 0) break;
      if (l > 63 || p + l > q.length) return;           // a pointer, or cut short
      labels.push(q.toString('latin1', p, p + l));
      p += l;
    }
    if (p + 4 > q.length) return;
    const qtype = q.readUInt16BE(p), qclass = q.readUInt16BE(p + 2);
    const question = q.subarray(12, p + 4);
    const name = labels.join('.').toLowerCase();
    if (!name || name.length > 253 || !/^[a-z0-9_-]+(\.[a-z0-9_-]+)+$/.test(name) || LOCAL_NAME.test(name)) return reply(3, null, 0, question);
    if (qclass !== 1) return reply(4, null, 0, question);
    if (!nameAllowed(name)) { this.deny(name, 'not in --allow-domains'); return reply(5, null, 0, question); }
    if (qtype === 28 || qtype === 64 || qtype === 65) return reply(0, null, 0, question);   // AAAA, SVCB, HTTPS: none (IPv4 only)
    if (qtype !== 1) return reply(4, null, 0, question);
    if (this.dnsInFlight >= DNS_INFLIGHT_MAX) return;   // the page asks again
    this.dnsInFlight++;
    resolve4(name).then(guard(this, (r) => {
      this.dnsInFlight--;
      if (this.closed) return;
      if (r.private) { this.deny(name, 'it resolves only to non-public addresses'); return reply(5, null, 0, question); }
      for (const ip of r.ips) noteResolved(ip, name);
      if (VERBOSE) this.note(`dns ${name} -> ${r.ips.length ? r.ips.map(intToIp).join(' ') : `rcode ${r.rcode}`}`);
      reply(r.rcode, r.ips.slice(0, 8), r.ttl, question);
    }));
  }

  dnsReply(gip, gport, from, id, rd, question, rcode, ips, ttl) {
    const n = ips ? ips.length : 0;
    const m = Buffer.alloc(12 + question.length + n * 16);
    m.writeUInt16BE(id, 0);
    m.writeUInt16BE(0x8000 | rd | 0x0080 | rcode, 2);   // response, RD echoed, RA
    m.writeUInt16BE(question.length ? 1 : 0, 4);
    m.writeUInt16BE(n, 6);
    question.copy(m, 12);
    let p = 12 + question.length;
    for (let i = 0; i < n; i++, p += 16) {
      m.writeUInt16BE(0xc00c, p);                       // the question's name
      m.writeUInt16BE(1, p + 2); m.writeUInt16BE(1, p + 4);
      m.writeUInt32BE(ttl, p + 6); m.writeUInt16BE(4, p + 10); m.writeUInt32BE(ips[i], p + 12);
    }
    this.udpEmit(from, 53, gip, gport, m);
  }

  /* Ping answers for the relay's own addresses (the gateway, DNS); the internet's need raw sockets. */
  icmpIn(src, dst, m) {
    if (m.length < 8 || m[0] !== 8 || (dst !== GW_IP && dst !== DNS_IP)) return;
    if (fold(sum16(m, 0, m.length, 0)) !== 0) return;
    const p = Buffer.allocUnsafe(20 + m.length);
    m.copy(p, 20);
    p[20] = 0; p.writeUInt16BE(0, 22);
    p.writeUInt16BE(fold(sum16(p, 20, m.length, 0)), 22);
    this.ipHeader(p, p.length, 1, dst, src);
    this.sendIp(p);
  }

  onTick() {
    if (Date.now() - this.lastRx > 75000) return this.close(1001, 'the page stopped answering');
    this.wsWrite(0x89, Buffer.alloc(0));                // a ping; the page's pong keeps it alive
    const now = Date.now();
    for (const f of this.flows.values()) if (f.state !== 'linger' && now - f.last > IDLE_MS) f.fail('idle', true);
  }

  /* A code of ours (4000 and up) goes as a text message first, "<code> <why>", and the close some seconds later: a host's proxy
   * (Render's) may end the page's connection without handing on the close, or what came just before it. */
  close(code, reason) {
    if (this.closed) return;
    const r = Buffer.from(reason || '', 'utf8').subarray(0, 120);
    const p = Buffer.allocUnsafe(2 + r.length);
    p.writeUInt16BE(code, 0);
    r.copy(p, 2);
    const end = () => {
      this.wsWrite(0x88, p);
      this.sock.end();
      setTimeout(() => this.sock.destroy(), 2000).unref();
    };
    this.closed = true;
    if (code >= 4000) { this.wsWrite(0x81, Buffer.from(`${code} ${reason}`)); setTimeout(end, TOLD_MS).unref(); } else end();
    this.teardown(reason || 'closed by the page');
  }

  teardown(why) {
    if (this.dead) return;
    this.dead = true;
    this.closed = true;
    clearInterval(this.tick);
    for (const f of [...this.flows.values()]) f.destroy('session closed');
    SESSIONS.delete(this);
    const n = (PER_IP.get(this.ip) || 1) - 1;
    if (n > 0) PER_IP.set(this.ip, n); else PER_IP.delete(this.ip);
    const min = ((Date.now() - this.t0) / 60000).toFixed(1);
    log(`s${this.id} ${this.ip} gone (${why}) after ${min} min: ${this.opened} connections, ` +
      `from the page ${fmtBytes(this.bytesIn)}, to it ${fmtBytes(this.bytesOut)}`);
  }
}

/*===========================================================================*/
/* HTTP: the page's files, and the WebSocket at /net                          */
/*===========================================================================*/

const MIME = {
  '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8', '.wasm': 'application/wasm', '.css': 'text/css; charset=utf-8',
  '.json': 'application/json', '.png': 'image/png', '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg',
  '.gif': 'image/gif', '.svg': 'image/svg+xml', '.ico': 'image/x-icon', '.webp': 'image/webp',
  '.woff': 'font/woff', '.woff2': 'font/woff2', '.img': 'application/octet-stream',
  '.bin': 'application/octet-stream',
};
const GZIP = new Set(['.html', '.js', '.mjs', '.wasm', '.css', '.json', '.svg', '.img', '.bin']);
const gzCache = new Map();             // real path -> { etag, p: Promise<Buffer> }

let ROOT = null, ROOT_REAL = null;

function notFound(res) { res.writeHead(404, { 'Content-Type': 'text/plain' }); res.end('not found\n'); }

async function serveStatic(req, res) {
  if (req.method !== 'GET' && req.method !== 'HEAD') { res.writeHead(405, { Allow: 'GET, HEAD' }); return res.end(); }
  let p, u;
  try { u = new URL(req.url, 'http://x'); p = decodeURIComponent(u.pathname); } catch (e) { res.writeHead(400); return res.end(); }
  if (p === '/') {                     // a redirect, not the page in place: it names its .wasm after its URL
    res.writeHead(302, { Location: `/${encodeURI(o.index)}${u.search}` });
    return res.end();
  }
  const ext = path.extname(p).toLowerCase();
  if (p.includes('\0') || p.split('/').some((s) => s.startsWith('.')) || !MIME[ext]) return notFound(res);
  const file = path.resolve(ROOT, `.${p}`);
  if (!file.startsWith(ROOT + path.sep)) return notFound(res);
  let real, st;
  try { real = await fs.promises.realpath(file); st = await fs.promises.stat(real); } catch (e) { return notFound(res); }
  if (!st.isFile() || !real.startsWith(ROOT_REAL + path.sep)) return notFound(res);
  const etag = `W/"${st.size.toString(16)}-${Math.floor(st.mtimeMs).toString(16)}"`;
  const h = {
    'Content-Type': MIME[ext], 'Cache-Control': 'no-cache', ETag: etag,
    'X-Content-Type-Options': 'nosniff', 'Referrer-Policy': 'no-referrer',
  };
  const gz = GZIP.has(ext) && st.size > 1024;
  if (gz) h.Vary = 'Accept-Encoding';
  if (req.headers['if-none-match'] === etag) { res.writeHead(304, h); return res.end(); }
  if (gz && /\bgzip\b/.test(req.headers['accept-encoding'] || '')) {
    let c = gzCache.get(real);
    if (!c || c.etag !== etag) {
      c = { etag, p: fs.promises.readFile(real).then((buf) => new Promise((ok, bad) => zlib.gzip(buf, { level: 6 }, (e, z) => (e ? bad(e) : ok(z))))) };
      gzCache.set(real, c);
      c.p.catch(() => gzCache.delete(real));
    }
    const z = await c.p;
    h['Content-Encoding'] = 'gzip';
    h['Content-Length'] = z.length;
    res.writeHead(200, h);
    return res.end(req.method === 'HEAD' ? undefined : z);
  }
  h['Content-Length'] = st.size;
  res.writeHead(200, h);
  if (req.method === 'HEAD') return res.end();
  fs.createReadStream(real).on('error', () => res.destroy()).pipe(res);
}

function onRequest(req, res) {
  if (o.noStatic) {
    if (req.url !== '/') return notFound(res);
    res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8', 'Cache-Control': 'no-store' });
    return res.end(req.method === 'HEAD' ? undefined : 'The network of the VayuOS simulator (browser_relay.js) is up.\n');
  }
  serveStatic(req, res).catch(() => { if (!res.headersSent) res.writeHead(500); res.end(); });
}

function clientIp(req) {
  let ip = req.socket.remoteAddress || '?';
  const own = o.ipHeader && req.headers[o.ipHeader.toLowerCase()];
  if (own) ip = String(own).trim();
  else if (o.trustProxy) {
    const x = req.headers['x-forwarded-for'];
    if (x) ip = String(x).split(',').pop().trim();
    else if (req.headers['x-real-ip']) ip = String(req.headers['x-real-ip']).trim();
  }
  return ip.replace(/^::ffff:/, '');
}

function originOk(req) {
  const origin = req.headers.origin;
  if (ORIGINS.has('*')) return true;
  if (!origin) return false;
  if (ORIGINS.has(origin)) return true;
  try { return new URL(origin).host === req.headers.host; } catch (e) { return false; }
}

function onUpgrade(req, sock, head) {
  const reject = (code, text) => {
    sock.end(`HTTP/1.1 ${code} ${text}\r\nConnection: close\r\nContent-Length: 0\r\n\r\n`);
    setTimeout(() => sock.destroy(), 1000).unref();
  };
  sock.on('error', () => {});
  let pathname;
  try { pathname = new URL(req.url, 'http://x').pathname; } catch (e) { return reject(400, 'Bad Request'); }
  if (pathname !== '/net') return reject(404, 'Not Found');
  const key = req.headers['sec-websocket-key'];
  if (req.method !== 'GET' || !key || String(req.headers.upgrade).toLowerCase() !== 'websocket' ||
      req.headers['sec-websocket-version'] !== '13') return reject(400, 'Bad Request');
  const ip = clientIp(req);
  if (!originOk(req)) { log(`refused ${ip}: the page's origin ${req.headers.origin || '(none)'} is not allowed (--origin)`); return reject(403, 'Forbidden'); }
  const accept = crypto.createHash('sha1').update(key + WS_GUID).digest('base64');
  const HELLO = `HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ${accept}\r\n\r\n`;
  /* A page is not told the status of a WebSocket refused, only that there is none: it is let in, told why (as Session.close
   * does it; not in one go with the greeting, for the same proxies), and closed. */
  const turnAway = (code, why) => {
    const r = Buffer.from(`${code} ${why}`, 'utf8');
    sock.write(HELLO);
    sock.on('data', () => {});
    sock.on('end', () => sock.destroy());
    setTimeout(() => { if (!sock.destroyed) sock.write(Buffer.concat([Buffer.from([0x81, r.length]), r])); }, 200).unref();
    setTimeout(() => { if (!sock.destroyed) sock.end(Buffer.from([0x88, 2, code >> 8, code & 255])); }, TOLD_MS).unref();
    setTimeout(() => sock.destroy(), TOLD_MS + 2000).unref();
  };
  if (overQuota(ip)) return turnAway(4002, `the daily quota (${o.quotaMb} MB) is used up`);
  if ((PER_IP.get(ip) || 0) >= o.perIp) { log(`refused ${ip}: ${o.perIp} pages open (--per-ip)`); return turnAway(4003, `${o.perIp} pages of this address are open`); }
  if (SESSIONS.size >= o.maxSessions) { log(`refused ${ip}: ${o.maxSessions} pages open (--max-sessions)`); return turnAway(4003, `${o.maxSessions} pages are open`); }
  sock.write(HELLO);
  new Session(sock, head, ip);   // eslint-disable-line no-new
}

/*===========================================================================*/
/* Start                                                                     */
/*===========================================================================*/

if (!o.noStatic) {
  if (!o.root) die('--root <dir> is required: the browser build (or --no-static)');
  ROOT = path.resolve(o.root);
  try { ROOT_REAL = fs.realpathSync(ROOT); } catch (e) { die(`--root: ${e.message}`); }
  if (!fs.existsSync(path.join(ROOT, o.index))) console.warn(`browser_relay: warning: ${path.join(ROOT, o.index)} does not exist`);
}
const loopback = /^(127\.|localhost$|::1$)/.test(o.host);
if (!loopback && !ALLOW && !o.open) {
  die(`listening on ${o.host} without --allow-domains makes this an open proxy for anyone who\n` +
    'opens the page. Pass --allow-domains <list|@file> (tools/browser_relay_domains.txt has the\n' +
    "bundled apps' hosts), or --open to run it anyway.");
}
if ((o.cert && !o.key) || (!o.cert && o.key)) die('--cert and --key go together');

function readTls() {
  try { return { cert: fs.readFileSync(o.cert), key: fs.readFileSync(o.key) }; }
  catch (e) { die(`TLS: ${e.message}`); }
  return null;
}
const server = o.cert ? https.createServer(readTls(), onRequest) : http.createServer(onRequest);
server.on('upgrade', onUpgrade);
server.on('clientError', (e, sock) => { try { sock.end('HTTP/1.1 400 Bad Request\r\n\r\n'); } catch (x) { /* gone */ } });
server.on('error', (e) => die(`${o.host}:${o.port}: ${e.message}`));
server.listen(o.port, o.host, () => {
  const scheme = o.cert ? 'https' : 'http';
  const shown = o.host.includes(':') ? `[${o.host}]` : o.host;
  log(`browser_relay on ${scheme}://${shown}:${o.port}/ ${o.noStatic ? '(WebSocket only)' : `serving ${ROOT}`}`);
  log(`  pages reach: ${ALLOW ? `${ALLOW.size} names (and subdomains)` : 'any public name (no --allow-domains)'}, ` +
    `ports ${o.allowPorts}${o.anyIp ? ', any public address' : ''}; ` +
    `limits: ${o.maxSessions} pages, ${o.perIp} per IP, ${o.maxFlows} connections each, ` +
    `${o.quotaMb ? `${o.quotaMb} MB per IP per day` : 'no daily quota'}`);
});

setInterval(() => {                    // forget yesterday's usage
  const now = Date.now();
  for (const [ip, u] of USAGE_DAY) if (now - u.t0 > 86400e3) USAGE_DAY.delete(ip);
}, 3600e3).unref();

process.on('SIGHUP', () => {
  if (!o.cert) return;
  try { server.setSecureContext({ cert: fs.readFileSync(o.cert), key: fs.readFileSync(o.key) }); log('TLS certificate reloaded'); }
  catch (e) { log(`TLS reload failed: ${e.message}`); }
});
function shutdown() {
  log('shutting down');
  for (const s of [...SESSIONS]) s.close(1001, 'the relay is shutting down');
  server.close();
  setTimeout(() => process.exit(0), 500).unref();
}
process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
