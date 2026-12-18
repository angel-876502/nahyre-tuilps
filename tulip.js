'use strict';
/* ASCII tulip bouquet: a 3D point cloud rendered into a grid of text cells. */
(function (root) {
  const TAU = Math.PI * 2, PI = Math.PI;
  const CFG = {
    INTRO: 4.0, LOOP: 11.0, CAM: 17.0, VIEW_W: 5.3, CENTER_H: -0.55, TILT: 20, TURN: 23,
    SWAY: 0.05, BREATH: 0.22, BRIGHT: 1.55, OUTLINE: 0.52, TRANSLUCENCY: 0.42, SUN_SHADOW: 0.30, SUN_DRIFT: 0.9,
    PETALS: 110, FALLING: 24
  };
  const EMPTY_M = 0, TULIP_M = 1, STEM_M = 2, LEAF_M = 3, BLOSSOM_M = 4, PAPER_M = 5, RIBBON_M = 6, PETAL_M = 7;
  const TOKENS = [
    [' ', ' ', ' '],
    ['(;)', 'tulip()', 'tulip{}bloom()'],
    ['|;', 'stem|', 'stem()'],
    [';,', 'leaf;', 'leaf()'],
    ['*', '*o', '@*'],
    [':;', 'wrap=', 'paper[]='],
    ['=-', 'bow()', 'ribbon[]'],
    ['~', 'petal', 'petal']
  ];
  const TULIPS = [[0.05, -0.95], [-0.95, -0.55], [0.95, -0.50], [-0.50, 0.25], [0.52, 0.30], [-1.30, 0.50], [1.28, 0.55], [0.02, 1.05]];
  const LEAF_COUNT = 12, SPRAY_COUNT = 12, BLOSSOMS = 11;
  const TULIP_H = 1.24, TULIP_W = 1.16;
  const KNOT = [0, -2.30, 0];
  const KL = (() => { const v = [-0.62, 0.55, 0.56], l = Math.hypot(...v); return v.map(x => x / l); })();

  const PINK = [246, 112, 146], DEEP = [206, 30, 86], PALE = [255, 230, 226], BASE = [244, 226, 170];
  const STEM = [112, 150, 70], LEAF_L = [116, 160, 66], LEAF_D = [22, 56, 26], TWIG = [116, 136, 60];
  const BLOSSOM_COLORS = [[255, 246, 224], [255, 246, 224], [236, 150, 168], [188, 196, 134]];
  const PAPER_L = [250, 228, 196], PAPER_D = [150, 108, 76], RIB_L = [255, 176, 180], RIB_D = [176, 78, 92];
  const SUN = [255, 232, 198], SHADE = [228, 184, 170], GLOW = [255, 214, 140];
  const ANTHER = [92, 62, 40], PISTIL = [222, 218, 132];
  const SHINE = [0, 0.10, 0.08, 0.12, 0.05, 0.08, 0.40, 0.10];
  const AMBIENT = [0, 0.50, 0.42, 0.36, 0.66, 0.42, 0.50, 0.60];

  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  const sstep = (a, b, x) => { x = clamp((x - a) / (b - a), 0, 1); return x * x * (3 - 2 * x); };
  const lerp = (a, b, t) => a + (b - a) * t;
  const fmod = (x, m) => ((x % m) + m) % m;
  const mixc = (a, b, t) => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
  const V = {
    add: (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]],
    sub: (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]],
    scl: (a, k) => [a[0] * k, a[1] * k, a[2] * k],
    dot: (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2],
    cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]],
    norm: a => { const l = Math.hypot(a[0], a[1], a[2]) || 1e-9; return [a[0] / l, a[1] / l, a[2] / l]; }
  };
  const Z3 = [0, 0, 0];

  function mulberry(seed) {
    return () => {
      seed |= 0; seed = seed + 0x6D2B79F5 | 0;
      let t = Math.imul(seed ^ seed >>> 15, 1 | seed);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }
  const gauss = R => Math.sqrt(-2 * Math.log(R() + 1e-12)) * Math.cos(TAU * R());

  function bez(p, n) {
    const o = [];
    for (let i = 0; i < n; i++) {
      const t = i / (n - 1), u = 1 - t;
      o.push([0, 1, 2].map(k => u * u * u * p[0][k] + 3 * t * u * u * p[1][k] + 3 * t * t * u * p[2][k] + t * t * t * p[3][k]));
    }
    return o;
  }
  const plen = p => { let s = 0; for (let i = 1; i < p.length; i++) s += Math.hypot(...V.sub(p[i], p[i - 1])); return s; };
  function resample(path, n) {
    const o = [];
    for (let i = 0; i < n; i++) {
      const f = i / (n - 1) * (path.length - 1), a = Math.floor(f), b = Math.min(a + 1, path.length - 1), t = f - a;
      o.push([lerp(path[a][0], path[b][0], t), lerp(path[a][1], path[b][1], t), lerp(path[a][2], path[b][2], t)]);
    }
    return o;
  }
  const grad1 = p => p.map((_, i) => {
    const a = p[Math.max(i - 1, 0)], b = p[Math.min(i + 1, p.length - 1)], d = Math.min(i + 1, p.length - 1) - Math.max(i - 1, 0);
    return V.scl(V.sub(b, a), 1 / d);
  });
  function tube(path, radii, sp) {
    const n = Math.max(3, Math.floor(plen(path) / sp)), c = resample(path, n);
    const rmax = Math.max(...radii);
    const m = Math.max(6, Math.floor(TAU * rmax / sp)), tan = grad1(c).map(V.norm);
    const pts = [], nrm = [];
    for (let i = 0; i < n; i++) {
      const f = i / (n - 1) * (radii.length - 1), a = Math.floor(f), b = Math.min(a + 1, radii.length - 1);
      const r = lerp(radii[a], radii[b], f - a);
      const side = V.norm(V.cross(tan[i], [0.31, 0.22, 0.92])), up = V.cross(side, tan[i]);
      for (let j = 0; j < m; j++) {
        const an = TAU * j / m, nr = V.add(V.scl(side, Math.cos(an)), V.scl(up, Math.sin(an)));
        nrm.push(nr); pts.push(V.add(c[i], V.scl(nr, r)));
      }
    }
    return { pts, nrm };
  }
  function gridNormals(G) {
    const R = G.length, Cn = G[0].length;
    return G.map((row, i) => row.map((_, j) => {
      const dr = V.sub(G[Math.min(i + 1, R - 1)][j], G[Math.max(i - 1, 0)][j]);
      const dc = V.sub(G[i][Math.min(j + 1, Cn - 1)], G[i][Math.max(j - 1, 0)]);
      return V.norm(V.cross(dr, dc));
    }));
  }
  const lin = (n, a, b, end = true) => Array.from({ length: n }, (_, i) => n === 1 ? a : a + (b - a) * i / (end ? n - 1 : n));
  const prof = (vals, s) => {
    const K = [0, 0.14, 0.42, 0.75, 1];
    let i = 0; while (i < 3 && s > K[i + 1]) i++;
    const t = clamp((s - K[i]) / (K[i + 1] - K[i]), 0, 1), e = 0.5 - 0.5 * Math.cos(PI * t);
    return lerp(vals[i], vals[i + 1], e);
  };

  class Cloud {
    constructor() { this.off = []; this.loc = []; this.opn = []; this.nrm = []; this.nro = []; this.col = []; this.mat = []; this.itm = []; this.ar = []; this.bend = []; this.n = 0; }
    push(o, l, lo, n, no, c, m, it, ar) {
      this.off.push(o[0], o[1], o[2]); this.loc.push(l[0], l[1], l[2]); this.opn.push(lo[0], lo[1], lo[2]);
      this.nrm.push(n[0], n[1], n[2]); this.nro.push(no[0], no[1], no[2]); this.col.push(c[0], c[1], c[2]);
      this.mat.push(m); this.itm.push(it); this.ar.push(ar || 0);
      this.bend.push(m >= 1 && m <= 4 ? Math.pow(clamp(o[1] / 4, 0, 1.3), 2) : 0);
      this.n++;
    }
    freeze() {
      for (const k of ['off', 'loc', 'opn', 'nrm', 'nro', 'col', 'ar', 'bend']) this[k] = new Float32Array(this[k]);
      this.mat = new Uint8Array(this.mat); this.itm = new Uint16Array(this.itm);
    }
  }

  class Scene {
    constructor(w, h, cellW, cellH) {
      this.w = w; this.h = h; this.cellW = cellW; this.cellH = cellH;
      this.cols = Math.ceil(w / cellW); this.rows = Math.ceil(h / cellH);
      this.cx = w / 2; this.cy = h / 2; this.focal = w * CFG.CAM / CFG.VIEW_W;
      this.sp = 0.97 * cellW / this.focal * CFG.CAM;
      this.rnd = mulberry(7); this.grain = mulberry(9);
      this.items = []; this.C = new Cloud();
      this._paper(); this._ribbon();
      TULIPS.forEach(([x, z], k) => this._tulip(k, [x, 1.55 - 0.24 * x * x - 0.62 * z, z]));
      for (let k = 0; k < LEAF_COUNT; k++) this._leaf(k);
      for (let k = 0; k < SPRAY_COUNT; k++) this._spray(k);
      this.C.freeze();
      const ni = this.items.length;
      this.G = new Float32Array(ni); this.BL = new Float32Array(ni); this.SW = new Float32Array(ni * 3);
      this.EN = new Float32Array(ni * 3); this.VIS = new Uint8Array(ni);
      this._petals();
      const cap = this.C.n + this.PN * this.PT;
      this.px = new Float32Array(cap); this.py = new Float32Array(cap); this.pz = new Float32Array(cap);
      this.pcell = new Int32Array(cap); this.pidx = new Int32Array(cap); this.pfresh = new Float32Array(cap);
      this.pnx = new Float32Array(cap); this.pny = new Float32Array(cap); this.pnz = new Float32Array(cap);
      const cells = this.rows * this.cols;
      this.near = new Float32Array(cells); this.acc = new Float32Array(cells * 3); this.cnt = new Uint16Array(cells);
      this.cmat = new Uint8Array(cells); this.filled = new Float32Array(cells);
      this.out = new Float32Array(cells * 3);
    }

    _paper() {
      const C = this.C, sp = this.sp * 1.2, it = this.items.length;
      this.items.push({ kind: 'paper' });
      [[5, 0.5], [7, 0.1]].forEach(([corners, turn], layer) => {
        const na = Math.floor(TAU * 2.6 / sp), ns = Math.floor(5.8 / sp);
        const A = lin(na, -PI, PI, false), S = lin(ns, 0, 1);
        const meta = [], G = S.map(s => A.map(a => {
          const side = Math.abs(a) / PI, wedge = Math.abs(fmod(a / TAU * corners + turn, 1) * 2 - 1);
          const limit = 0.35 + 0.50 * sstep(0, 0.55, side) + 0.10 * sstep(0.5, 1, side);
          const q = s * (limit + 0.12 * wedge * sstep(0.05, 0.3, side) - 0.05 * layer);
          const fold = Math.sin(a * 9 + 1.4 * layer) + 0.5 * Math.sin(a * 16 + 2.0);
          const lip = sstep(0.80, 1, s) * (1 - sstep(0.35, 0.75, side));
          let r = 0.30 + 2.35 * Math.pow(q, 0.8) + 0.10 * layer * sstep(0.1, 0.5, q) + 0.14 * lip;
          r += 0.055 * fold * sstep(0, 0.2, q) * (1 - 0.6 * q);
          const y = 5 * q - 0.16 * lip * lip;
          meta.push({ q, s, side, fold });
          return [r * Math.sin(a), y, r * Math.cos(a)];
        }));
        const N = gridNormals(G);
        let k = 0;
        for (let i = 0; i < ns; i++) for (let j = 0; j < na; j++, k++) {
          const m = meta[k];
          if (layer === 1 && m.side > 0.62 && m.s < 0.80) continue;
          const tone = 0.66 + 0.16 * m.fold * (1 - 0.6 * m.q) + 0.10 * m.s - 0.35 * Math.exp(-Math.pow(m.q / 0.07, 2));
          let c = mixc(PAPER_D, PAPER_L, clamp(tone, 0, 1));
          c = mixc(c, [255, 244, 216], 0.8 * sstep(0.975, 0.99, m.s));
          C.push(G[i][j], Z3, Z3, N[i][j], N[i][j], c, PAPER_M, it, 0.15 + 0.85 * m.q);
        }
      });
      const na = Math.floor(TAU * 1.4 / sp), ns = Math.floor(2.5 / sp);
      const A = lin(na, 0, TAU, false), S = lin(ns, 0, 1), meta = [];
      const G = S.map(s => A.map(a => {
        const fold = Math.sin(a * 7) + 0.5 * Math.sin(a * 12 + 1);
        const r = (0.30 + 0.72 * Math.sin(PI / 2 * Math.pow(s, 0.8))) * (1 + 0.10 * fold * (1 - 0.4 * s));
        meta.push({ s, a, fold });
        return [r * Math.sin(a), -1.75 * s + 0.05 * fold * s, r * Math.cos(a)];
      }));
      const N = gridNormals(G); let k = 0;
      for (let i = 0; i < ns; i++) for (let j = 0; j < na; j++, k++) {
        const m = meta[k]; if (Math.cos(m.a) <= -0.55) continue;
        C.push(G[i][j], Z3, Z3, N[i][j], N[i][j], mixc(PAPER_D, PAPER_L, clamp(0.55 + 0.26 * m.fold + 0.15 * m.s, 0, 1)), PAPER_M, it, 0.45 * m.s);
      }
    }

    _ribbon() {
      const C = this.C, sp = this.sp, it = this.items.length;
      this.items.push({ kind: 'ribbon' });
      const na = Math.floor(TAU * 0.5 / sp), nh = Math.max(6, Math.floor(0.30 / sp));
      const A = lin(na, 0, TAU, false), H = lin(nh, -1, 1);
      const band = H.map(h => A.map(a => [0.40 * Math.sin(a), 0.13 * h, 0.40 * Math.cos(a)]));
      const bn = gridNormals(band);
      H.forEach((h, i) => A.forEach((a, j) => {
        C.push(Z3, band[i][j], band[i][j], bn[i][j], bn[i][j], mixc(RIB_D, RIB_L, clamp(0.6 + 0.3 * Math.cos(h * 7), 0, 1)),
          RIBBON_M, it, 0.30 * Math.abs(fmod(a - PI, TAU) / PI - 1));
      }));
      const front = [0, 0.02, 0.46];
      for (const sign of [-1, 1]) {
        const loop = bez([[0, 0, 0], [sign * 1.25, 0.95, 0.20], [sign * 1.75, -0.70, 0.34], [0, 0, 0.10]], 80);
        const tail = bez([[0, 0, 0.05], [sign * 0.35, -0.50, 0.42], [sign * 0.50, -1.15, 0.75], [sign * 1.05, -2.05, 0.80]], 60);
        for (const [path, width] of [[loop, 0.14], [tail, 0.15]]) {
          const n = Math.floor(plen(path) / sp * 1.2), center = resample(path, n);
          const flat = grad1(center).map(g => V.norm(V.cross(g, [0, 0, 1])));
          const across = flat.map(f => V.norm(V.add(V.scl(f, 0.8), [0, 0, 0.5])));
          const nv = Math.max(7, Math.floor(2 * width / sp * 1.2)), Vv = lin(nv, -1, 1);
          const T = lin(n, 0, 1);
          const G = center.map((c, i) => Vv.map(v => {
            const w = width * (0.35 + 0.65 * sstep(0, 0.2, T[i]));
            return V.add(V.add(front, c), V.scl(across[i], w * v));
          }));
          const N = gridNormals(G);
          G.forEach((row, i) => row.forEach((p, j) => {
            const tone = clamp(0.55 + 0.35 * Math.sin(9 * T[i] + sign) + 0.25 * Math.pow(Math.abs(Vv[j]), 4), 0, 1);
            C.push(Z3, p, p, N[i][j], N[i][j], mixc(RIB_D, RIB_L, tone), RIBBON_M, it, 0.32 + 0.68 * T[i]);
          }));
        }
      }
      for (let i = 0; i < 90; i++) {
        const b = V.norm([gauss(this.grain), gauss(this.grain), gauss(this.grain)]);
        const p = [front[0] + b[0] * 0.15, front[1] + 0.0 + b[1] * 0.14, front[2] + 0.08 + b[2] * 0.10];
        C.push(Z3, p, p, b, b, RIB_L, RIBBON_M, it, 0.28);
      }
    }

    _stem(end, radius, color, mat, item) {
      const e = V.sub(end, KNOT);
      const path = bez([[0, 0, 0], [e[0] * 0.15, e[1] * 0.35, e[2] * 0.15], [e[0] * 0.75, e[1] * 0.68, e[2] * 0.75], e], 40);
      const { pts, nrm } = tube(path, [radius], this.sp);
      pts.forEach((p, i) => this.C.push(p, Z3, Z3, nrm[i], nrm[i], color, mat, item));
      return path;
    }

    _tulip(k, base) {
      const R = this.rnd, sp = this.sp * 0.55, C = this.C, item = this.items.length, head = V.sub(base, KNOT);
      this.items.push({ kind: 'plant', span: [0.14, 0.88], delay: k / (TULIPS.length - 1), phase: R() * TAU, dir: V.norm(head) });
      const size = 1.12 * (0.88 + 0.22 * R()), deep = 0.55 * R(), loose = 0.35 + 0.65 * R();
      const path = this._stem(base, 0.06, STEM, STEM_M, item), L = path.length;
      const ax = V.norm(V.add(V.add(V.norm(V.sub(path[L - 1], path[L - 6])), [(R() - .5) * .4, (R() - .5) * .4, (R() - .5) * .4]), [0, 0, 0.12]));
      const ref = Math.abs(ax[1]) > 0.9 ? [0, 0, 1] : [0, 1, 0];
      const side = V.norm(V.cross(ref, ax)), other = V.cross(side, ax), spin = R() * TAU, cs = Math.cos(spin), sn = Math.sin(spin);
      const e1 = V.add(V.scl(side, cs), V.scl(other, sn)), e2 = V.sub(V.scl(other, cs), V.scl(side, sn));
      const frame = p => V.add(V.add(V.scl(e1, p[0]), V.scl(ax, p[1])), V.scl(e2, p[2]));
      const closedK = [0.04, 0.25, 0.35, 0.27, 0.08], openK = [0.04, 0.29, 0.43, 0.41, 0.35].map((v, i) => closedK[i] + loose * (v - closedK[i]));
      const NS = Math.max(8, Math.floor(1.25 * TULIP_H / sp)), NU = Math.max(6, Math.floor(1.15 / sp));
      for (let p = 0; p < 6; p++) {
        const outer = p % 2 === 0, turn = (R() - .5) * .2, tall = 0.93 + 0.13 * R(), lean = -0.03 + 0.08 * R(), wave = R() * TAU;
        const drops = outer ? [0, 1, 2].map(() => ({ s0: 0.25 + 0.6 * R(), u0: (R() - .5) * 1.4, d: 0.026 + 0.014 * R() })) : [];
        const GC = [], GO = [], COL = [];
        for (let i = 0; i < NS; i++) {
          const s = i / (NS - 1), outline = Math.pow(Math.sin(PI * (0.15 + 0.62 * s)), 0.65) * Math.pow(1 - Math.pow(s, 6), 0.55);
          const rc = [], ro = [], cr = [];
          for (let j = 0; j < NU; j++) {
            const u = -1 + 2 * j / (NU - 1), ang = TAU * p / 6 + turn + 62 * PI / 180 * outline * u;
            const mk = (vals, flare) => {
              let r = prof(vals, s) * TULIP_W * ((outer ? 1.07 : 0.90) + 0.060 * u - 0.07 * u * u);
              r += lean * flare * s * s + 0.020 * Math.exp(-Math.pow(u / 0.10, 2)) * Math.sin(PI * s);
              r += 0.010 * Math.cos(u * 11) * Math.sin(PI * s);
              r += (0.012 * Math.sin(5 * u + wave) * Math.abs(u) + 0.05 * flare * (1 - u * u)) * Math.pow(s, 5);
              const h = TULIP_H * tall * s * (outer ? 1 : 1.04) - 0.035 * flare * Math.pow(s, 6);
              return frame(V.scl([r * Math.cos(ang), h, r * Math.sin(ang)], size));
            };
            rc.push(mk(closedK, 0)); ro.push(mk(openK, loose));
            const border = 0.70 + 0.07 * Math.sin(17 * s + wave) + 0.05 * Math.sin(31 * s + 2 * wave * Math.sign(u)) - 0.30 * sstep(0.55, 1, s);
            const flame = sstep(border + 0.20, border - 0.22, Math.abs(u));
            let c = mixc(PALE, PINK, flame * (0.55 + 0.45 * sstep(1, 0.6, s)));
            const heart = Math.exp(-Math.pow(u / (0.48 - 0.22 * s), 2)) * sstep(0.98, 0.40, s);
            c = mixc(c, DEEP, clamp(0.72 * heart + deep * 0.45 * flame, 0, 1));
            const vein = Math.pow(0.5 + 0.5 * Math.cos(u * 14 * (1 - 0.2 * s) + 0.5 * Math.sin(5 * s + wave)), 3);
            c = mixc(c, DEEP, 0.42 * vein * flame);
            c = c.map(x => x * (0.94 + 0.06 * Math.sin(u * 47 + s * 9 + wave)));
            c = mixc(c, PALE, 0.35 * Math.exp(-Math.pow(u / 0.07, 2)) * sstep(0.95, 0.5, s) * sstep(0.1, 0.3, s));
            c = mixc(c, BASE, 0.85 * sstep(0.22, 0.02, s));
            if (!outer) { const f = 0.92 - 0.34 * sstep(0.35, 0.95, Math.abs(u)) * sstep(0.98, 0.70, s); c = c.map(x => x * f); }
            for (const d of drops) {
              const ds = (s - d.s0) * TULIP_H, du = (u - d.u0) * 0.42;
              const dk = 1 - 0.30 * Math.exp(-(Math.pow(ds + 0.9 * d.d, 2) + du * du) / (d.d * d.d));
              c = mixc(c.map(x => x * dk), [255, 255, 255], 0.92 * Math.exp(-(ds * ds + du * du) / Math.pow(0.75 * d.d, 2)));
            }
            cr.push(c);
          }
          GC.push(rc); GO.push(ro); COL.push(cr);
        }
        const NC = gridNormals(GC), NO = gridNormals(GO);
        for (let i = 0; i < NS; i++) for (let j = 0; j < NU; j++) C.push(head, GC[i][j], GO[i][j], NC[i][j], NO[i][j], COL[i][j], TULIP_M, item);
      }
      for (let j = 0; j < 7; j++) {
        const a = TAU * j / 6, out = j === 6 ? Z3 : [Math.cos(a) * 0.13, 0, Math.sin(a) * 0.13], tl = j === 6 ? 0.46 : 0.50;
        const line = [V.scl(out, 0.4), V.add(out, [0, tl * 0.5, 0]), V.add(V.scl(out, 1.15), [0, tl, 0])].map(p => frame(V.scl(p, size)));
        const { pts, nrm } = tube(line, j === 6 ? [0.05, 0.05, 0.07] : [0.014, 0.018, 0.036], sp);
        const per = pts.length;
        pts.forEach((p, i) => C.push(head, p, p, nrm[i], nrm[i], j === 6 || i / per <= 0.45 ? PISTIL : ANTHER, STEM_M, item));
      }
    }

    _leaf(k) {
      const R = this.rnd, sp = this.sp, C = this.C, item = this.items.length;
      const az = TAU * k * 0.618, reach = 0.7 + 1.05 * R();
      const x = reach * Math.sin(az), z = reach * Math.cos(az) * 0.8;
      const end = V.sub([x, 1.55 - 0.24 * x * x - 0.62 * z - 0.55 * R(), z], KNOT);
      this.items.push({ kind: 'plant', span: [0.14, 0.88], delay: k / LEAF_COUNT, phase: R() * TAU, dir: V.norm(end) });
      const path = resample(bez([[0, 0, 0], [end[0] * .2, end[1] * .35, end[2] * .2], [end[0] * .6, end[1] * .75, end[2] * .6], end], 60), Math.max(8, Math.floor(5.0 / sp)));
      const out = V.norm([x + 1e-6, 0, z]), sd = V.norm(V.add(V.cross([0, 1, 0], out), V.scl(out, (R() - .5))));
      const nv = Math.max(5, Math.floor(0.55 / sp)), Vv = lin(nv, -1, 1), wmax = 0.17 + 0.08 * R();
      const G = path.map((p, i) => {
        const t = i / (path.length - 1), w = wmax * Math.pow(Math.sin(PI * Math.pow(t, 1.5)), 0.8);
        return Vv.map(v => V.add(V.add(p, V.scl(sd, w * v)), V.scl(out, 0.10 * v * v)));
      });
      const N = gridNormals(G);
      G.forEach((row, i) => row.forEach((p, j) => {
        const t = i / (path.length - 1), v = Vv[j];
        const tone = clamp(0.20 + 0.60 * t - 0.30 * Math.exp(-Math.pow(v / 0.16, 2)) + 0.12 * Math.cos(v * 16), 0, 1);
        C.push(p, Z3, Z3, N[i][j], N[i][j], mixc(LEAF_D, LEAF_L, tone), LEAF_M, item);
      }));
    }

    _spray(k) {
      const R = this.rnd, sp = this.sp, C = this.C, item = this.items.length;
      const az = TAU * k * 0.618, reach = 1.85 * Math.sqrt((k + 0.5) / SPRAY_COUNT);
      let x = reach * Math.sin(az), z = reach * Math.cos(az) * (Math.cos(az) > 0 ? 0.55 : 0.85);
      if (z > 0) x *= 0.82;
      const lift = z < -0.3 ? 0.75 + 0.35 * R() : 0.30 * R() + 0.42;
      const end = [x, 1.55 - 0.24 * x * x - 0.62 * z + lift, z];
      this.items.push({ kind: 'plant', span: [0.26, 0.92], delay: k / SPRAY_COUNT, phase: R() * TAU, dir: V.norm(V.sub(end, KNOT)) });
      const path = this._stem(end, 0.014, TWIG, STEM_M, item);
      const color = BLOSSOM_COLORS[Math.floor(R() * BLOSSOM_COLORS.length)];
      const nb = Math.max(14, Math.floor(0.10 / (sp * sp)));
      const ball = Array.from({ length: nb }, () => V.norm([gauss(this.grain), gauss(this.grain), gauss(this.grain)]));
      for (let j = 0; j < BLOSSOMS; j++) {
        const root = path[Math.floor(path.length * (0.80 + 0.19 * R()))];
        const dir = V.norm([gauss(R), gauss(R) + 0.9, gauss(R)]), e = V.add(root, V.scl(dir, 0.16 + 0.28 * R()));
        const nt = Math.max(4, Math.floor(0.5 / sp));
        for (let i = 0; i < nt; i++) {
          const p = V.add(root, V.scl(V.sub(e, root), i / (nt - 1)));
          C.push(p, Z3, Z3, [0, 0.5, 0.8], [0, 0.5, 0.8], TWIG.map(c => c * 0.9), STEM_M, item);
        }
        const rad = 0.032 + 0.022 * R(), cm = 0.85 + 0.2 * R(), cc = color.map(c => c * cm);
        for (const b of ball) { const l = V.scl(b, rad); C.push(e, l, l, b, b, cc, BLOSSOM_M, item); }
      }
    }

    _petals() {
      const R = mulberry(10), n = CFG.PETALS, ROWS = 8, COLS = 6;
      const S = lin(ROWS, 0, 1), U = lin(COLS, -1, 1);
      const G = S.map(s => U.map(u => { const w = 0.40 * Math.pow(Math.sin(PI * (0.10 + 0.82 * s)), 0.7); return [w * u, 0.16 * u * u + 0.22 * (s - .5) * (s - .5), s - 0.5]; }));
      const N = gridNormals(G);
      this.PT = ROWS * COLS; this.PN = n;
      this.shape = new Float32Array(this.PT * 3); this.shapeN = new Float32Array(this.PT * 3); this.shapeC = new Float32Array(this.PT * 3);
      let k = 0;
      S.forEach((s, i) => U.forEach((u, j) => {
        this.shape.set(G[i][j], k * 3); this.shapeN.set(N[i][j], k * 3);
        this.shapeC.set(mixc(mixc(BASE, PINK, sstep(0, 0.35, s)), PALE, 0.7 * u * u), k * 3); k++;
      }));
      this.pv = Array.from({ length: n }, (_, i) => ({
        size: 0.17 + 0.13 * R(), axis: V.norm([gauss(R), gauss(R), gauss(R)]), angle: R() * TAU, drift: R() * TAU,
        spin: 2 + Math.floor(R() * 3), launch: 0, around: TAU * (i % 3) / 3 + gauss(R) * 0.16, spread: 0.92 + 0.22 * R(),
        start: (i * 0.618) % 1, home: (i % 2 ? -1 : 1) * Math.pow(0.2 + 0.8 * R(), 0.6) * CFG.VIEW_W * 0.52,
        depth: i % 4 === 0 ? 2.7 : -3.2, tint: 0.82 + 0.23 * R()
      }));
      const order = Array.from({ length: n }, (_, i) => i).sort(() => R() - 0.5);
      order.forEach((p, i) => { this.pv[p].launch = (1 - 0.52) * i / (n - 1); });
    }

    render(sec, out) {
      const C = this.C, T = Math.min(1, sec / CFG.INTRO), phase = TAU * (sec - CFG.INTRO) / CFG.LOOP;
      const items = this.items, G = this.G, BL = this.BL, SW = this.SW, EN = this.EN, VIS = this.VIS;
      for (let i = 0; i < items.length; i++) {
        const it = items[i];
        if (it.kind === 'paper') { G[i] = sstep(0, 1, T / 0.42); VIS[i] = G[i] > 0; BL[i] = 0; continue; }
        if (it.kind === 'ribbon') { G[i] = clamp((T - 0.62) / 0.35, 0, 1); VIS[i] = G[i] > 0; BL[i] = 0; continue; }
        const [b, e] = it.span, len = 0.52 * (e - b), begin = b + it.delay * (e - b - len);
        const grow = clamp((T - begin) / len, 0, 1), glide = Math.pow(1 - grow, 2.4);
        const dip = 0.09 * Math.pow(Math.sin(PI * clamp((grow - 0.62) / 0.38, 0, 1)), 2);
        const mag = 8.5 * glide - dip;
        EN[i * 3] = it.dir[0] * mag + 0.16 * glide * Math.sin(5 * grow + it.phase);
        EN[i * 3 + 1] = it.dir[1] * mag; EN[i * 3 + 2] = it.dir[2] * mag;
        G[i] = 1; VIS[i] = grow > 0;
        const late = 0.52 + 0.35 * it.delay * 0.48, bl = sstep(0, 1, (T - late) / (0.65 * 0.48));
        BL[i] = bl * (1 - CFG.BREATH * (0.5 - 0.5 * Math.cos(phase + it.phase * 0.3)));
        const f = CFG.SWAY * (1 - glide);
        SW[i * 3] = f * Math.sin(2 * phase + it.phase); SW[i * 3 + 1] = 0; SW[i * 3 + 2] = f * Math.cos(phase + it.phase);
      }
      const M = this._mat(phase), cols = this.cols, rows = this.rows, cw = this.cellW, ch = this.cellH;
      const focal = this.focal, cx = this.cx, cy = this.cy, CAM = CFG.CAM, CH = CFG.CENTER_H;
      const near = this.near; near.fill(Infinity);
      const { px, py, pz, pcell, pidx, pfresh } = this;
      let n = 0;
      const off = C.off, loc = C.loc, opn = C.opn, ar = C.ar, bend = C.bend, itm = C.itm, mat = C.mat;
      for (let i = 0; i < C.n; i++) {
        const it = itm[i]; if (!VIS[it]) continue;
        const g = G[it], a = ar[i]; if (a > 1.25 * g) continue;
        const i3 = i * 3, bl = BL[it], bd = bend[i], isPaper = mat[i] === PAPER_M, sp = isPaper ? 0.30 + 0.70 * g : 1;
        const x = KNOT[0] + off[i3] * sp + loc[i3] + (opn[i3] - loc[i3]) * bl + SW[it * 3] * bd + EN[it * 3];
        const y = KNOT[1] + off[i3 + 1] + loc[i3 + 1] + (opn[i3 + 1] - loc[i3 + 1]) * bl + SW[it * 3 + 1] * bd + EN[it * 3 + 1];
        const z = KNOT[2] + off[i3 + 2] * sp + loc[i3 + 2] + (opn[i3 + 2] - loc[i3 + 2]) * bl + SW[it * 3 + 2] * bd + EN[it * 3 + 2];
        const X = M[0] * x + M[1] * y + M[2] * z, Y = M[3] * x + M[4] * y + M[5] * z, Z = M[6] * x + M[7] * y + M[8] * z;
        const depth = CAM - Z, sc = focal / depth, sx = cx + sc * X, sy = cy - sc * (Y - CH);
        const col = Math.floor(sx / cw), row = Math.floor(sy / ch);
        if (col < 0 || col >= cols || row < 0 || row >= rows) continue;
        const cell = row * cols + col;
        px[n] = X; py[n] = Y; pz[n] = Z; pcell[n] = cell; pidx[n] = i;
        pfresh[n] = isPaper && T < 1 ? 0.95 * Math.exp(-(1.25 * g - a) / 0.07) * sstep(1, 0.8, g) : 0;
        if (depth < near[cell]) near[cell] = depth;
        n++;
      }
      const solid = n;
      this._petalPoints(T, phase, n, M);
      n = this.pn;
      // depths for petals were stored in pz as Z; compute cells
      const { pnx, pny, pnz } = this;
      for (let q = solid; q < n; q++) {
        const depth = CAM - pz[q], sc = focal / depth, sx = cx + sc * px[q], sy = cy - sc * (py[q] - CH);
        const col = Math.floor(sx / cw), row = Math.floor(sy / ch);
        if (col < 0 || col >= cols || row < 0 || row >= rows) { pcell[q] = -1; continue; }
        pcell[q] = row * cols + col;
        if (depth < near[pcell[q]]) near[pcell[q]] = depth;
      }
      // shade
      const acc = this.acc, cnt = this.cnt, cmat = this.cmat; acc.fill(0); cnt.fill(0); cmat.fill(0);
      const colA = C.col, nrmA = C.nrm, nroA = C.nro;
      const sunDrift = CFG.SUN_DRIFT * Math.sin(phase);
      for (let q = 0; q < n; q++) {
        const cell = pcell[q]; if (cell < 0) continue;
        const depth = CAM - pz[q]; if (depth > near[cell] + 0.045) continue;
        let nx, ny, nz, m, r, g, b, i = pidx[q];
        if (q < solid) {
          const it = itm[i], bl = BL[it], i3 = i * 3;
          const ax = nrmA[i3] + (nroA[i3] - nrmA[i3]) * bl, ay = nrmA[i3 + 1] + (nroA[i3 + 1] - nrmA[i3 + 1]) * bl, az = nrmA[i3 + 2] + (nroA[i3 + 2] - nrmA[i3 + 2]) * bl;
          nx = M[0] * ax + M[1] * ay + M[2] * az; ny = M[3] * ax + M[4] * ay + M[5] * az; nz = M[6] * ax + M[7] * ay + M[8] * az;
          m = mat[i]; r = colA[i3]; g = colA[i3 + 1]; b = colA[i3 + 2];
        } else { nx = pnx[q]; ny = pny[q]; nz = pnz[q]; m = PETAL_M; r = this.pcol[q * 3]; g = this.pcol[q * 3 + 1]; b = this.pcol[q * 3 + 2]; }
        const nl = Math.hypot(nx, ny, nz) || 1; nx /= nl; ny /= nl; nz /= nl;
        let vx = -px[q], vy = -py[q], vz = CAM - pz[q]; const vl = Math.hypot(vx, vy, vz); vx /= vl; vy /= vl; vz /= vl;
        if (nx * vx + ny * vy + nz * vz < 0) { nx = -nx; ny = -ny; nz = -nz; }
        const nk = nx * KL[0] + ny * KL[1] + nz * KL[2];
        const diffuse = Math.max((nk + 0.30) / 1.30, 0);
        let hx = KL[0] + vx, hy = KL[1] + vy, hz = KL[2] + vz; const hl = Math.hypot(hx, hy, hz);
        const mirror = Math.max((nx * hx + ny * hy + nz * hz) / hl, 0);
        const across = px[q] * 0.80 + py[q] * 0.60 - pz[q] * 0.25 + sunDrift;
        const sun = sstep(-0.35, 0.35, Math.sin(across * 1.55 + 0.9) + 0.45);
        const through = (m === TULIP_M || m === PETAL_M || m === LEAF_M) ? Math.max(-nk, 0) : 0;
        const amb = AMBIENT[m];
        const light = (amb + (1.12 - amb) * diffuse + CFG.TRANSLUCENCY * through) * (1 - CFG.SUN_SHADOW * (1 - sun));
        const spec = 255 * SHINE[m] * sun * Math.pow(mirror, 20), fr = pfresh[q];
        const lr = light * lerp(SHADE[0], SUN[0], sun) / 255, lg = light * lerp(SHADE[1], SUN[1], sun) / 255, lb = light * lerp(SHADE[2], SUN[2], sun) / 255;
        acc[cell * 3] += r * lr + spec + GLOW[0] * fr; acc[cell * 3 + 1] += g * lg + spec + GLOW[1] * fr; acc[cell * 3 + 2] += b * lb + spec + GLOW[2] * fr;
        cnt[cell]++;
        if (depth <= near[cell] + 1e-6) cmat[cell] = m;
      }
      // contact outline + color finish
      const filled = this.filled, total = rows * cols, outc = out || this.out, fade = 0.55 + 0.45 * sstep(0, 0.7, T);
      for (let c = 0; c < total; c++) filled[c] = (cnt[c] && cmat[c] !== PETAL_M) ? near[c] : 99;
      let letters = 0;
      for (let row = 0; row < rows; row++) for (let col = 0; col < cols; col++) {
        const c = row * cols + col, k = cnt[c];
        if (!k) { outc[c * 3] = outc[c * 3 + 1] = outc[c * 3 + 2] = 0; continue; }
        let f = 1;
        if (cmat[c] !== PETAL_M) {
          const f0 = filled[c];
          const cl = Math.min(row > 0 ? filled[c - cols] : 99, row < rows - 1 ? filled[c + cols] : 99, col > 0 ? filled[c - 1] : 99, col < cols - 1 ? filled[c + 1] : 99);
          f = 1 - CFG.OUTLINE * sstep(0.06, 0.35, f0 - cl);
        }
        const mul = f * CFG.BRIGHT * fade / k;
        let r = acc[c * 3] * mul, g = acc[c * 3 + 1] * mul, b = acc[c * 3 + 2] * mul;
        const mx = Math.max(r, g, b, 255), s = 255 / mx;
        outc[c * 3] = r * s; outc[c * 3 + 1] = g * s; outc[c * 3 + 2] = b * s;
      }
      return { T, phase };
    }

    _mat(phase) {
      const yaw = CFG.TURN * PI / 180 * Math.sin(phase), tilt = CFG.TILT * PI / 180;
      const cy = Math.cos(yaw), sy = Math.sin(yaw), cx = Math.cos(tilt), sx = Math.sin(tilt);
      return [cy, 0, sy, sx * sy, cx, -sx * cy, -cx * sy, sx, cx * cy];
    }

    _petalPoints(T, phase, start, M) {
      const pv = this.pv, PT = this.PT, shape = this.shape, shapeN = this.shapeN, shapeC = this.shapeC;
      const count = T < 1 ? CFG.PETALS : CFG.FALLING, tilt = CFG.TILT * PI / 180;
      if (!this.pcol || this.pcol.length < this.px.length * 3) this.pcol = new Float32Array(this.px.length * 3);
      let n = start;
      for (let i = 0; i < count; i++) {
        const p = pv[i], fall = fmod(p.start + phase / TAU, 1);
        let x = p.home + 0.40 * Math.sin(phase + p.drift) + 0.14 * Math.sin(3 * phase + p.drift), y = 5.7 - 11.6 * fall, z = p.depth;
        let size = p.size * sstep(0, 0.03, fall) * sstep(1, 0.97, fall), angle = p.angle + p.spin * phase;
        if (T < 1) {
          const pr = clamp((T - p.launch) / 0.52, 0, 1), orbit = p.around + TAU * 1.6 * Math.pow(pr, 0.85);
          const radius = p.spread * (1.30 + 2.30 * Math.pow(pr, 0.75)), height = -5.4 + 11.6 * Math.pow(pr, 1.15), toward = radius * Math.cos(orbit);
          const sx = radius * Math.sin(orbit), sy = height * Math.cos(tilt) - toward * Math.sin(tilt), sz = height * Math.sin(tilt) + toward * Math.cos(tilt);
          const settle = i < CFG.FALLING ? sstep(0.50, 1, T) : 0;
          x = lerp(sx, x, settle); y = lerp(sy, y, settle); z = lerp(sz, z, settle);
          size = size * settle + p.size * sstep(0, 0.08, pr) * sstep(1, 0.94, pr) * (1 - settle);
          if (i < CFG.FALLING) size *= sstep(0.15, 0.9, Math.abs(2 * settle - 1));
          angle += 5 * pr;
        }
        size *= 1 - sstep(0.2, -0.5, x) * sstep(-4.0, -4.7, y);
        if (size <= 0.01) continue;
        const c = Math.cos(angle), s = Math.sin(angle), a = p.axis, oc = 1 - c;
        const r00 = c + a[0] * a[0] * oc, r01 = -a[2] * s + a[0] * a[1] * oc, r02 = a[1] * s + a[0] * a[2] * oc;
        const r10 = a[2] * s + a[1] * a[0] * oc, r11 = c + a[1] * a[1] * oc, r12 = -a[0] * s + a[1] * a[2] * oc;
        const r20 = -a[1] * s + a[2] * a[0] * oc, r21 = a[0] * s + a[2] * a[1] * oc, r22 = c + a[2] * a[2] * oc;
        for (let k = 0; k < PT; k++, n++) {
          const k3 = k * 3, sx = shape[k3], sy = shape[k3 + 1], sz = shape[k3 + 2];
          this.px[n] = (r00 * sx + r01 * sy + r02 * sz) * size + x;
          this.py[n] = (r10 * sx + r11 * sy + r12 * sz) * size + y;
          this.pz[n] = (r20 * sx + r21 * sy + r22 * sz) * size + z;
          const nx = shapeN[k3], ny = shapeN[k3 + 1], nz = shapeN[k3 + 2];
          this.pnx[n] = r00 * nx + r01 * ny + r02 * nz; this.pny[n] = r10 * nx + r11 * ny + r12 * nz; this.pnz[n] = r20 * nx + r21 * ny + r22 * nz;
          this.pcol[n * 3] = shapeC[k3] * p.tint; this.pcol[n * 3 + 1] = shapeC[k3 + 1] * p.tint; this.pcol[n * 3 + 2] = shapeC[k3 + 2] * p.tint;
          this.pidx[n] = -1;
          this.pfresh[n] = 0.14 * (1 - sstep(0.6, 1, T));
          this.pcell[n] = 0;
        }
      }
      this.pn = n;
    }
  }

  root.TulipCore = { Scene, TOKENS, CFG, TULIPS, mulberry, sstep };
})(typeof window !== 'undefined' ? window : globalThis);

/* ---------- page ---------- */
if (typeof document !== 'undefined') (function () {
  const { Scene, TOKENS, CFG, TULIPS, mulberry, sstep } = window.TulipCore;
  const TAU = Math.PI * 2;
  const canvas = document.getElementById('stage'), ctx = canvas.getContext('2d');
  const btnPause = document.getElementById('pause'), btnReplay = document.getElementById('replay');
  const FONT = '"JetBrains Mono", ui-monospace, Menlo, Consolas, monospace';
  let scene, W, H, dpr, cellW, cellH, fs, seconds = 0, paused = false, last = 0, acc = 0;
  const reduce = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const R = mulberry(11), dust = Array.from({ length: 60 }, () => ({ x: R(), y: R(), o: R(), g: R(), sp: 1 + Math.floor(R() * 2) }));

  function setup() {
    const box = canvas.parentElement.getBoundingClientRect();
    W = Math.max(240, Math.floor(box.width)); H = Math.floor(W * 16 / 9);
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    canvas.width = W * dpr; canvas.height = H * dpr; canvas.style.height = H + 'px';
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    cellW = W / Math.round(Math.min(96, Math.max(60, W / 5.2))); cellH = cellW * 1.7; fs = cellW / 0.6;
    scene = new Scene(W, H, cellW, cellH);
  }

  function frame(sec) {
    const out = scene.render(sec), T = out.T, phase = out.phase, cols = scene.cols, rows = scene.rows, col = scene.out;
    ctx.globalCompositeOperation = 'source-over';
    ctx.fillStyle = '#050505'; ctx.fillRect(0, 0, W, H);
    // light shafts
    const fadeIn = sstep(0.15, 0.95, T);
    ctx.globalCompositeOperation = 'lighter';
    const halo = ctx.createRadialGradient(W * 0.5, H * 0.66, 0, W * 0.5, H * 0.66, W * 0.9);
    halo.addColorStop(0, `rgba(255,170,100,${0.17 * fadeIn})`); halo.addColorStop(1, 'rgba(255,170,100,0)');
    ctx.fillStyle = halo; ctx.fillRect(0, 0, W, H);
    const sx = -0.25 * W, sy = -0.20 * W;
    for (let k = 0; k < 16; k++) {
      const a = 0.55 + k * 0.075 + 0.03 * Math.sin(phase + k), wd = 0.022 + 0.012 * Math.sin(k * 1.7);
      const strength = (0.5 + 0.5 * Math.sin(k * 2.3 + phase * 0.8 + 1)) * 0.14 * fadeIn;
      const L = H * 1.8, x1 = sx + Math.cos(a - wd) * L, y1 = sy + Math.sin(a - wd) * L, x2 = sx + Math.cos(a + wd) * L, y2 = sy + Math.sin(a + wd) * L;
      const g = ctx.createLinearGradient(sx, sy, sx + Math.cos(a) * L * 0.8, sy + Math.sin(a) * L * 0.8);
      g.addColorStop(0, `rgba(255,176,104,${strength})`); g.addColorStop(1, 'rgba(255,176,104,0)');
      ctx.fillStyle = g; ctx.beginPath(); ctx.moveTo(sx, sy); ctx.lineTo(x1, y1); ctx.lineTo(x2, y2); ctx.fill();
    }
    ctx.globalCompositeOperation = 'source-over';
    // characters
    ctx.font = `700 ${fs}px ${FONT}`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    let letters = 0;
    const mats = scene.cmat;
    for (let row = 0; row < rows; row++) for (let c = 0; c < cols; c++) {
      const i = row * cols + c, r = col[i * 3], g = col[i * 3 + 1], b = col[i * 3 + 2];
      const light = 0.30 * r + 0.59 * g + 0.11 * b; if (light < 6) continue;
      const m = mats[i], tier = (light > 52) + (light > 118), tok = TOKENS[m][tier], ch = tok[(c + 5 * row) % tok.length];
      const x = c * cellW, y = row * cellH;
      ctx.fillStyle = `rgb(${r * 0.34 | 0},${g * 0.34 | 0},${b * 0.34 | 0})`; ctx.fillRect(x, y, cellW + 0.5, cellH + 0.5);
      ctx.fillStyle = `rgb(${r | 0},${g | 0},${b | 0})`; ctx.fillText(ch, x + cellW / 2, y + cellH / 2);
      letters++;
    }
    // dust
    const turn = phase / TAU;
    for (const d of dust) {
      const at = (((d.y - d.sp * turn) % 1) + 1) % 1, px = (d.x + 0.02 * Math.sin(phase + TAU * d.o)) * W, py = at * H;
      const rr = Math.floor(py / cellH), cc = Math.floor(px / cellW);
      if (rr < 0 || rr >= rows || cc < 0 || cc >= cols || mats[rr * cols + cc]) continue;
      const shine = Math.pow(0.5 + 0.5 * Math.sin(3 * phase + TAU * d.g), 2) * Math.sin(Math.PI * at) * sstep(0.3, 1, T);
      ctx.fillStyle = `rgba(255,206,130,${shine})`; ctx.fillText('.+*'[Math.floor(d.g * 3)], px, py);
    }
    // dedication above the tulips
    const ts = W * 0.085; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    ctx.font = `italic 400 ${ts}px Fraunces, Georgia, serif`;
    ctx.shadowColor = 'rgba(246,112,146,0.55)'; ctx.shadowBlur = ts * 0.4;
    ctx.fillStyle = `rgba(255,214,226,${sstep(0.45, 1, T)})`; ctx.fillText('for Nahyre', W / 2, H * 0.075);
    ctx.shadowBlur = 0; ctx.shadowColor = 'transparent';
    // HUD
    const hs = Math.max(11, W * 0.026), mg = W * 0.052; ctx.font = `${hs}px ${FONT}`; ctx.textAlign = 'left'; ctx.textBaseline = 'alphabetic';
    let bloom = Math.min(1, Math.max(0, T < 1 ? sstep(0.5, 1, T) : 1));
    const lines = [[`tulips ${TULIPS.length}   bloom ${String(Math.round(bloom * 100)).padStart(3)}%`, '#828282'], [`letters ${letters.toLocaleString('en-US')}`, '#828282']];
    lines.forEach(([s, c], k) => { ctx.fillStyle = c; ctx.fillText(s, mg, H - mg - (lines.length - 1 - k) * hs * 1.3); });
  }

  function loop(now) {
    requestAnimationFrame(loop);
    if (!last) last = now;
    const dt = Math.min((now - last) / 1000, 0.1); last = now;
    if (!paused) seconds += dt;
    acc += dt; if (acc < 1 / 32 && !(paused === 'once')) return;
    acc = 0; frame(seconds); if (paused === 'once') paused = true;
  }
  function setPaused(p) { paused = p; btnPause.textContent = p ? 'Play' : 'Pause'; btnPause.setAttribute('aria-pressed', String(p)); }
  btnPause.onclick = () => setPaused(!paused);
  btnReplay.onclick = () => { seconds = 0; setPaused(false); };
  addEventListener('keydown', e => { if (e.code === 'Space') { e.preventDefault(); setPaused(!paused); } else if (e.key === 'r') btnReplay.click(); });
  let rt; addEventListener('resize', () => { clearTimeout(rt); rt = setTimeout(() => { setup(); frame(seconds); }, 150); });

  const start = () => {
    setup(); if (reduce) { seconds = CFG.INTRO + 2; setPaused(true); }
    frame(seconds); document.body.classList.add('ready'); requestAnimationFrame(loop);
  };
  (document.fonts && document.fonts.load ? Promise.all([document.fonts.load('700 12px "JetBrains Mono"'), document.fonts.load('italic 400 20px Fraunces')]).catch(() => { }) : Promise.resolve()).then(start);
})();
