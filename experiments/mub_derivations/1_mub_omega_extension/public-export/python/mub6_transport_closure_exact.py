#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""DETERMINISTIC TRANSPORT CLOSURE for the d=6 global-wall exact certificate.

Removes the single residual asterisk of mub6_global_wall_exact_certificate
(commit 4a0d69f + hardening): the transport/extraction step — that the
polynomial identity

   (ID)   ztilde(v)^T Q ztilde(v) = G_hom(v) |v|^4   for ALL v in C^6

holds — was verified by exact rational SPOT CHECKS (Schwartz–Zippel).
This module certifies (ID) DETERMINISTICALLY.  Let

   D(v) := ztilde(v)^T Q ztilde(v) - G_hom(v)|v|^4.

(a) D is a real-valued bidegree-(4,4) form on C^6 (each ztilde component
    is a (2,2)-form by definition; G_hom is a (2,2)-form; |v|^4 a (2,2)
    form; products land in the (4,4) space, real dim 126^2 = 15876).
(b) D is invariant under the 432-element census symmetry group H
    (mod phase; phases act trivially on (p,p)-forms).  Proven from
    generator-level DETERMINISTIC facts (s1..s3 below) + word induction.
(c) Hence the coefficient matrix C_D lies in the H-invariant subspace
    V_inv, whose real dimension d_inv is computed EXACTLY by the trace
    formula (s4).  An explicit spanning set of V_inv (H-averages of
    elementary monomial forms) evaluated at rational points gives an
    exact evaluation matrix; mod-p rank = d_inv certifies BOTH spanning
    and injectivity of evaluation on V_inv (s5).
(d) D evaluates EXACTLY to 0 at every determining point (s6) => D == 0.

Generator-level deterministic facts (for each generator T = (g, anti),
T(v) = g v or g conj(v)):
  s1  H = exact BFS closure of the generators mod phase, deduplicated by
      an EXACT phase-invariant fingerprint (A * conj(a0)); |H| = 432;
      generators exactly unitary; generators permute the 18 triple lines
      exactly (=> G_hom o T = G_hom, function-level).
  s2  d_g * ztilde(T u) = O_g ztilde(u) verified exactly at 441 rational
      points whose (2,2)-evaluation matrix has mod-p rank 441 (a
      determining set for the 441-dim space of real (2,2)-forms; each
      side of the identity is such a form componentwise)
      => ztilde o T = O_g ztilde / d_g as functions.
  s3  O_g^T Q O_g = d_g^2 Q exactly, via CRT over enough primes with an
      a-priori magnitude bound and all four embeddings F4 -> Z_p
      (sound componentwise equality certificate, fully deterministic).
Then LHS(Tv) = ztilde^T (O^T Q O) ztilde / d^2 = LHS(v) and RHS(Tv) =
RHS(v), so D o T = D for generators, hence for every word, hence for
every element of H (each H-class is reached by a word; phases trivial).

Q itself is REBUILT deterministically by the same pipeline as the
committed certificate (s0) and ALL its exact PSD/identity checks are
re-run here, so this evidence file is self-contained: PSD(Q) + (ID)
=> G_hom >= 0 on C^6 => max_{|v|=1} f <= W = (88+3*sqrt6)/100, with NO
randomized step left in the chain.

Evidence: evidence/transport-closure-exact-2026-06-12.json
"""
from __future__ import annotations

import itertools
import json
import math
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import numpy as np

import mub6_gw_exact_core as core
import mub6_gw_exact_group as G
import mub6_gw_exact_basis as B
import mub6_gw_transport as T
import mub6_gw_witness as Wit
import mub6_gw_solve as Sol
import mub6_gw_psd as P
import mub6_gw_stages_f4 as F4S
from mub6_gw_exact_basis import core_f4_table
from mub6_d6_wall_attainment_exact import Cyc, SQRT2, ICYC, build_triple
from mub6_xspace_level2_certificate import PAIRS21, IU21

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "transport-closure-exact-2026-06-12.json")
T0 = time.time()
GEN_IDX = [5, 18, 402]          # two unitaries + one antiunitary; BFS -> 432
STATE: dict = {
    "schema": "invariant_systems.mub6_transport_closure_exact.v1",
    "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "purpose": "deterministic closure of the transport step of the exact "
               "global-wall certificate: ztilde^T Q ztilde = G_hom|v|^4 "
               "on ALL of C^6, no Schwartz-Zippel residual",
    "upstream": {
        "exact_certificate": "global-wall-exact-certificate-2026-06-12.json",
        "commit": "4a0d69f (+ referee hardening in working tree)",
    },
    "stages_completed": [],
}


def save(stage: str) -> None:
    STATE["stages_completed"] = sorted(set(STATE["stages_completed"])
                                       | {stage})
    STATE["elapsed_seconds"] = round(time.time() - T0, 1)
    empty = [k for k, v in STATE.items()
             if k.startswith(("stage", "theorem"))
             and isinstance(v, (dict, list)) and not v]
    assert not empty, f"empty evidence payload at save({stage!r}): {empty}"
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(STATE, indent=2, default=str) + "\n",
                             encoding="utf-8")
    print(f"[saved evidence after {stage}; t={STATE['elapsed_seconds']}s]",
          flush=True)


# --------------------------------------------------------------------------
# Cyc / point helpers
# --------------------------------------------------------------------------
F0 = Fraction(0)
MON4 = T.MON4                                     # 126 degree-4 monomials
PAIR_IDX = {p: k for k, p in enumerate(PAIRS21)}  # (i<=j) -> 0..20
MON4_SPLIT = [(PAIR_IDX[mon[:2]], PAIR_IDX[mon[2:]]) for mon in MON4]


def cyc_vec(vfrac: np.ndarray, conj: bool = False) -> list:
    """(6,2) Fraction array -> list of 6 Cyc (optionally conjugated)."""
    out = []
    for i in range(6):
        re, im = vfrac[i, 0], (-vfrac[i, 1] if conj else vfrac[i, 1])
        out.append(Cyc.rat(re) + ICYC * Cyc.rat(im))
    return out


def apply_t(mat, anti: bool, vfrac: np.ndarray) -> list:
    """Exact T(v) = g v (unitary) or g conj(v) (anti) as 6 Cyc."""
    vc = cyc_vec(vfrac, conj=anti)
    return [sum((mat[r][c] * vc[c] for c in range(6)), Cyc())
            for r in range(6)]


def f4_times_sqrt2(t4: tuple) -> tuple:
    """sqrt2 * (a + b s2 + c s3 + d s6) = 2b + a s2 + 2d s3 + c s6."""
    a, b, c, d = t4
    return (2 * b, a, 2 * d, c)


def zt_cyc(u: list) -> list:
    """ztilde at a Cyc point u (6 Cyc): 441 F4 4-tuples of Fractions.
    Same component convention as mub6_gw_transport.ztilde_exact:
    [diag |s_p|^2 (21), sqrt2*Re(s_i conj(s_j)) (210), sqrt2*Im (210)]."""
    s = []
    for (i, j) in PAIRS21:
        t = u[i] * u[j]
        if i != j:
            t = t * SQRT2
        s.append(t)
    sc = [x.conj() for x in s]
    out = [None] * 441
    for p in range(21):
        re, im = core.cyc_to_cf4(s[p] * sc[p])
        assert all(x == 0 for x in im), "diagonal ztilde not real"
        out[p] = re
    for k, (i, j) in enumerate(zip(*IU21)):
        re, im = core.cyc_to_cf4(s[i] * sc[j])
        out[21 + k] = f4_times_sqrt2(re)
        out[231 + k] = f4_times_sqrt2(im)
    return out


def mono4_cyc(u: list) -> list:
    """All 126 PLAIN degree-4 monomials u^alpha as Cyc (no kappa weights)."""
    m2 = [u[i] * u[j] for (i, j) in PAIRS21]
    return [m2[a] * m2[b] for (a, b) in MON4_SPLIT]


def fingerprint(mat, anti: bool) -> tuple:
    """EXACT phase-invariant class fingerprint: F(A) = A * conj(a0), a0 the
    first (row-major) exactly-nonzero entry.  A = lam*B with |lam|=1  <=>
    F(A) == F(B) (and same designated position).  Returns hashable tuple."""
    a0 = None
    for i in range(6):
        for j in range(6):
            if not mat[i][j].is_zero():
                a0 = mat[i][j].conj()
                break
        if a0 is not None:
            break
    rows = tuple(tuple(tuple((mat[i][j] * a0).a) for j in range(6))
                 for i in range(6))
    return (anti, rows)


def compose(a: tuple, b: tuple) -> tuple:
    """(mat,anti) composition of transformations T_a o T_b."""
    ma, fa = a
    mb, fb = b
    mb_eff = G.cconj(mb) if fa else mb
    return (G.cmul(ma, mb_eff), fa ^ fb)


# --------------------------------------------------------------------------
# s1 — exact group closure + generator facts
# --------------------------------------------------------------------------
def stage1_group() -> dict:
    print("STAGE 1 — exact group BFS (phase-invariant fingerprints) "
          "+ generator facts", flush=True)
    import pickle
    grp = pickle.loads((G.CACHE_DIR / "exact_group.pkl").read_bytes())
    gens = []
    for idx in GEN_IDX:
        anti = idx >= 216
        m = grp["antis"][idx - 216] if anti else grp["unitaries"][idx]
        G.cyc_unitarity_check(m)                 # exact unitarity
        gens.append((m, anti))
    eye = G.cmat([[Cyc.rat(1) if i == j else Cyc() for j in range(6)]
                  for i in range(6)])
    h_list = [(eye, False)]
    seen = {fingerprint(eye, False): 0}
    frontier = [(eye, False)]
    while frontier:
        fresh = []
        for el in frontier:
            for gn in gens:
                pr = compose(el, gn)
                key = fingerprint(*pr)
                if key not in seen:
                    assert len(h_list) < 600, "BFS cap exceeded"
                    seen[key] = len(h_list)
                    h_list.append(pr)
                    fresh.append(pr)
        frontier = fresh
    n_h = len(h_list)
    print(f"  |H| = {n_h} (expect 432)", flush=True)
    assert n_h == 432, n_h

    # 18 exact triple columns; exact unit norms; generator line permutations
    cols = [c for basis in build_triple() for c in basis]
    one = Cyc.rat(1)
    for w in cols:
        nrm = sum((w[i].conj() * w[i] for i in range(6)), Cyc())
        assert nrm == one, "triple column not exactly unit"
    sigmas = []
    for (m, anti) in gens:
        sigma = []
        for j, w in enumerate(cols):
            wv = [x.conj() for x in w] if anti else list(w)
            u = [sum((m[r][c] * wv[c] for c in range(6)), Cyc())
                 for r in range(6)]
            hit = None
            for k, wk in enumerate(cols):
                ok = all((u[i] * wk[l] - u[l] * wk[i]).is_zero()
                         for i in range(6) for l in range(i + 1, 6))
                if ok:
                    assert hit is None, "two proportional targets"
                    hit = k
            assert hit is not None, f"line image not in the triple (col {j})"
            sigma.append(hit)
        assert sorted(sigma) == list(range(18)), "not a permutation"
        sigmas.append(sigma)
    STATE["stage1_group"] = {
        "generators": GEN_IDX,
        "generator_anti_flags": [i >= 216 for i in GEN_IDX],
        "h_size": n_h,
        "dedup": "exact phase-invariant fingerprint A*conj(a0) "
                 "(A=lam*B,|lam|=1 <=> equal fingerprints) — no floats",
        "generator_exact_unitarity": True,
        "triple_columns_exact_unit_norm": 18,
        "generator_line_permutations": sigmas,
        "consequence": "G_hom o T = G_hom for every T in H "
                       "(line permutation + exact unitarity, function-level)",
    }
    save("stage1")
    return {"h_list": h_list, "gens": gens, "grp": grp}


# --------------------------------------------------------------------------
# s2 — ztilde transport: d * ztilde(T u) = O ztilde(u) as FUNCTIONS
# --------------------------------------------------------------------------
def rational_points(n: int, seed: int, lo: int = -3, hi: int = 3) -> list:
    """n deterministic rational points (6,2) with small integer entries."""
    rng = np.random.default_rng(seed)
    pts = []
    while len(pts) < n:
        m = rng.integers(lo, hi + 1, size=(6, 2))
        if not m.any():
            continue
        v = np.empty((6, 2), dtype=object)
        for i in range(6):
            v[i, 0], v[i, 1] = Fraction(int(m[i, 0])), Fraction(int(m[i, 1]))
        pts.append(v)
    return pts


def ztilde_int_matrix(pts: list) -> np.ndarray:
    """(441, n_pts, 4) int64: exact ztilde at integer points (F4 integers)."""
    out = np.zeros((441, len(pts), 4), dtype=np.int64)
    for t, v in enumerate(pts):
        z = T.ztilde_exact(v)                      # (441,4) object Fractions
        for b in range(441):
            for c in range(4):
                x = Fraction(z[b, c])
                assert x.denominator == 1, "non-integer ztilde at int point"
                out[b, t, c] = int(x)
    core.guard(out)
    return out


def modp_rank(mat_int: np.ndarray, p: int) -> int:
    """Rank of an int64 matrix mod p (certifies a LOWER bound over Q)."""
    a = mat_int % p
    n_r, n_c = a.shape
    rank = 0
    for c in range(n_c):
        piv = np.flatnonzero(a[rank:, c])
        if len(piv) == 0:
            continue
        r = rank + int(piv[0])
        if r != rank:
            a[[rank, r]] = a[[r, rank]]
        inv = pow(int(a[rank, c]), p - 2, p)
        a[rank] = a[rank] * inv % p
        nz = np.flatnonzero(a[rank + 1:, c])
        for rr in nz:
            i = rank + 1 + int(rr)
            a[i] = (a[i] - int(a[i, c]) * a[rank]) % p
        rank += 1
        if rank == n_r:
            break
    return rank


def f4_embed_modp(arr4: np.ndarray, p: int, signs=(1, 1)) -> np.ndarray:
    """int64/object F4 component array (...,4) -> Z_p scalars via the
    embedding s2 -> signs[0]*r2, s3 -> signs[1]*r3 (s6 consistent)."""
    r2, r3 = core.sqrt_mod(2, p), core.sqrt_mod(3, p)
    b1, b2 = signs[0] * r2 % p, signs[1] * r3 % p
    b3 = b1 * b2 % p
    if arr4.dtype == object:
        a = core.obj_mod(arr4.reshape(-1, 4), p).reshape(arr4.shape)
    else:
        a = arr4 % p
    return (a[..., 0] + b1 * a[..., 1] + b2 * a[..., 2]
            + b3 * a[..., 3]) % p


def stage2_ztilde_transport(g1: dict) -> dict:
    print("STAGE 2 — deterministic ztilde transport for the generators",
          flush=True)
    pts = rational_points(441, 20260612 + 22)
    z_int = ztilde_int_matrix(pts)                 # (441, 441, 4)
    p = core.gen_primes(1)[0]
    zp = f4_embed_modp(z_int, p)
    rk = modp_rank(zp.copy(), p)
    print(f"  (2,2) determining set: rank mod {p} = {rk}/441", flush=True)
    assert rk == 441, "points not determining for (2,2)-forms; reseed"
    per_gen = []
    for gi, (m, anti) in zip(GEN_IDX, g1["gens"]):
        onum, oden = G.load_o(gi)
        bound = 24 * 441 * int(np.abs(onum).max()) * int(np.abs(z_int).max())
        assert bound < core.INT64_GUARD, "stage2 matmul overflow risk"
        w = G.f4_matmul(onum.astype(np.int64), z_int)      # O @ Z, exact
        core.guard(w)
        t0 = time.time()
        n_ok = 0
        for t, v in enumerate(pts):
            u = apply_t(m, anti, v)
            ztv = zt_cyc(u)                        # 441 F4 Fraction 4-tuples
            for b in range(441):
                for c in range(4):
                    assert oden * ztv[b][c] == int(w[b, t, c]), (
                        "ztilde transport mismatch", gi, t, b, c)
            n_ok += 1
        per_gen.append({"generator": gi, "anti": anti, "o_den": oden,
                        "points_verified": n_ok,
                        "seconds": round(time.time() - t0, 1)})
        print(f"  gen {gi}: d*ztilde(Tu) == O ztilde(u) at {n_ok}/441 pts "
              f"({per_gen[-1]['seconds']}s)", flush=True)
    STATE["stage2_ztilde_transport"] = {
        "n_points": 441, "rank_modp": rk, "prime": p,
        "argument": "each component of d*ztilde(Tu) - O ztilde(u) is a real "
                    "(2,2)-form (dim 441); the evaluation matrix of the "
                    "elementary-form basis equals [ztilde(u_t)] up to fixed "
                    "positive per-row scalars, and has full mod-p rank 441 "
                    "=> evaluation is injective => the identity holds as "
                    "FUNCTIONS on C^6",
        "per_generator": per_gen,
    }
    save("stage2")
    return {"pts22": pts}


# --------------------------------------------------------------------------
# s4 — dim of the invariant (4,4)-form subspace, exact trace formula
# --------------------------------------------------------------------------
def chi_sym4(m) -> Cyc:
    """tr Sym^4(m) = h4(eigenvalues) via Newton's identity on power sums
    p_k = tr(m^k):  k*h_k = sum_{i=1..k} h_{k-i} p_i.  Exact in Q(zeta24)."""
    mk = m
    ps = []
    for _ in range(4):
        ps.append(sum((mk[i][i] for i in range(6)), Cyc()))
        mk = G.cmul(mk, m)
    h = [Cyc.rat(1)]
    for k in range(1, 5):
        acc = Cyc()
        for i in range(1, k + 1):
            acc = acc + h[k - i] * ps[i - 1]
        h.append(Cyc.rat(Fraction(1, k)) * acc)
    return h[4]


def _chi_sym4_selftest() -> None:
    """Exact unit test: diagonal integer matrix; tr Sym^4 enumerated."""
    lam = [1, 2, 3, -1, 2, 5]
    m = G.cmat([[Cyc.rat(lam[i]) if i == j else Cyc() for j in range(6)]
                for i in range(6)])
    want = sum(lam[a] * lam[b] * lam[c] * lam[d] for (a, b, c, d) in MON4)
    got = chi_sym4(m)
    assert got == Cyc.rat(want), "chi_sym4 self-test failed"


def stage4_dim_inv(g1: dict) -> dict:
    print("STAGE 4 — exact dim of the H-invariant (4,4)-form space",
          flush=True)
    _chi_sym4_selftest()
    total = Cyc()
    n_anti = 0
    for (m, anti) in g1["h_list"]:
        if not anti:
            chi = chi_sym4(m)
            total = total + chi * chi.conj()        # |chi|^2
        else:
            n_anti += 1
            gg = G.cmul(G.cconj(m), m)              # conj(g) @ g
            chi = chi_sym4(gg)
            total = total + Cyc.rat(Fraction(1, 2)) * (chi + chi.conj())
    assert all(x == 0 for x in total.a[1:]), "trace sum not rational"
    val = total.a[0] / len(g1["h_list"])
    assert val.denominator == 1 and val > 0, ("dim not a positive integer",
                                              val)
    d_inv = int(val)
    print(f"  d_inv = {d_inv} (unitary {len(g1['h_list']) - n_anti}, "
          f"anti {n_anti})", flush=True)
    STATE["stage4_dim_inv"] = {
        "d_inv": d_inv, "n_unitary": len(g1["h_list"]) - n_anti,
        "n_anti": n_anti,
        "formula": "dim_R Fix = (1/|H|)[ sum_unitary |tr Sym4(g)|^2 + "
                   "sum_anti Re tr Sym4(conj(g) g) ]  (real trace of the "
                   "induced action on Hermitian 126x126 coefficient "
                   "matrices; phases act trivially)",
        "chi_sym4": "h4 via Newton power sums, exact Q(zeta24); exact "
                    "diagonal-matrix self-test at run start",
    }
    save("stage4")
    return {"d_inv": d_inv}


# --------------------------------------------------------------------------
# s5 — exact determining set for V_inv via H-averaged elementary forms
# --------------------------------------------------------------------------
def averaged_eval_matrix(h_list: list, pts: list, pairs: list) -> list:
    """E_cyc[i][s] = sum_{T in H} m4_r(Tu_s) * conj(m4_c(Tu_s)) for the
    seed pairs (r, c); Re/Im rows are extracted by the caller."""
    k, n = len(pairs), len(pts)
    acc = [[Cyc() for _ in range(n)] for _ in range(k)]
    t0 = time.time()
    for s, v in enumerate(pts):
        for (m, anti) in h_list:
            u = apply_t(m, anti, v)
            m4 = mono4_cyc(u)
            conj_cache: dict = {}
            for i, (r, c) in enumerate(pairs):
                cc = conj_cache.get(c)
                if cc is None:
                    cc = m4[c].conj()
                    conj_cache[c] = cc
                acc[i][s] = acc[i][s] + m4[r] * cc
        if s % 8 == 0:
            print(f"  averaging point {s}/{n} t={time.time()-t0:.0f}s",
                  flush=True)
    return acc


def float_seed_selection(h_list: list, pts: list, d_inv: int,
                         n_rows_target: int) -> tuple:
    """CONSTRUCTION-LEVEL float pre-screen (soundness never relies on it):
    averaged moment tensor M[s,r,c] = sum_T m4_r(Tu_s) conj(m4_c(Tu_s)) in
    float; greedy-select Re/Im rows that span the invariant space at these
    points.  Most elementary pairs project to ~0 (diagonal-phase
    cancellation) — this picks the surviving ones."""
    hf = [(np.array([[complex(m[i][j]) for j in range(6)]
                     for i in range(6)]), anti) for (m, anti) in h_list]
    ptsf = np.array([[complex(Fraction(v[i, 0]), 0)
                      + 1j * complex(Fraction(v[i, 1]), 0)
                      for i in range(6)] for v in pts])
    a_idx = np.array(MON4)                          # (126, 4)
    mt = np.zeros((len(pts), 126, 126), dtype=complex)
    for (mf, anti) in hf:
        u = (np.conj(ptsf) if anti else ptsf) @ mf.T
        m4 = (u[:, a_idx[:, 0]] * u[:, a_idx[:, 1]]
              * u[:, a_idx[:, 2]] * u[:, a_idx[:, 3]])
        mt += m4[:, :, None] * np.conj(m4)[:, None, :]
    rows, tags = [], []
    for r in range(126):
        for c in range(r, 126):
            col = mt[:, r, c]
            rows.append(col.real)
            tags.append((r, c, "re"))
            if r != c:
                rows.append(col.imag)
                tags.append((r, c, "im"))
    rows = np.array(rows)                           # (15876, n_pts)
    scale = float(np.abs(rows).max())
    fl_rank = Sol.float_rank_of(rows / scale)
    print(f"  float moment rank at these points: {fl_rank} "
          f"(expect {d_inv})", flush=True)
    sel, basis = [], np.zeros((0, rows.shape[1]))
    res = rows / scale
    for _ in range(n_rows_target):
        nn = np.linalg.norm(res, axis=1)
        j = int(np.argmax(nn))
        if nn[j] < 1e-9:
            break
        v = res[j] / nn[j]
        sel.append(j)
        basis = np.vstack([basis, v])
        res = res - np.outer(res @ v, v)
        if len(sel) >= d_inv:                       # rank reached; pad a bit
            if len(sel) >= min(n_rows_target, d_inv + 14):
                break
    return [tags[j] for j in sel], fl_rank


def stage5_determining_set(g1: dict, d_inv: int) -> dict:
    print("STAGE 5 — exact determining set for V_inv + mod-p rank",
          flush=True)
    n_pts = d_inv + 26
    pts = rational_points(n_pts, 20260612 + 55)
    sel_tags, fl_rank = float_seed_selection(g1["h_list"], pts, d_inv,
                                             d_inv + 14)
    assert fl_rank == d_inv, ("float moment rank != d_inv at these points; "
                              "add points", fl_rank, d_inv)
    pairs = sorted({(r, c) for (r, c, _) in sel_tags})
    kinds = {(r, c): {k for (rr, cc, k) in sel_tags if (rr, cc) == (r, c)}
             for (r, c) in pairs}
    print(f"  selected {len(sel_tags)} rows over {len(pairs)} pairs",
          flush=True)
    acc = averaged_eval_matrix(g1["h_list"], pts, pairs)
    rows = []
    row_tags = []
    for i, (r, c) in enumerate(pairs):
        re_row, im_row = [], []
        for s in range(n_pts):
            re4, im4 = core.cyc_to_cf4(acc[i][s])
            re_row.append(re4)
            im_row.append(im4)
        if "re" in kinds[(r, c)]:
            rows.append(re_row)
            row_tags.append((r, c, "re"))
        if r != c and "im" in kinds[(r, c)]:
            rows.append(im_row)
            row_tags.append((r, c, "im"))
    # per-row denominator clear -> object ints; mod-p rank (any prime
    # reaching d_inv certifies, since rank_p <= rank_Q always)
    rows_int = []
    for row in rows:
        den = 1
        for t4 in row:
            d = core.frac_lcm(t4)
            den = den * d // math.gcd(den, d)
        rows_int.append([tuple(int(x * den) for x in t4) for t4 in row])
    rk, p_used = 0, None
    for p in core.gen_primes(3):
        r2, r3 = core.sqrt_mod(2, p), core.sqrt_mod(3, p)
        bas = (1, r2, r3, r2 * r3 % p)
        e_mod = np.zeros((len(rows_int), n_pts), dtype=np.int64)
        for ri, row in enumerate(rows_int):
            for s, t4 in enumerate(row):
                e_mod[ri, s] = sum((t4[c] % p) * bas[c] for c in range(4)) % p
        rk, p_used = modp_rank(e_mod, p), p
        print(f"  E: {len(rows_int)} averaged forms x {n_pts} points, "
              f"rank mod {p} = {rk} (need {d_inv})", flush=True)
        if rk == d_inv:
            break
    p = p_used
    assert rk == d_inv, ("determining-set rank != d_inv "
                         "(extend seeds/points and rerun)", rk, d_inv)
    STATE["stage5_determining_set"] = {
        "n_seed_pairs": len(pairs), "n_rows": len(rows), "n_points": n_pts,
        "rank_modp": rk, "prime": p, "d_inv": d_inv,
        "certifies": "rank_p(E) = d_inv => the H-averaged forms SPAN V_inv "
                     "and evaluation at these points is INJECTIVE on V_inv "
                     "(rank_Q >= rank_p; rank_Q <= dim eval(V_inv) <= d_inv)",
        "seed_selection": "float moment-tensor pre-screen (construction-"
                          "level only; soundness carried by the exact "
                          "mod-p rank above); points rng 20260612+55",
    }
    save("stage5")
    return {"pts44": pts}


# --------------------------------------------------------------------------
# s0 — deterministic rebuild of Q (mirror of the committed v2 pipeline,
#      NO writes to the committed evidence) + ALL exact final checks re-run
# --------------------------------------------------------------------------
def stage0_rebuild_q() -> dict:
    print("STAGE 0 — rebuild Q via the committed pipeline + exact re-checks",
          flush=True)
    basis = B.build_basis(330)
    ct = T.CLTransport()
    id_rows = Sol.identity_rows_int(basis["num"], ct)
    id_scale = basis["den"] * 4 * ct.p4den ** 2
    cr = T.build_c_r()
    zs = Wit.build_zstar()
    pin_rows = Sol.pinning_rows_int(basis["num"], zs["num"])
    pin_scale = basis["den"] * zs["den"]
    vv = F4S.value_float_views(id_rows, id_scale, pin_rows, pin_scale, cr)
    cmat = np.hstack([vv["id_val"], vv["pin_val"]])
    b_vec = np.concatenate([vv["cr_val"], np.zeros(441)])
    u, s, vt = np.linalg.svd(cmat, full_matrices=False)
    r = int(np.sum(s > s[0] * 1e-10))
    y0 = u[:, :r] @ ((vt[:r] @ b_vec) / s[:r])
    null_y = u[:, r:]
    e_float = B.basis_float_view(basis["num"], basis["den"])
    q_p = (y0 @ e_float).reshape(441, 441)
    b_raw = null_y.T @ e_float
    _, sb, vtb = np.linalg.svd(b_raw, full_matrices=False)
    b_stack = vtb[:int(np.sum(sb > sb[0] * 1e-9))]
    u_k, k_dim = Sol.kernel_float_basis()
    assert k_dim == 71, k_dim
    probe = None
    for eps in (3e-3, 1e-3, 3e-4):
        rr = Sol.interior_ap(q_p, b_stack, u_k, eps)
        print(f"  AP eps={eps:g}: gap {rr['gap']:.2e}, min nonkernel "
              f"{rr['min_nonkernel_eig']:.4e}, kernel {rr['n_kernel']}",
              flush=True)
        if (rr["gap"] < 5e-12 and rr["n_kernel"] == 71
                and rr["min_nonkernel_eig"] > 0.9 * eps):
            probe = rr
            break
    assert probe is not None, "no interior point"
    target = probe["t"] @ b_stack
    coef, *_ = np.linalg.lstsq(b_raw.T, target, rcond=None)
    y_float = y0 + null_y @ coef
    q_ap = q_p + target.reshape(441, 441)
    sel_id = Sol.greedy_row_select(vv["id_val"],
                                   Sol.float_rank_of(vv["id_val"]) + 6)
    sel_pin = Sol.greedy_row_select(vv["pin_val"],
                                    Sol.float_rank_of(vv["pin_val"]) + 6)
    sysm = F4S.assemble_f4_system(id_rows, id_scale, cr, pin_rows,
                                  sel_id, sel_pin, 330)
    print(f"  F4 system {sysm.shape[0]} x 330; Bareiss ...", flush=True)
    rr2 = Sol.f4_rref(sysm)
    assert rr2["consistent"], "exact F4 system inconsistent"
    best = None
    for denom_pow in (12, 15):
        y_exact = F4S.exactify_y(rr2, 330, y_float, denom_pow)
        dev = float(np.linalg.norm(
            (F4S.y_float_values(y_exact) @ e_float).reshape(441, 441)
            - q_ap))
        best = {"y_exact": y_exact, "dev": dev, "denom_pow": denom_pow}
        if dev < 0.05 * probe["min_nonkernel_eig"]:
            break
    assert best["dev"] < 0.2 * probe["min_nonkernel_eig"], best["dev"]
    y_num, d_y = F4S.y_to_int_comps(best["y_exact"])
    qc = F4S.f4_y_combo(y_num, [basis["num"][:, :, :, c] for c in range(4)])
    q_num = np.stack(qc, axis=-1)
    assert np.array_equal(q_num, np.swapaxes(q_num, 0, 1)), "Q not symmetric"
    d_q = d_y * basis["den"]
    rep: dict = {"den_y_digits": len(str(d_y)),
                 "committed_den_y_digits_expected": 2090,
                 "exactify_denominator": f"10^{best['denom_pow']}",
                 "Q_dev_from_interior_fro": best["dev"]}
    # exact re-checks (identical in content to the committed stage 7 v2)
    id4 = id_rows.reshape(330, 31752, 4)
    acc_cl = np.stack(F4S.f4_y_combo(y_num, [id4[:, :, c] for c in range(4)]),
                      axis=-1)
    rep["identity_exact"] = bool(np.array_equal(
        acc_cl * int(cr["den"]),
        cr["num"].reshape(31752, 4) * (d_y * id_scale)))
    table8 = {}
    for k in range(4):
        for c8 in range(8):
            half, c4 = (c8 // 4) * 4, c8 % 4
            table8[(k, c8)] = [(half + d, w) for d, w in core_f4_table(k, c4)]
    pin8 = pin_rows.reshape(330, 441, 8)
    accp = F4S.f4_y_combo(y_num, [pin8[:, :, c] for c in range(8)],
                          out_comps=8, table=table8)
    rep["Q_zstar_zero_exact"] = bool(not any(a.any() for a in accp))
    kc = P.kernel_columns_exact(zs["num"], zs["den"])
    rep["Q_kernel71_zero_exact"] = bool(
        not P.f4_obj_matvec_e8(q_num, kc["int"]).any())
    vals, vecs = np.linalg.eigh(q_ap)
    wk = np.linalg.norm(u_k.T @ vecs, axis=0) ** 2
    w_cols = vecs[:, wk <= 0.5]
    assert w_cols.shape[1] == 370, w_cols.shape
    w_int = np.round(w_cols * 10 ** 10).astype(np.int64)
    gersh = P.gershgorin_certify(P.s_matrix_exact(q_num, w_int))
    rep["gershgorin"] = gersh
    det_ok = False
    for p in core.gen_primes(3):
        bas8 = core.f4_basis_mod(p, 8)
        kcols = np.zeros((441, 71), dtype=np.int64)
        for i in range(71):
            den_inv = pow(int(kc["dens"][i]) % p, p - 2, p)
            kcols[:, i] = (kc["int"][:, i, :] % p) @ bas8 % p * den_inv % p
        if P.det_nonzero_mod_p(np.hstack([w_int % p, kcols]), p):
            det_ok, rep["det_prime"] = True, p
            break
    rep["wk_invertible"] = det_ok
    import hashlib
    rep["y_num_sha256"] = hashlib.sha256(
        repr([[int(x) for x in row] for row in y_num]).encode()).hexdigest()
    psd_ok = (rep["Q_zstar_zero_exact"] and rep["Q_kernel71_zero_exact"]
              and gersh["rows_certified"] == 370 and det_ok)
    rep["psd_certified"] = bool(psd_ok)
    print(f"  identity {rep['identity_exact']}, PSD {psd_ok}, "
          f"d_y digits {rep['den_y_digits']}", flush=True)
    assert rep["identity_exact"] and psd_ok
    STATE["stage0_rebuild"] = rep
    save("stage0")
    return {"q_num": q_num, "d_q": d_q}


# --------------------------------------------------------------------------
# s3 — exact Q-invariance for the generators: O^T Q O = d^2 Q via CRT
# --------------------------------------------------------------------------
def stage3_q_invariance(fin0: dict) -> None:
    print("STAGE 3 — exact Q invariance under the generators (CRT)",
          flush=True)
    q_num = fin0["q_num"]
    max_q = int(np.abs(q_num).max())
    o_data = [(gi, *G.load_o(gi)) for gi in GEN_IDX]
    max_d = max(od for (_, _, od) in o_data)
    max_o = max(int(np.abs(on).max()) for (_, on, _) in o_data)
    bound = 2 * ((24 * 441 * max_o) ** 2 * max_q + max_d * max_d * max_q) + 1
    primes = []
    prod = 1
    n = (1 << 26) - ((1 << 26) % 120) - 1
    while prod <= bound:
        if core._is_prime(n):
            primes.append(n)
            prod *= n
        n -= 120
        assert n > 3
    print(f"  bound has {len(str(bound))} digits -> {len(primes)} primes",
          flush=True)
    t0 = time.time()
    per_gen = {gi: 0 for gi in GEN_IDX}
    q_flat = q_num.reshape(-1, 4)
    for pi, p in enumerate(primes):
        qmod = core.obj_mod(q_flat, p).reshape(441, 441, 4)
        r2, r3 = core.sqrt_mod(2, p), core.sqrt_mod(3, p)
        for s2 in (r2, p - r2):
            for s3 in (r3, p - r3):
                s6 = s2 * s3 % p
                qp = (qmod[..., 0] + s2 * qmod[..., 1] + s3 * qmod[..., 2]
                      + s6 * qmod[..., 3]) % p
                for (gi, onum, oden) in o_data:
                    op = (onum[..., 0] + s2 * onum[..., 1]
                          + s3 * onum[..., 2] + s6 * onum[..., 3]) % p
                    lhs = op.T @ ((qp @ op) % p) % p
                    rhs = (oden * oden % p) * qp % p
                    assert np.array_equal(lhs, rhs), (
                        "Q invariance failed", gi, p, s2, s3)
                    per_gen[gi] += 1
        if pi % 24 == 0:
            print(f"  prime {pi}/{len(primes)} t={time.time()-t0:.0f}s",
                  flush=True)
    STATE["stage3_q_invariance"] = {
        "bound_digits": len(str(bound)), "n_primes": len(primes),
        "prime_range": [primes[-1], primes[0]],
        "embeddings_per_prime": 4,
        "checks_passed_per_generator": per_gen,
        "soundness": "all four embeddings F4->Z_p kill every component of "
                     "O^T Q O - d^2 Q mod p (4x4 embedding matrix invertible "
                     "mod p); product of primes > 2*bound => exact equality "
                     "of the integer F4 components",
        "seconds": round(time.time() - t0, 1),
    }
    save("stage3")


# --------------------------------------------------------------------------
# s6 — exact D(v) = 0 at every determining point
# --------------------------------------------------------------------------
def stage6_d_zero(fin0: dict, pts44: list) -> dict:
    print("STAGE 6 — exact D(v_s) = 0 at the determining points", flush=True)
    from mub6_global_wall_exact_certificate import f4_obj_quadform
    q_num, d_q = fin0["q_num"], fin0["d_q"]
    cols = T.triple_cols_cf4()
    t0 = time.time()
    n_zero = 0
    for s, v in enumerate(pts44):
        nrm2 = sum(v[i, 0] * v[i, 0] + v[i, 1] * v[i, 1] for i in range(6))
        gh = T.g_hom_exact(v, cols)
        target = [Fraction(x) * nrm2 * nrm2 for x in gh]
        z = T.ztilde_exact(v)
        z_int, z_d = core.fraction_array_to_int(
            [Fraction(x) for x in z.reshape(-1)], (441, 4))
        val = f4_obj_quadform(q_num, z_int)
        den_full = z_d * z_d * d_q
        ok = all(Fraction(int(val[c]), den_full) == target[c]
                 for c in range(4))
        assert ok, f"D nonzero at determining point {s}"
        n_zero += 1
        if s % 16 == 0:
            print(f"  D point {s}/{len(pts44)} t={time.time()-t0:.0f}s",
                  flush=True)
    STATE["stage6_d_zero"] = {
        "n_points": len(pts44), "all_exactly_zero": n_zero == len(pts44),
        "evaluator": "exact f4_obj_quadform(Q, ztilde) vs exact "
                     "g_hom_exact * |v|^4 (the certificate's trusted base)",
        "seconds": round(time.time() - t0, 1),
    }
    save("stage6")
    return {"n_zero": n_zero}


def main() -> int:
    try:
        g1 = stage1_group()
        stage2_ztilde_transport(g1)
        d4 = stage4_dim_inv(g1)
        s5 = stage5_determining_set(g1, d4["d_inv"])
        fin0 = stage0_rebuild_q()
        stage3_q_invariance(fin0)
        s6 = stage6_d_zero(fin0, s5["pts44"])
        closed = (s6["n_zero"] == len(s5["pts44"]))
        STATE["theorem"] = {
            "transport_closed_deterministically": bool(closed),
            "identity": "ztilde(v)^T Q ztilde(v) = G_hom(v)|v|^4 for ALL "
                        "v in C^6 — DETERMINISTIC (no Schwartz-Zippel "
                        "residual): D is a real (4,4)-form, H-invariant by "
                        "the generator certificates (stages 1-3) and word "
                        "induction, so C_D lies in V_inv (dim = stage 4); "
                        "evaluation at the stage-5 points is injective on "
                        "V_inv and D vanishes exactly there (stage 6)",
            "conclusion": "with the exact PSD of Q (re-verified, stage 0): "
                          "G_hom(v) >= 0 for all v, hence "
                          "max_{|v|=1} f(v) <= W = (88+3*sqrt(6))/100 "
                          "for the canonical d=6 triple — asterisk-free",
            "remaining_non_claims": [
                "attainment max f = W is the separate committed theorem "
                "(mub6_d6_wall_attainment_exact)",
                "classical math facts used without machine proof: monomial "
                "linear independence, Newton/h4 identity (exact self-test "
                "included), finite-group quotient/Reynolds algebra",
            ],
        }
        save("summary")
        print("\nTRANSPORT CLOSED:" if closed else "\nNOT CLOSED:",
              STATE["theorem"]["conclusion"], flush=True)
        return 0
    except Exception as exc:
        import traceback
        STATE["failure"] = {"error": repr(exc),
                            "traceback": traceback.format_exc()}
        save("FAILED")
        raise


if __name__ == "__main__":
    raise SystemExit(main())
