#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Closed-form hunt for the d=12 and d=24 walls (both k=4) — one pipeline.

The two remaining measured walls of the projector-polytope game get the
60-digit Newton + PSLQ ladder that cracked d=6 (W₆ = (88+3√6)/100) and
was ported to d=10 (mub6_d10_wall_closed_form_hunt — a clean miss):

  ROOM d=12 k=4 — CHAINS[12]: the ALIGNED GF(4)×3 product
      chain_i = (GF(4) Pauli-class basis i) ⊗ (qutrit basis i), i = 0..3,
      where GF(4) class 3 = ("XY","YZ") is ENTANGLED on the 2-qubit side.
      Sampled wall ≈ 0.977724 (wall study).
  ROOM d=24 k=4 — the aligned 3×8 product of mub6_d24_aligned_product_room:
      chain_i = (qutrit basis i) ⊗ (GF(8) symplectic-spread basis i).
      Sampled wall ≈ 0.989346276 (polished, that module).

Pipeline per room (the d=10 lesson plan, hardened):

  1. float64 — frozen-seed fixed-point ascent restarts, then LONG re-ascents
     + float64 stationarity Newton polish of representatives down the value
     histogram.  The known soft-mode/crawl lesson: short ascents smear BELOW
     the true wall and fake plateaus; polish hard before trusting digits.
  2. mpmath dps=60 — the bases REBUILT at 60 digits.  The numeric eigh
     factories of the float64 chains cannot be cast up, so the Galois bases
     are reconstructed EXACTLY from their commuting Pauli classes: the joint
     eigenprojector of class generators g₁..g_n (gᵢ² = ±I, pairwise
     commuting — asserted via the symplectic form) is
         P(λ) = Π_i (I + λ̄ᵢ gᵢ)/2,   λᵢ ∈ {±1} or {±i} as gᵢ² = ±I,
     rank 1 for each of the 2ⁿ character combos; the eigenvector is P's
     largest column.  Pauli entries are exact mp integers/±i, the qutrit
     quadratic-phase bases are exact mp.expjpi — so the only error is the
     60-digit arithmetic itself.  THREE gates before use: orthonormality
     < 1e-54, pairwise mutual unbiasedness < 1e-54, and a float64 ray-set
     match against the production CHAINS (every float64 column must overlap
     some mp column with |⟨·,·⟩|² > 1 − 1e-9 — same constellation, not just
     some MUB set).  Then Lemma-1 feasibility and Newton on the stationarity
     system A_v v = μ v in 2d real coordinates (+ unit norm + phase gauge),
     central FD Jacobian (eps 1e-20), normal equations, residual < 1e-52.
     d=24 is 48 real variables — Newton is still fine; the budget lives in
     the float64 restarts, not here.
  3. PSLQ (mp.dps=60) on W, 1−W, μ = Σ t_j p_j = (1−1/d)(1−W), the Schmidt
     eigenvalues across the natural bipartition ((4,3) for d=12, (3,8) for
     d=24), and every distinct overlap-profile value, against: linear bases
     [x,1,√2,√3,√6], [x,1,√2,√3,√5,√6,√10], the √(d−1)-flavored [x,1,√11]
     (d=12) / [x,1,√23] (d=24), [x,1,√2], [x,1,√3], [x,1,√6]; minimal
     polynomials of degree ≤ 4; 6-term quadratics over Q(√6).  Plus EXACT
     equality tests against simple rationals (PSLQ [x,1], maxcoeff 1e8) and
     named (d−a)/(d−1)-adjacent guesses.
  4. CROSS-ROOM probe: both rooms are k = 4 = a+1 aligned products with the
     complete qutrit chain on one side (a = 3).  The wall-study samples hint
     defect·(d−1) ≈ 0.2450 for BOTH; the 60-digit values settle whether
     c₁₂ = 11·(1−W₁₂) and c₂₄ = 23·(1−W₂₄) agree, plus a PSLQ for a rational
     ratio between the defects.

Every PSLQ return is validated by plugging back at 60 digits (residual
< 1e-38, coefficients within cap, x-coefficients not all zero) with a
significance estimate.  closed_form_found is recorded per room, honestly,
either way.  Profile/democracy structure is reported even on a PSLQ miss —
structure findings matter independently.

Evidence JSON; frozen seeds; sampled values remain lower bounds on the true
maxima; PSLQ fits — if any — are high-precision numerics, not algebraic
proofs (the certificate lanes own those).
"""
from __future__ import annotations

import itertools
import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import (
    CHAINS, _gf8_chain, _odd_prime_chain, verify_chain,
)
from mub6_projector_polytope_wall_study import Room
from mub6_symmetry_orbit_study import newton_polish

try:
    from mpmath import mp, pslq
    HAVE_MPMATH = True
except ImportError:  # pragma: no cover — run under the nix sympy shell
    HAVE_MPMATH = False

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "d12-d24-closed-form-hunt-2026-06-12.json")

RNG = np.random.default_rng(12240612)  # frozen seed — replayable

DPS = 60
FD_EPS_EXP = -20          # central finite-difference step 1e-20
NEWTON_TARGET_EXP = -52   # stationarity residual target
PSLQ_TOL_EXP = -44        # PSLQ tolerance
HIT_RESID_EXP = -38       # plug-back validation threshold
RATIONAL_EQ_EXP = -50     # exact-equality threshold for rational guesses

PRIOR = {
    "d12_wall_study_sampled_max": 0.977724,
    "d24_aligned_room_polished_max": 0.989346276,
    "note": ("ascent samples smeared below the true stationary values by "
             "soft Hessian modes; this module's 60-digit Newton values "
             "supersede them as the sampled walls"),
}


# ---------------------------------------------------------------------------
# mp Pauli machinery: exact joint eigenbases of commuting Pauli classes
# ---------------------------------------------------------------------------

def _mp_kron(a: list[list], b: list[list]) -> list[list]:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    return [[a[i // rb][j // cb] * b[i % rb][j % cb]
             for j in range(ca * cb)] for i in range(ra * rb)]


def _mp_pauli1(name: str) -> list[list]:
    one, zero = mp.mpf(1), mp.mpf(0)
    i1 = mp.mpc(0, 1)
    return {"I": [[one, zero], [zero, one]],
            "X": [[zero, one], [one, zero]],
            "Y": [[zero, -i1], [i1, zero]],
            "Z": [[one, zero], [zero, -one]]}[name]


def _mp_matmul(a: list[list], b: list[list]) -> list[list]:
    n, m, p = len(a), len(b), len(b[0])
    return [[sum((a[i][k] * b[k][j] for k in range(m)), mp.mpc(0))
             for j in range(p)] for i in range(n)]


def _mp_pauli_string(s: str) -> list[list]:
    out = [[mp.mpf(1)]]
    for ch in s:
        out = _mp_kron(out, _mp_pauli1(ch))
    return out


def _mp_xz_qubit(xb: int, zb: int) -> list[list]:
    f = _mp_pauli1("I")
    if xb:
        f = _mp_matmul(f, _mp_pauli1("X"))
    if zb:
        f = _mp_matmul(f, _mp_pauli1("Z"))
    return f


def _mp_pauli_xz(xbits: tuple, zbits: tuple) -> list[list]:
    out = [[mp.mpf(1)]]
    for xb, zb in zip(xbits, zbits):
        out = _mp_kron(out, _mp_xz_qubit(xb, zb))
    return out


def joint_eigenbasis_mp(gens: list[tuple[list[list], int]],
                        dim: int) -> list[list]:
    """Columns (list of dim-vectors) of the joint eigenbasis of commuting
    Pauli generators; gens = [(matrix, eps)] with g² = eps·I, eps ∈ {±1}.
    For each of the 2ⁿ character combos the projector Π(I + λ̄g)/2 is rank 1;
    its largest column is the eigenvector."""
    n = len(gens)
    cols = []
    for signs in itertools.product((1, -1), repeat=n):
        proj = [[mp.mpc(1 if i == j else 0) for j in range(dim)]
                for i in range(dim)]
        for (g, eps), s in zip(gens, signs):
            lam = mp.mpc(s) if eps == 1 else mp.mpc(0, s)
            lam_bar = lam.conjugate()
            half = mp.mpf(1) / 2
            factor = [[(mp.mpc(1 if i == j else 0) + lam_bar * g[i][j]) * half
                       for j in range(dim)] for i in range(dim)]
            proj = _mp_matmul(proj, factor)
        # rank-1: the largest column of P is the eigenvector
        norms = [sum((abs(proj[i][j]) ** 2 for i in range(dim)), mp.mpf(0))
                 for j in range(dim)]
        jbest = max(range(dim), key=lambda j: norms[j])
        assert norms[jbest] > mp.mpf(10) ** -20, "joint eigenprojector vanished"
        nrm = mp.sqrt(norms[jbest])
        cols.append([proj[i][jbest] / nrm for i in range(dim)])
    assert len(cols) == dim
    return cols


# ---------------------------------------------------------------------------
# GF(8) bookkeeping (same algorithm as the float64 factory — same self-dual
# basis, hence the same Pauli classes and the same ray sets)
# ---------------------------------------------------------------------------

def _gf8_mul(x: int, y: int) -> int:
    r = 0
    for bit in range(3):
        if (y >> bit) & 1:
            r ^= x << bit
    for deg in (5, 4, 3):
        if (r >> deg) & 1:
            r ^= 0b1011 << (deg - 3)          # t³ = t + 1
    return r & 7


def _gf8_trace(x: int) -> int:
    x2 = _gf8_mul(x, x)
    x4 = _gf8_mul(x2, x2)
    return (x ^ x2 ^ x4) & 1


def _gf8_self_dual() -> tuple[int, ...]:
    for cand in itertools.combinations(range(1, 8), 3):
        if all(_gf8_trace(_gf8_mul(cand[i], cand[j])) == (1 if i == j else 0)
               for i in range(3) for j in range(3)):
            return cand
    raise AssertionError("GF(8) self-dual basis not found")


# ---------------------------------------------------------------------------
# 60-digit basis factories for the two rooms
# ---------------------------------------------------------------------------

def _mp_qutrit_chain() -> list[list[list]]:
    """[Z3, Q0, Q1, Q2] as lists of columns; entries exact mp.expjpi."""
    one, zero = mp.mpf(1), mp.mpf(0)
    s3 = 1 / mp.sqrt(3)
    chain = [[[one if j == m else zero for j in range(3)] for m in range(3)]]
    for a in range(3):
        chain.append([[mp.expjpi(mp.mpf(2 * ((a * j * j + m * j) % 3)) / 3)
                       * s3 for j in range(3)] for m in range(3)])
    return chain


def _mp_gf4_bases() -> list[list[list]]:
    """The 4 used GF(4) Pauli-class eigenbases (classes as in _gf4_chain;
    class 3 = ("XY","YZ") is the entangled one).  All generators square
    to +I (tensor of unit Paulis)."""
    classes = [("ZI", "IZ"), ("XI", "IX"), ("YI", "IY"), ("XY", "YZ")]
    bases = []
    for a, b in classes:
        gens = [(_mp_pauli_string(a), 1), (_mp_pauli_string(b), 1)]
        bases.append(joint_eigenbasis_mp(gens, 4))
    return bases


def _mp_gf8_bases() -> list[list[list]]:
    """Standard basis + the first 3 GF(8) symplectic-spread class eigenbases
    (classes a = 0, 1, 2 — exactly the bases used by the d=24 chain)."""
    one, zero = mp.mpf(1), mp.mpf(0)
    std = [[one if j == m else zero for j in range(8)] for m in range(8)]
    self_dual = _gf8_self_dual()

    def coords(x: int) -> tuple[int, ...]:
        return tuple(_gf8_trace(_gf8_mul(x, b)) for b in self_dual)

    bases = [std]
    for a in range(3):
        gen_bits = [(coords(x), coords(_gf8_mul(a, x))) for x in self_dual]
        # commuting guard via the symplectic form
        for (p1, q1), (p2, q2) in itertools.combinations(gen_bits, 2):
            sym = (sum(x * z for x, z in zip(p1, q2))
                   + sum(x * z for x, z in zip(p2, q1))) % 2
            assert sym == 0, "class generators do not commute"
        gens = []
        for p, q in gen_bits:
            eps = 1 if sum(x * z for x, z in zip(p, q)) % 2 == 0 else -1
            gens.append((_mp_pauli_xz(p, q), eps))
        bases.append(joint_eigenbasis_mp(gens, 8))
    return bases


def _mp_kron_cols(cols_a: list[list], cols_b: list[list]) -> list[list]:
    """All kron(a_col, b_col) columns, a-major (matches np.kron indexing)."""
    out = []
    for ca in cols_a:
        for cb in cols_b:
            out.append([x * y for x in ca for y in cb])
    return out


def build_bases_mp_d12() -> list[list[list]]:
    gf4 = _mp_gf4_bases()
    qutrit = _mp_qutrit_chain()
    return [_mp_kron_cols(gf4[i], qutrit[i]) for i in range(4)]


def build_bases_mp_d24() -> list[list[list]]:
    qutrit = _mp_qutrit_chain()
    gf8 = _mp_gf8_bases()
    return [_mp_kron_cols(qutrit[i], gf8[i]) for i in range(4)]


# ---------------------------------------------------------------------------
# mp feasibility / stationarity / Newton (d-generic ports of the d10 stage)
# ---------------------------------------------------------------------------

def _ip(col: list, v: list):
    return sum((c.conjugate() * z for c, z in zip(col, v)), mp.mpc(0))


def verify_bases_mp(bases: list[list[list]], d: int) -> dict:
    """Orthonormality and mutual unbiasedness at 60 digits — hard gate."""
    on_err = mp.mpf(0)
    for cols in bases:
        for m in range(d):
            for mm in range(m, d):
                ip = _ip(cols[m], cols[mm])
                target = mp.mpf(1) if m == mm else mp.mpf(0)
                on_err = max(on_err, abs(ip - target))
    mu_err = mp.mpf(0)
    dth = mp.mpf(1) / d
    for b1 in range(len(bases)):
        for b2 in range(b1 + 1, len(bases)):
            for m in range(d):
                for mm in range(d):
                    ip = _ip(bases[b1][m], bases[b2][mm])
                    mu_err = max(mu_err, abs(ip.real ** 2 + ip.imag ** 2
                                             - dth))
    assert on_err < mp.mpf(10) ** -54, "bases not orthonormal at 60 digits"
    assert mu_err < mp.mpf(10) ** -54, "chain not MU at 60 digits"
    return {"orthonormality_max_abs_err": mp.nstr(on_err, 5),
            "mutual_unbiasedness_max_abs_err": mp.nstr(mu_err, 5)}


def rayset_match_check(bases_mp: list[list[list]],
                       chain64: list[np.ndarray], d: int) -> float:
    """Same CONSTELLATION gate: every float64 column must overlap some mp
    column of the same basis with |<·,·>|² > 1 − 1e-9."""
    worst = 1.0
    for cols_mp, b64 in zip(bases_mp, chain64):
        cast = np.array([[complex(z.real, z.imag) for z in col]
                         for col in cols_mp])           # rows = mp columns
        for m in range(d):
            ov = np.abs(cast.conj() @ b64[:, m]) ** 2
            worst = min(worst, float(ov.max()))
    assert worst > 1 - 1e-9, f"mp/float64 ray sets differ (best {worst})"
    return worst


def feasibility_mp(flat_cols: list, v: list, d: int):
    nv2 = sum((z.real ** 2 + z.imag ** 2 for z in v), mp.mpf(0))
    dth = mp.mpf(1) / d
    ssum = mp.mpf(0)
    for col in flat_cols:
        ip = _ip(col, v)
        p = (ip.real ** 2 + ip.imag ** 2) / nv2
        ssum += (p - dth) ** 2
    return 1 - ssum / (1 - dth)


def stationarity_residual(flat_cols: list, x: list, v_ref: list,
                          d: int) -> list:
    """2d+2 real equations: A_v v − μ v (2d), ||v||² − 1, Im<v_ref, v>."""
    v = [mp.mpc(x[k], x[d + k]) for k in range(d)]
    nv2 = sum((t * t for t in x), mp.mpf(0))
    dth = mp.mpf(1) / d
    ips = [_ip(col, v) for col in flat_cols]
    ps = [ip.real ** 2 + ip.imag ** 2 for ip in ips]
    ts = [p - dth for p in ps]
    av = [sum((ts[j] * ips[j] * flat_cols[j][k] for j in range(len(ips))),
              mp.mpc(0)) for k in range(d)]
    mu = sum((t * p for t, p in zip(ts, ps)), mp.mpf(0)) / nv2
    res = [av[k] - mu * v[k] for k in range(d)]
    gauge = sum((r.conjugate() * z for r, z in zip(v_ref, v)), mp.mpc(0)).imag
    return ([r.real for r in res] + [r.imag for r in res]
            + [nv2 - 1, gauge])


def newton_mp(flat_cols: list, v0: np.ndarray, d: int,
              max_iters: int = 40) -> tuple[list, list, list]:
    """Least-squares Newton (normal equations) on the stationarity system;
    central finite-difference Jacobian with step 1e-20."""
    v0 = v0 / np.linalg.norm(v0)
    v0 = v0 * np.exp(-1j * np.angle(v0[np.argmax(np.abs(v0))]))  # gauge fix
    x = [mp.mpf(float(v0[k].real)) for k in range(d)] + \
        [mp.mpf(float(v0[k].imag)) for k in range(d)]
    v_ref = [mp.mpc(x[k], x[d + k]) for k in range(d)]
    eps = mp.mpf(10) ** FD_EPS_EXP
    target = mp.mpf(10) ** NEWTON_TARGET_EXP
    res_hist, f_hist = [], []
    for _ in range(max_iters):
        g0 = stationarity_residual(flat_cols, x, v_ref, d)
        rn = mp.sqrt(sum((g * g for g in g0), mp.mpf(0)))
        res_hist.append(rn)
        f_hist.append(feasibility_mp(flat_cols,
                                     [mp.mpc(x[k], x[d + k])
                                      for k in range(d)], d))
        if rn < target:
            break
        jac = mp.matrix(len(g0), 2 * d)
        for k in range(2 * d):
            xp, xm = list(x), list(x)
            xp[k] += eps
            xm[k] -= eps
            gp = stationarity_residual(flat_cols, xp, v_ref, d)
            gm = stationarity_residual(flat_cols, xm, v_ref, d)
            for r in range(len(g0)):
                jac[r, k] = (gp[r] - gm[r]) / (2 * eps)
        jt = jac.T
        rhs = -(jt * mp.matrix(g0))
        step = mp.lu_solve(jt * jac, rhs)
        x = [x[k] + step[k] for k in range(2 * d)]
    return x, res_hist, f_hist


def schmidt_mp(v: list, shape: tuple[int, int]) -> list:
    """Schmidt eigenvalues across C^a⊗C^b: eigenvalues of the smaller
    reduced Gram (mp.eighe), descending; v assumed unit."""
    a, b = shape
    mat = [[v[i * b + j] for j in range(b)] for i in range(a)]
    if a <= b:           # G = M M† (a×a)
        g = [[sum((mat[i][k] * mat[j][k].conjugate() for k in range(b)),
                  mp.mpc(0)) for j in range(a)] for i in range(a)]
        n = a
    else:                # G = M† M (b×b)
        g = [[sum((mat[k][i].conjugate() * mat[k][j] for k in range(a)),
                  mp.mpc(0)) for j in range(b)] for i in range(b)]
        n = b
    gm = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            gm[i, j] = g[i][j]
    evals, _ = mp.eighe(gm)
    lams = sorted((evals[i].real if hasattr(evals[i], "real") else evals[i]
                   for i in range(n)), reverse=True)
    assert abs(sum(lams, mp.mpf(0)) - 1) < mp.mpf(10) ** -50
    return lams


def cluster_mp(sorted_vals: list, tol) -> list[tuple]:
    """Group an ascending list into (representative, multiplicity) runs."""
    groups: list[list] = []
    for val in sorted_vals:
        if not groups or val - groups[-1][0] > tol:
            groups.append([val, 1])
        else:
            groups[-1][1] += 1
    return [(g[0], g[1]) for g in groups]


# ---------------------------------------------------------------------------
# float64 stage (d-generic port of the d10 stage)
# ---------------------------------------------------------------------------

def lemma1_feasibility_np(bases: list[np.ndarray], v: np.ndarray,
                          d: int) -> float:
    v = v / np.linalg.norm(v)
    ssum = 0.0
    for b in bases:
        p = np.abs(b.conj().T @ v) ** 2
        ssum += float(np.sum((p - 1.0 / d) ** 2))
    return 1.0 - ssum / (1.0 - 1.0 / d)


def float64_stage(room: Room, chain: list[np.ndarray], d: int, *,
                  restarts: int, iters: int, long_iters: int,
                  polish_iters: int) -> dict:
    """Many-restart ascent, plateau census, representative polishing —
    polish hard before trusting digits (the soft-mode/crawl lesson)."""
    values, vecs = [], []
    for _ in range(restarts):
        v0 = RNG.standard_normal(d) + 1j * RNG.standard_normal(d)
        v, val = room.ascend(v0, iters=iters, tol=1e-15)
        values.append(val)
        vecs.append(v)
    arr = np.array(values)
    quick_best = float(arr.max())
    plateau_hits = int(np.sum(arr > quick_best - 1e-6))

    order = np.argsort(arr)[::-1]
    rep_idx = list(order[:12]) + [
        int(order[int(q * (restarts - 1))])
        for q in (0.10, 0.25, 0.40, 0.55, 0.70, 0.85, 1.0)]
    polished = []
    best_vec, best_val = None, -1.0
    for idx in rep_idx:
        v, val = room.ascend(vecs[idx], iters=long_iters, tol=0.0)
        vp, resid = newton_polish(room, v, iters=polish_iters)
        fp = room.feasibility(vp)
        if resid > 1e-10 or fp < val - 1e-9:   # polish failed — keep ascent
            vp, fp, resid = v, val, float("nan")
        polished.append((fp, resid))
        if fp > best_val:
            best_val, best_vec = fp, vp
    levels: list[list[float]] = []
    for fp, _ in sorted(polished, reverse=True):
        if not levels or levels[-1][0] - fp > 1e-9:
            levels.append([fp, 1])
        else:
            levels[-1][1] += 1
            levels[-1][0] = max(levels[-1][0], fp)

    assert best_vec is not None and best_val >= quick_best - 1e-9
    xerr = abs(lemma1_feasibility_np(chain, best_vec, d)
               - room.feasibility(best_vec))
    for _ in range(8):
        w = RNG.standard_normal(d) + 1j * RNG.standard_normal(d)
        xerr = max(xerr, abs(lemma1_feasibility_np(chain, w, d)
                             - room.feasibility(w)))
    assert xerr < 1e-10, "Lemma-1 identity broken at float64"
    return {
        "restarts": restarts,
        "iters_per_restart": iters,
        "quick_best": quick_best,
        "plateau_hits_within_1e6": plateau_hits,
        "plateau_fraction": round(plateau_hits / restarts, 4),
        "crawl_note": ("short ascents smear below the wall (soft Hessian "
                       "modes); plateau census mixes crawl with genuine "
                       "lower maxima — see polished levels"),
        "polish": {"long_reascent_iters": long_iters,
                   "newton_polish_iters": polish_iters,
                   "representatives": len(rep_idx)},
        "polished_stationary_levels": [
            {"value": round(v, 12), "representatives": c} for v, c in levels],
        "top_value": best_val,
        "second_stationary_value": (round(levels[1][0], 12)
                                    if len(levels) > 1 else None),
        "lemma1_vs_room_max_abs_err": xerr,
        "_best_vec": best_vec,   # stripped before JSON
    }


# ---------------------------------------------------------------------------
# PSLQ menu + rational equality probes
# ---------------------------------------------------------------------------

def pslq_menu(d: int):
    one = mp.mpf(1)
    s2, s3, s5 = mp.sqrt(2), mp.sqrt(3), mp.sqrt(5)
    s6, s10 = mp.sqrt(6), mp.sqrt(10)
    sd1 = mp.sqrt(d - 1)
    menu = [
        ("linear[x,1,sqrt2,sqrt3,sqrt6]",
         lambda x: [x, one, s2, s3, s6], (0,), 10 ** 8),
        ("linear[x,1,sqrt2,sqrt3,sqrt5,sqrt6,sqrt10]",
         lambda x: [x, one, s2, s3, s5, s6, s10], (0,), 10 ** 6),
        (f"linear[x,1,sqrt{d - 1}]",
         lambda x: [x, one, sd1], (0,), 10 ** 8),
        ("linear[x,1,sqrt2]", lambda x: [x, one, s2], (0,), 10 ** 8),
        ("linear[x,1,sqrt3]", lambda x: [x, one, s3], (0,), 10 ** 8),
        ("linear[x,1,sqrt6]", lambda x: [x, one, s6], (0,), 10 ** 8),
        ("minpoly_deg2[x^2,x,1]",
         lambda x: [x * x, x, one], (0, 1), 10 ** 8),
        ("minpoly_deg3[x^3,...,1]",
         lambda x: [x ** 3, x * x, x, one], (0, 1, 2), 10 ** 6),
        ("minpoly_deg4[x^4,...,1]",
         lambda x: [x ** 4, x ** 3, x * x, x, one], (0, 1, 2, 3), 10 ** 5),
        ("quad_over_Q(sqrt6)[x^2,x,1,s*x^2,s*x,s]",
         lambda x: [x * x, x, one, s6 * x * x, s6 * x, s6],
         (0, 1, 3, 4), 10 ** 6),
    ]
    return menu


def try_pslq(label: str, vec: list, xdep: tuple, maxcoeff: int) -> dict:
    tol = mp.mpf(10) ** PSLQ_TOL_EXP
    hit_thresh = mp.mpf(10) ** HIT_RESID_EXP
    out = {"basis": label, "maxcoeff": maxcoeff, "hit": False,
           "coefficients": None, "residual": None}
    rel = pslq(vec, tol=tol, maxcoeff=maxcoeff, maxsteps=20000)
    if rel is None:
        out["note"] = "pslq found no relation"
        return out
    resid = abs(sum((mp.mpf(c) * t for c, t in zip(rel, vec)), mp.mpf(0)))
    out["coefficients"] = [int(c) for c in rel]
    out["residual"] = mp.nstr(resid, 5)
    degenerate = all(rel[i] == 0 for i in xdep)
    within = max(abs(c) for c in rel) <= maxcoeff
    if degenerate:
        out["note"] = "degenerate (no x-dependence) — rejected"
    elif not within:
        out["note"] = "coefficient cap exceeded — rejected"
    elif resid >= hit_thresh:
        out["note"] = "plug-back residual too large — rejected"
    else:
        out["hit"] = True
        digits_explained = float(-mp.log10(resid)) if resid > 0 else 57.0
        coeff_digits = sum(math.log10(max(1, abs(c))) for c in rel)
        out["significance_digits"] = round(digits_explained - coeff_digits, 1)
        if out["significance_digits"] < 15:
            out["note"] = "weak fit — possibly spurious, treat with care"
    return out


def rational_probes(w, d: int) -> dict:
    """Exact-equality tests: PSLQ [x,1] for any simple rational, plus named
    (d−a)/(d−1)-adjacent guesses, at 1e-50."""
    eq_tol = mp.mpf(10) ** RATIONAL_EQ_EXP
    rel = pslq([w, mp.mpf(1)], tol=mp.mpf(10) ** PSLQ_TOL_EXP,
               maxcoeff=10 ** 8, maxsteps=20000)
    rational_hit = None
    if rel is not None and rel[0] != 0:
        cand = Fraction(-rel[1], rel[0])
        if abs(w - mp.mpf(cand.numerator) / cand.denominator) < eq_tol:
            rational_hit = f"{cand.numerator}/{cand.denominator}"
    guesses = {}
    named = {f"(d-{a})/(d-1)": Fraction(d - a, d - 1) for a in range(1, 7)}
    named["1 - 1/(2(d-1))"] = 1 - Fraction(1, 2 * (d - 1))
    named["1 - 1/(4(d-1))"] = 1 - Fraction(1, 4 * (d - 1))
    named["1 - (49/200)/(d-1)"] = 1 - Fraction(49, 200 * (d - 1))
    for label, frac in named.items():
        gap = abs(w - mp.mpf(frac.numerator) / frac.denominator)
        guesses[label] = {"value": f"{frac.numerator}/{frac.denominator}",
                          "abs_gap": mp.nstr(gap, 5),
                          "equal_at_1e-50": bool(gap < eq_tol)}
    return {"pslq_rational": rational_hit,
            "named_guesses": guesses,
            "any_exact": bool(rational_hit
                              or any(g["equal_at_1e-50"]
                                     for g in guesses.values()))}


# ---------------------------------------------------------------------------
# the per-room hunt
# ---------------------------------------------------------------------------

def hunt_room(name: str, d: int, k: int, chain: list[np.ndarray],
              bases_mp: list[list[list]], shape: tuple[int, int],
              float64_cfg: dict, label: str,
              entangled_note: str) -> tuple[dict, dict]:
    print(f"\n{'=' * 72}\nROOM {name}: {label}")
    basis_checks = verify_bases_mp(bases_mp, d)
    flat_cols = [col for cols in bases_mp for col in cols]
    print(f"mp bases verified at 60 digits: orthonormality err "
          f"{basis_checks['orthonormality_max_abs_err']}, MU err "
          f"{basis_checks['mutual_unbiasedness_max_abs_err']}")
    ray_worst = rayset_match_check(bases_mp, chain, d)
    print(f"float64 ray-set match: min best-overlap {ray_worst:.2e} "
          f"(same constellation)")

    verify_chain(d, chain)
    room = Room(d, chain, label)
    f64 = float64_stage(room, chain, d, **float64_cfg)
    best_vec = f64.pop("_best_vec")
    print(f"float64: quick best {f64['quick_best']:.12f} · plateau "
          f"{f64['plateau_hits_within_1e6']}/{f64['restarts']} · polished "
          f"top {f64['top_value']:.15f}")
    print("  stationary levels: " + ", ".join(
        f"{lv['value']:.10f}(x{lv['representatives']})"
        for lv in f64["polished_stationary_levels"]))

    x, res_hist, f_hist = newton_mp(flat_cols, best_vec, d)
    v_mp = [mp.mpc(x[i], x[d + i]) for i in range(d)]
    nv = mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in v_mp), mp.mpf(0)))
    v_mp = [z / nv for z in v_mp]
    newton_resid = res_hist[-1]
    converged = newton_resid < mp.mpf(10) ** NEWTON_TARGET_EXP
    f_star = feasibility_mp(flat_cols, v_mp, d)
    f_prev = f_hist[-2] if len(f_hist) > 1 else f_hist[-1]
    df = abs(f_star - f_prev)
    stable_digits = (57 if df == 0 else min(57, int(mp.floor(-mp.log10(df)))))
    print(f"Newton (dps={DPS}): {len(res_hist)} iterates · residual "
          f"{mp.nstr(newton_resid, 5)} · converged={converged} · "
          f"f stable to {stable_digits} digits")
    print(f"W (50 digits)   = {mp.nstr(f_star, 50)}")
    print(f"1−W (50 digits) = {mp.nstr(1 - f_star, 50)}")
    assert converged, f"{name}: Newton did not reach 1e-52"

    v_cast = np.array([complex(z.real, z.imag) for z in v_mp])
    cast_err = abs(room.feasibility(v_cast) - float(f_star))
    assert cast_err < 1e-12, "mp maximizer disagrees with float64 room"

    # μ = Σ t_j p_j and the affine identity μ = (1−1/d)(1−f)
    dth = mp.mpf(1) / d
    ps = []
    for col in flat_cols:
        ip = _ip(col, v_mp)
        ps.append(ip.real ** 2 + ip.imag ** 2)
    mu_star = sum(((p - dth) * p for p in ps), mp.mpf(0))
    mu_gap = abs(mu_star - (1 - dth) * (1 - f_star))
    assert mu_gap < mp.mpf(10) ** -48, "μ ≠ (1−1/d)(1−f) — identity broken"
    print(f"μ (50 digits)   = {mp.nstr(mu_star, 50)}  "
          f"[= ({d - 1}/{d})(1−W), gap {mp.nstr(mu_gap, 3)}]")

    # overlap profiles at 60 digits: sorted p per basis, multiplets, democracy
    profiles = []
    for bi in range(k):
        pb = sorted(ps[d * bi: d * (bi + 1)])
        psum = abs(sum(pb, mp.mpf(0)) - 1)
        assert psum < mp.mpf(10) ** -50, "profile does not sum to 1"
        profiles.append(pb)
    tol_cluster = mp.mpf(10) ** -40
    structures = [cluster_mp(pb, tol_cluster) for pb in profiles]
    gaps = {}
    for i in range(k):
        for j in range(i + 1, k):
            gaps[(i, j)] = max(abs(a - b)
                               for a, b in zip(profiles[i], profiles[j]))
    # equivalence classes of bases sharing one profile
    classes: list[list[int]] = []
    for i in range(k):
        for cls in classes:
            if gaps[tuple(sorted((cls[0], i)))] < tol_cluster:
                cls.append(i)
                break
        else:
            classes.append([i])
    democratic = len(classes) == 1
    structure_note = (
        "fully democratic — all bases share one profile" if democratic
        else f"basis profile classes {classes} "
             f"(multiplicities per basis: "
             f"{[[m for _, m in st] for st in structures]})")
    print("profile multiplicities per basis: "
          + " | ".join(str([m for _, m in st]) for st in structures))
    print(f"profile classes: {classes} · {structure_note}")
    print(f"entangled-basis note: {entangled_note}")

    lams = schmidt_mp(v_mp, shape)
    schmidt_struct = cluster_mp(sorted(lams), tol_cluster)
    print(f"Schmidt eigs {shape}: "
          + ", ".join(mp.nstr(x, 30) for x in lams)
          + f" · multiplicities {[m for _, m in schmidt_struct]}")

    # PSLQ hunt
    menu = pslq_menu(d)
    targets = [("W", f_star), ("one_minus_W", 1 - f_star), ("mu", mu_star),
               ("defect_times_dminus1", (1 - f_star) * (d - 1))]
    distinct_lams = list(reversed(cluster_mp(sorted(lams), tol_cluster)))
    targets += [(f"schmidt_lambda_{i}", val)
                for i, (val, _) in enumerate(distinct_lams)]
    for ci, cls in enumerate(classes):
        rep = cls[0]
        # cap PSLQ profile targets per class at 8 (runtime guard; the full
        # distinct-value list still lands in the profile record below)
        targets += [(f"profile_class{ci}_basis{rep}_{i}", val)
                    for i, (val, _) in enumerate(structures[rep][:8])]
    pslq_results, hits = [], []
    for tname, val in targets:
        attempts = []
        for lbl, vecf, xdep, mc in menu:
            res = try_pslq(lbl, vecf(val), xdep, mc)
            attempts.append(res)
            if res["hit"]:
                hits.append({"target": tname,
                             "value_50": mp.nstr(val, 50), **res})
        pslq_results.append({"target": tname, "value_50": mp.nstr(val, 50),
                             "attempts": attempts})

    rationals = {"W": rational_probes(f_star, d),
                 "one_minus_W": rational_probes(1 - f_star, d)}
    wall_hit = (any(h["target"] in ("W", "one_minus_W") for h in hits)
                or rationals["W"]["any_exact"]
                or rationals["one_minus_W"]["any_exact"])
    print(f"PSLQ: {len(hits)} validated hit(s) across {len(targets)} targets"
          f" x {len(menu)} bases")
    for h in hits:
        print(f"  HIT {h['target']} · {h['basis']} · coeffs "
              f"{h['coefficients']} · resid {h['residual']} · significance "
              f"{h.get('significance_digits')}")
    if not hits:
        print("  no validated relation found — the wall resists this menu")
    print(f"rational/named-guess equality: "
          f"W {rationals['W']['any_exact']} · "
          f"1−W {rationals['one_minus_W']['any_exact']}")
    print(f"closed_form_found[{name}]: {wall_hit}")

    record = {
        "room": {"d": d, "k": k, "label": label,
                 "bipartition": list(shape),
                 "entangled_basis_note": entangled_note},
        "prior_sampled_wall": PRIOR[f"{name}_wall_study_sampled_max"
                                    if name == "d12"
                                    else "d24_aligned_room_polished_max"],
        "mp_basis_verification": basis_checks,
        "float64_rayset_min_best_overlap": ray_worst,
        "float64_stage": f64,
        "newton": {
            "system": f"A_v v = mu v + unit norm + phase gauge; "
                      f"{2 * d + 2} eqs, {2 * d} unknowns; central FD "
                      f"Jacobian eps 1e-20; normal equations",
            "iterates": len(res_hist),
            "residual_history": [mp.nstr(r, 5) for r in res_hist],
            "final_residual": mp.nstr(newton_resid, 5),
            "converged_below_1e-52": bool(converged),
            "value_stability_digits": stable_digits,
            "float64_consistency_abs_err": cast_err,
        },
        "wall_value_50": mp.nstr(f_star, 50),
        "one_minus_wall_50": mp.nstr(1 - f_star, 50),
        "mu_50": mp.nstr(mu_star, 50),
        "mu_identity_gap": mp.nstr(mu_gap, 3),
        "defect_times_dminus1_50": mp.nstr((1 - f_star) * (d - 1), 50),
        "profile": {
            "multiplicities_per_basis": [[m for _, m in st]
                                         for st in structures],
            "pairwise_max_gaps": {f"{i}{j}": mp.nstr(g, 3)
                                  for (i, j), g in sorted(gaps.items())},
            "basis_profile_classes": classes,
            "democratic": bool(democratic),
            "structure_note": structure_note,
            "values_50_per_class": {
                f"class{ci}_basis{cls[0]}": [mp.nstr(v, 50)
                                             for v, _ in structures[cls[0]]]
                for ci, cls in enumerate(classes)},
        },
        "schmidt": {
            "eigenvalues_50": [mp.nstr(x, 50) for x in lams],
            "multiplicities": [m for _, m in schmidt_struct],
        },
        "pslq": {"targets": pslq_results, "hits": hits},
        "rational_equality_probes": rationals,
        "closed_form_found": bool(wall_hit),
    }
    internals = {"f_star": f_star, "v_mp": v_mp}
    return record, internals


def profile_lift_probe(rec12: dict, rec24: dict) -> dict:
    """Check whether the d=24 democratic profile is the d=12 profile halved
    with doubled multiplicities, using the rounded evidence strings."""
    key12 = next(iter(rec12["profile"]["values_50_per_class"]))
    key24 = next(iter(rec24["profile"]["values_50_per_class"]))
    vals12 = rec12["profile"]["values_50_per_class"][key12]
    vals24 = rec24["profile"]["values_50_per_class"][key24]
    if len(vals12) != len(vals24):
        max_profile_err = None
        profile_half = False
    else:
        diffs = [abs(mp.mpf(a) - 2 * mp.mpf(b))
                 for a, b in zip(vals12, vals24)]
        max_profile_err = max(diffs) if diffs else mp.mpf(0)
        profile_half = bool(max_profile_err < mp.mpf(10) ** -50)

    mult12 = rec12["profile"]["multiplicities_per_basis"]
    mult24 = rec24["profile"]["multiplicities_per_basis"]
    multiplicities_double = bool(
        len(mult12) == len(mult24)
        and all(len(a) == len(b) and all(2 * x == y for x, y in zip(a, b))
                for a, b in zip(mult12, mult24)))

    sch12 = rec12["schmidt"]["eigenvalues_50"]
    sch24 = rec24["schmidt"]["eigenvalues_50"]
    schmidt_err = max(
        (abs(mp.mpf(a) - mp.mpf(b)) for a, b in zip(sch12, sch24)),
        default=mp.mpf("+inf")) if len(sch12) == len(sch24) else mp.mpf("+inf")

    return {
        "question": "does the d=24 democratic profile lift the d=12 profile by halving values and doubling multiplicities?",
        "d12_profile_key": key12,
        "d24_profile_key": key24,
        "profile_value_relation": "d12_value = 2*d24_value",
        "profile_max_abs_error": (None if max_profile_err is None
                                  else mp.nstr(max_profile_err, 5)),
        "profile_relation_at_1e-50": profile_half,
        "multiplicities_double": multiplicities_double,
        "schmidt_max_abs_error": mp.nstr(schmidt_err, 5),
        "schmidt_relation_at_1e-50": bool(schmidt_err < mp.mpf(10) ** -50),
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> int:
    if not HAVE_MPMATH:
        print("mpmath is required: run under the nix sympy shell\n"
              "  nix shell --impure --expr '(builtins.getFlake \"nixpkgs\")."
              "legacyPackages.x86_64-linux.python3.withPackages "
              "(ps: [ ps.numpy ps.sympy ])' -c python3 ...")
        return 1
    mp.dps = DPS

    qutrit = _odd_prime_chain(3)
    gf8 = _gf8_chain()
    chain24 = [np.kron(qutrit[i], gf8[i]) for i in range(4)]

    rec12, int12 = hunt_room(
        "d12", 12, 4, CHAINS[12], build_bases_mp_d12(), (4, 3),
        {"restarts": 512, "iters": 600, "long_iters": 8000,
         "polish_iters": 25},
        "d=12 after k=4 aligned GF(4)x3 product",
        "GF(4) class 3 = (XY,YZ) is entangled on the 2-qubit side — "
        "watch whether its basis profile leaves the others' class")
    rec24, int24 = hunt_room(
        "d24", 24, 4, chain24, build_bases_mp_d24(), (3, 8),
        {"restarts": 384, "iters": 400, "long_iters": 20000,
         "polish_iters": 30},
        "d=24 after k=4 aligned 3x8 product (qutrit chain complete)",
        "GF(8) spread bases 1..3 are entangled across the three qubits; "
        "the A(qutrit) side is the complete chain")

    # cross-room probe: both rooms are k=4=a+1 with the complete qutrit chain
    c12 = (1 - int12["f_star"]) * 11
    c24 = (1 - int24["f_star"]) * 23
    cdiff = abs(c12 - c24)
    ratio_rel = pslq([1 - int12["f_star"], 1 - int24["f_star"]],
                     tol=mp.mpf(10) ** PSLQ_TOL_EXP, maxcoeff=10 ** 8,
                     maxsteps=20000)
    ratio_hit = None
    if ratio_rel is not None and ratio_rel[0] != 0:
        resid = abs(ratio_rel[0] * (1 - int12["f_star"])
                    + ratio_rel[1] * (1 - int24["f_star"]))
        if resid < mp.mpf(10) ** HIT_RESID_EXP:
            ratio_hit = {"coefficients": [int(c) for c in ratio_rel],
                         "residual": mp.nstr(resid, 5)}
    profile_lift = profile_lift_probe(rec12, rec24)
    print(f"\n{'=' * 72}\nCROSS-ROOM: 11·defect12 = {mp.nstr(c12, 40)}")
    print(f"            23·defect24 = {mp.nstr(c24, 40)}")
    print(f"            |difference| = {mp.nstr(cdiff, 5)} → "
          f"{'EQUAL' if cdiff < mp.mpf(10) ** -50 else 'NOT equal'} "
          f"(the wall-study ≈0.2450 coincidence "
          f"{'survives' if cdiff < mp.mpf(10) ** -6 else 'dies'} at 60 digits"
          f"{' but is not exact' if mp.mpf(10) ** -50 <= cdiff < mp.mpf(10) ** -6 else ''})")
    print(f"            defect ratio PSLQ: {ratio_hit or 'no small relation'}")
    print("            profile lift: "
          f"half={profile_lift['profile_relation_at_1e-50']} "
          f"maxerr={profile_lift['profile_max_abs_error']} · "
          f"multiplicities_double={profile_lift['multiplicities_double']} · "
          f"schmidt_same={profile_lift['schmidt_relation_at_1e-50']}")

    result = {
        "schema": "invariant_systems.mub6_d12_d24_closed_form_hunt.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seed": 12240612,
        "prior_reference": PRIOR,
        "pipeline": {
            "dps": DPS,
            "float64": "frozen-seed fixed-point ascent + long re-ascent + "
                       "float64 stationarity Newton polish (soft-mode "
                       "lesson: polish hard before trusting digits)",
            "mp_bases": "exact Pauli-class joint-eigenprojector "
                        "reconstruction (Galois sides) + exact expjpi "
                        "qutrit; gates: ON<1e-54, MU<1e-54, float64 "
                        "ray-set match >1-1e-9",
            "newton": "A_v v = mu v + norm + gauge, central FD Jacobian "
                      "1e-20, normal equations, residual < 1e-52",
            "pslq": f"tol 1e{PSLQ_TOL_EXP}, plug-back < 1e{HIT_RESID_EXP}, "
                    "x-coefficients not all zero, significance reported",
        },
        "rooms": {"d12_k4": rec12, "d24_k4": rec24},
        "cross_room": {
            "question": "both rooms are k=4=a+1 aligned products with the "
                        "complete qutrit chain (a=3); wall-study samples "
                        "hinted defect*(d-1) ~ 0.2450 for BOTH",
            "defect12_times_11_50": mp.nstr(c12, 50),
            "defect24_times_23_50": mp.nstr(c24, 50),
            "abs_difference": mp.nstr(cdiff, 5),
            "equal_at_1e-50": bool(cdiff < mp.mpf(10) ** -50),
            "defect_ratio_pslq": ratio_hit,
            "profile_lift": profile_lift,
        },
        "closed_form_found": {"d12_k4": rec12["closed_form_found"],
                              "d24_k4": rec24["closed_form_found"]},
        "non_claims": [
            "sampled_and_polished_values_are_lower_bounds_not_the_proven_max",
            "newton_certifies_a_stationary_point_not_global_optimality",
            "pslq_fits_are_high_precision_numerics_not_algebraic_proofs",
            "a_miss_on_this_menu_does_not_exclude_higher_degree_or_other_fields",
            "profile_and_cross_room_structure_are_observations_not_theorems",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n",
                             encoding="utf-8")
    print(f"\nclosed_form_found: d12={rec12['closed_form_found']} "
          f"d24={rec24['closed_form_found']}")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
