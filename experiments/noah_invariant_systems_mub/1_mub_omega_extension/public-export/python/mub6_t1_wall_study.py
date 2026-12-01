#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Wall study for T1 — the OTHER product triple in C^6 (McNulty–Weigert).

McNulty–Weigert [arXiv:1111.3632] prove that, up to equivalence, exactly
TWO triples of mutually unbiased PRODUCT bases exist in C^6:

  T0 (direct):   {Z2⊗Z3, X2⊗Q0, Y2⊗Q1} — the canonical triple, whose
                 fourth-simplex wall is exact: W(T0) = (88+3√6)/100
                 (attained, algebraic witness — d6-wall-attainment-exact).
  T1 (indirect): their Eq. (40),
                 {|j_z,J_z⟩; |j_x,J_x⟩; |0_y,J_y⟩, |1_y,J_w⟩}
                 with (their Eqs. (11),(16),(17)) j_z the standard qubit,
                 j_x = (|0⟩±|1⟩)/√2, |0_y⟩ = (|0⟩+i|1⟩)/√2,
                 |1_y⟩ = (|0⟩−i|1⟩)/√2; J_z the standard qutrit, J_x the
                 DFT columns ω^{jm}/√3, J_y the columns of
                 H_y = (1/√3)[[1,1,1],[ω,ω²,1],[ω,1,ω²]] and J_w the
                 columns of H_w = (1/√3)[[1,1,1],[ω²,1,ω],[ω²,ω,1]]
                 (rows j, columns m).  T1's third basis is an INDIRECT
                 product basis: the qutrit basis depends on the qubit
                 y-outcome — six product vectors, two different qutrit
                 bases.  T1 is NOT equivalent to a direct product triple.

This module measures T1's fourth-simplex wall with the full ladder that
cracked T0 (and ran on d=10):

  1. float64 — frozen-seed fixed-point ascent (2048 restarts), plateau
     census, representative re-ascents + float64 Newton polish into
     distinct stationary levels; PRODUCT-CONSTRAINED ascent (rank-1 snap
     to the a⊗b manifold, 256 restarts); maximizer Schmidt spectrum
     across C²⊗C³ and the per-basis sorted overlap profile.
  2. mpmath dps=60 — T1 rebuilt at 60 digits and VERIFIED (orthonormality
     + mutual unbiasedness < 1e-54) before use; Lemma-1 feasibility
     f(v) = 1 − Σ(p−1/6)²/(1−1/6) over the 18 T1 vectors (cross-checked
     against the Room residual projector at float64); Newton on the
     stationarity system A_v v = μ v (A_v = Σ t_j P_j, t_j = p_j − 1/6)
     in 12 real coordinates + unit-norm + phase-gauge, central FD
     Jacobian (eps 1e-20), residual target < 1e-52.
  3. PSLQ (dps=60) on W(T1), 1−W(T1), μ, the Schmidt eigenvalues and
     every distinct overlap-profile value, against the asked menu:
     linear [x,1,√2,√3,√6] and [x,1,√2,√3,√5,√6]; minimal polynomials of
     degree 2 (maxcoeff 1e8), 3 (1e6), 4 (1e5); 6-term quadratics over
     Q(√6), Q(√2), Q(√3).  Every return is plug-back validated; any
     validated LINEAR hit is additionally reconstructed into an explicit
     surd expression x = (a + Σ b_k√n_k)/c, gcd-reduced and re-verified
     against the 60-digit value at 1e-50 (derived_closed_forms).

Two headline questions, answered exactly at 60 digits:

  * Is W(T1) == W(T0) = (88+3√6)/100?  The two walls are the only two
    product-triple rooms of C^6 — equality would be structural.
  * The product-constrained ceiling: T0's product ceiling is exactly 4/5
    by the PRODUCT_CEILING_LAW, whose hypothesis is an ALIGNED direct
    product triple (qubit chain ⊗ qutrit chain, componentwise).  T1 is
    NOT an aligned direct product triple — its third basis splits the
    qutrit factor by the qubit y-outcome — so the law does NOT directly
    apply.  T1's qubit marginals still run over the complete {z,x,y}
    chain, but the qutrit sums no longer separate.  We measure the
    product-constrained maximum empirically and report whether it
    differs from 4/5, without claiming the law either way.

Evidence JSON; frozen seed 16061226; sampled values remain lower bounds
on the true maxima; Newton certifies a stationary point, not global
optimality; PSLQ fits — if any — are high-precision numerics, not
algebraic proofs (the certificate lanes own those).
"""
from __future__ import annotations

import cmath
import json
import math
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_wall_study import Room
from mub6_symmetry_orbit_study import newton_polish

try:
    from mpmath import mp, pslq
    HAVE_MPMATH = True
except ImportError:  # pragma: no cover — run under the nix sympy shell
    HAVE_MPMATH = False

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "t1-wall-study-2026-06-12.json")

RNG = np.random.default_rng(16061226)  # frozen seed — replayable

D = 6
RESTARTS = 2048
PRODUCT_RESTARTS = 256
DPS = 60
FD_EPS_EXP = -20          # central finite-difference step 1e-20
NEWTON_TARGET_EXP = -52   # stationarity residual target (< the asked 1e-50)
PSLQ_TOL_EXP = -44        # PSLQ tolerance (coords are good to ~1e-50)
HIT_RESID_EXP = -38       # plug-back validation threshold

T0_WALL_STR = "(88+3*sqrt(6))/100"   # the T0 wall — exact, attained
PRODUCT_CEILING_T0 = "4/5"           # the aligned-product-law ceiling at T0


# ---------------------------------------------------------------------------
# T1 construction (numpy) + verification
# ---------------------------------------------------------------------------

def build_t1_np() -> list[np.ndarray]:
    """T1 = McNulty–Weigert Eq. (40), as three 6x6 column-basis matrices
    in the kron convention row = j2*3 + j3."""
    w = cmath.exp(2j * math.pi / 3)
    s2, s3 = 1 / math.sqrt(2), 1 / math.sqrt(3)
    jz = np.eye(2, dtype=complex)
    jx = np.array([[1, 1], [1, -1]], dtype=complex) * s2
    y0 = np.array([1, 1j], dtype=complex) * s2    # |0_y>
    y1 = np.array([1, -1j], dtype=complex) * s2   # |1_y>
    Jz = np.eye(3, dtype=complex)
    Jx = np.array([[w ** (j * m) for m in range(3)]
                   for j in range(3)], dtype=complex) * s3
    Hy = np.array([[1, 1, 1], [w, w ** 2, 1], [w, 1, w ** 2]],
                  dtype=complex) * s3
    Hw = np.array([[1, 1, 1], [w ** 2, 1, w], [w ** 2, w, 1]],
                  dtype=complex) * s3
    b2 = np.zeros((6, 6), dtype=complex)
    for m in range(3):
        b2[:, m] = np.kron(y0, Hy[:, m])       # |0_y> ⊗ (H_y col m)
        b2[:, m + 3] = np.kron(y1, Hw[:, m])   # |1_y> ⊗ (H_w col m)
    return [np.kron(jz, Jz), np.kron(jx, Jx), b2]


def verify_t1_np(t1: list[np.ndarray], tol: float = 1e-10) -> dict:
    """Explicit 1e-10 gate (stricter than Room's verify_chain): each member
    an orthonormal basis of C^6, all pairs mutually unbiased (1/6)."""
    on_err = 0.0
    for b in t1:
        on_err = max(on_err, float(np.max(np.abs(b.conj().T @ b - np.eye(D)))))
    mu_err = 0.0
    for i in range(3):
        for j in range(i + 1, 3):
            ov = np.abs(t1[i].conj().T @ t1[j]) ** 2
            mu_err = max(mu_err, float(np.max(np.abs(ov - 1.0 / D))))
    assert on_err < tol, f"T1 not orthonormal at {tol}: {on_err}"
    assert mu_err < tol, f"T1 not pairwise MU at {tol}: {mu_err}"
    return {"orthonormality_max_abs_err": on_err,
            "mutual_unbiasedness_max_abs_err": mu_err, "tolerance": tol}


# ---------------------------------------------------------------------------
# float64 stage
# ---------------------------------------------------------------------------

def lemma1_feasibility_np(bases: list[np.ndarray], v: np.ndarray) -> float:
    """Lemma 1 (PRODUCT_CEILING_LAW.md): f = 1 − Σ(p − 1/d)²/(1 − 1/d).
    Valid for ANY MU triple (three mutually orthogonal simplices), so it
    holds for the indirect T1 just as for T0 — cross-checked vs Room."""
    v = v / np.linalg.norm(v)
    ssum = 0.0
    for b in bases:
        p = np.abs(b.conj().T @ v) ** 2
        ssum += float(np.sum((p - 1.0 / D) ** 2))
    return 1.0 - ssum / (1.0 - 1.0 / D)


def ascend_product_seeded(room: Room, v0: np.ndarray,
                          shape: tuple[int, int] = (2, 3),
                          iters: int = 400) -> tuple[np.ndarray, float]:
    """Product-manifold ascent with a caller-supplied start (so the start
    comes from THIS module's frozen RNG, not the wall-study module's):
    each step maps v <- R(Q_v) v then snaps to the nearest product state."""
    a, b = shape

    def snap(u: np.ndarray) -> np.ndarray:
        mat = u.reshape(a, b)
        uu, _, vv = np.linalg.svd(mat)
        return np.kron(uu[:, 0], vv[0])

    v = snap(v0 / np.linalg.norm(v0))
    for _ in range(iters):
        qm = np.outer(v, v.conj()) - np.eye(room.d) / room.d
        w = room.residual_apply(qm) @ v
        if np.linalg.norm(w) < 1e-14:
            break
        v = snap(w / np.linalg.norm(w))
    return v, room.feasibility(v)


def float64_stage(room: Room, t1: list[np.ndarray]) -> dict:
    """Full ascent sweep, plateau census, representative polishing, and the
    product-constrained ceiling."""
    values, vecs = [], []
    for _ in range(RESTARTS):
        v0 = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
        v, val = room.ascend(v0, iters=600, tol=1e-15)
        values.append(val)
        vecs.append(v)
    arr = np.array(values)
    quick_best = float(arr.max())
    plateau_hits = int(np.sum(arr > quick_best - 1e-6))
    second_plateau = (float(np.max(arr[arr < quick_best - 1e-6]))
                      if np.any(arr < quick_best - 1e-6) else quick_best)

    # representatives: top 16 + 8 spread down the sorted list, long
    # re-ascent + float64 Newton polish of the stationarity system
    order = np.argsort(arr)[::-1]
    rep_idx = list(order[:16]) + [
        int(order[int(q * (RESTARTS - 1))])
        for q in (0.10, 0.25, 0.40, 0.55, 0.70, 0.80, 0.90, 1.0)]
    polished = []
    best_vec, best_val = None, -1.0
    for idx in rep_idx:
        v, val = room.ascend(vecs[idx], iters=4000, tol=0.0)
        vp, resid = newton_polish(room, v, iters=25)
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

    # product-constrained ceiling (this module's RNG, frozen draw order)
    product_best, product_vals = -1.0, []
    for _ in range(PRODUCT_RESTARTS):
        v0 = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
        _, val = ascend_product_seeded(room, v0)
        product_vals.append(val)
        product_best = max(product_best, val)
    pv = np.array(product_vals)
    product_plateau = int(np.sum(pv > product_best - 1e-6))

    # Lemma-1 vs Room cross-check (the mp objective IS the float64 game's)
    xerr = abs(lemma1_feasibility_np(t1, best_vec) - room.feasibility(best_vec))
    for _ in range(8):
        w = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
        xerr = max(xerr, abs(lemma1_feasibility_np(t1, w) - room.feasibility(w)))
    assert xerr < 1e-10, "Lemma-1 identity broken at float64"

    schmidt64 = np.linalg.svd(best_vec.reshape(2, 3), compute_uv=False) ** 2
    profile64 = [sorted(float(x) for x in np.abs(b.conj().T @ best_vec) ** 2)
                 for b in t1]
    return {
        "restarts": RESTARTS,
        "quick_best": quick_best,
        "plateau_hits_within_1e6": plateau_hits,
        "plateau_fraction": round(plateau_hits / RESTARTS, 4),
        "second_plateau_raw_ascent": second_plateau,
        "crawl_note": ("600-iteration ascents can smear below the wall "
                       "(soft Hessian modes); the raw 1e-6 census mixes "
                       "crawl with genuine lower maxima — see levels"),
        "polished_stationary_levels": [
            {"value": round(v, 12), "representatives": c} for v, c in levels],
        "top_value": best_val,
        "second_stationary_value": (round(levels[1][0], 12)
                                    if len(levels) > 1 else None),
        "product_constrained": {
            "restarts": PRODUCT_RESTARTS,
            "max": product_best,
            "plateau_hits_within_1e6": product_plateau,
            "minus_4_over_5": product_best - 0.8,
        },
        "entangled_advantage": best_val - product_best,
        "lemma1_vs_room_max_abs_err": xerr,
        "schmidt_eigs": [float(x) for x in schmidt64],
        "profile_sorted_per_basis": [[round(x, 12) for x in p]
                                     for p in profile64],
        "_best_vec": best_vec,   # stripped before JSON
    }


# ---------------------------------------------------------------------------
# mpmath stage: T1 at 60 digits, Lemma-1 feasibility, stationarity Newton
# ---------------------------------------------------------------------------

def build_t1_mp() -> list[list[list]]:
    """T1 at mp.dps digits, as 3 lists of 6 column vectors (each a list of
    6 mpc), kron-indexed exactly like build_t1_np: row j2*3 + j3."""
    one, zero = mp.mpf(1), mp.mpf(0)
    s2 = 1 / mp.sqrt(2)
    s3 = 1 / mp.sqrt(3)
    i1 = mp.mpc(0, 1)
    w = mp.expjpi(mp.mpf(2) / 3)          # ω = e^{2πi/3}
    wp = [mp.mpc(1), w, w * w]            # ω^0, ω^1, ω^2

    jz = [[one, zero], [zero, one]]
    jx = [[s2, s2], [s2, -s2]]
    y0 = [s2, i1 * s2]                    # |0_y>
    y1 = [s2, -i1 * s2]                   # |1_y>
    Jz = [[one if j == m else zero for m in range(3)] for j in range(3)]
    Jx = [[wp[(j * m) % 3] * s3 for m in range(3)] for j in range(3)]
    # rows j, columns m — exponent tables straight from Eqs. (16),(17)
    hy_exp = [[0, 0, 0], [1, 2, 0], [1, 0, 2]]
    hw_exp = [[0, 0, 0], [2, 0, 1], [2, 1, 0]]
    Hy = [[wp[hy_exp[j][m]] * s3 for m in range(3)] for j in range(3)]
    Hw = [[wp[hw_exp[j][m]] * s3 for m in range(3)] for j in range(3)]

    def kron_col(a2: list, b3col: list) -> list:
        return [a2[j2] * b3col[j3] for j2 in range(2) for j3 in range(3)]

    b0 = [kron_col([jz[0][m2], jz[1][m2]], [Jz[j][m3] for j in range(3)])
          for m2 in range(2) for m3 in range(3)]
    b1 = [kron_col([jx[0][m2], jx[1][m2]], [Jx[j][m3] for j in range(3)])
          for m2 in range(2) for m3 in range(3)]
    b2 = ([kron_col(y0, [Hy[j][m] for j in range(3)]) for m in range(3)]
          + [kron_col(y1, [Hw[j][m] for j in range(3)]) for m in range(3)])
    return [b0, b1, b2]


def _ip(col: list, v: list):
    return sum((c.conjugate() * z for c, z in zip(col, v)), mp.mpc(0))


def verify_t1_mp(bases: list[list[list]]) -> dict:
    """Orthonormality and mutual unbiasedness at 60 digits — hard gate."""
    on_err = mp.mpf(0)
    for cols in bases:
        for m in range(D):
            for mm in range(m, D):
                ip = _ip(cols[m], cols[mm])
                target = mp.mpf(1) if m == mm else mp.mpf(0)
                on_err = max(on_err, abs(ip - target))
    mu_err = mp.mpf(0)
    sixth = mp.mpf(1) / D
    for b1 in range(3):
        for b2 in range(b1 + 1, 3):
            for m in range(D):
                for mm in range(D):
                    ip = _ip(bases[b1][m], bases[b2][mm])
                    mu_err = max(mu_err, abs(ip.real ** 2 + ip.imag ** 2
                                             - sixth))
    assert on_err < mp.mpf(10) ** -54, "T1 not orthonormal at 60 digits"
    assert mu_err < mp.mpf(10) ** -54, "T1 not MU at 60 digits"
    return {"orthonormality_max_abs_err": mp.nstr(on_err, 5),
            "mutual_unbiasedness_max_abs_err": mp.nstr(mu_err, 5)}


def feasibility_mp(flat_cols: list, v: list):
    nv2 = sum((z.real ** 2 + z.imag ** 2 for z in v), mp.mpf(0))
    sixth = mp.mpf(1) / D
    ssum = mp.mpf(0)
    for col in flat_cols:
        ip = _ip(col, v)
        p = (ip.real ** 2 + ip.imag ** 2) / nv2
        ssum += (p - sixth) ** 2
    return 1 - ssum / (1 - sixth)


def stationarity_residual(flat_cols: list, x: list, v_ref: list) -> list:
    """14 real equations: A_v v − μ v (12), ||v||² − 1, Im<v_ref, v>."""
    v = [mp.mpc(x[k], x[D + k]) for k in range(D)]
    nv2 = sum((t * t for t in x), mp.mpf(0))
    sixth = mp.mpf(1) / D
    ips = [_ip(col, v) for col in flat_cols]
    ps = [ip.real ** 2 + ip.imag ** 2 for ip in ips]
    ts = [p - sixth for p in ps]
    av = [sum((ts[j] * ips[j] * flat_cols[j][k] for j in range(len(ips))),
              mp.mpc(0)) for k in range(D)]
    mu = sum((t * p for t, p in zip(ts, ps)), mp.mpf(0)) / nv2
    res = [av[k] - mu * v[k] for k in range(D)]
    gauge = sum((r.conjugate() * z for r, z in zip(v_ref, v)), mp.mpc(0)).imag
    return ([r.real for r in res] + [r.imag for r in res]
            + [nv2 - 1, gauge])


def newton_mp(flat_cols: list, v0: np.ndarray,
              max_iters: int = 40) -> tuple[list, list, list]:
    """Least-squares Newton (normal equations) on the stationarity system;
    central finite-difference Jacobian with step 1e-20.  Returns the final
    coordinate vector, the residual-norm history, and the f history."""
    v0 = v0 / np.linalg.norm(v0)
    v0 = v0 * np.exp(-1j * np.angle(v0[np.argmax(np.abs(v0))]))  # gauge fix
    x = [mp.mpf(float(v0[k].real)) for k in range(D)] + \
        [mp.mpf(float(v0[k].imag)) for k in range(D)]
    v_ref = [mp.mpc(x[k], x[D + k]) for k in range(D)]
    eps = mp.mpf(10) ** FD_EPS_EXP
    target = mp.mpf(10) ** NEWTON_TARGET_EXP
    res_hist, f_hist = [], []
    for _ in range(max_iters):
        g0 = stationarity_residual(flat_cols, x, v_ref)
        rn = mp.sqrt(sum((g * g for g in g0), mp.mpf(0)))
        res_hist.append(rn)
        f_hist.append(feasibility_mp(flat_cols,
                                     [mp.mpc(x[k], x[D + k])
                                      for k in range(D)]))
        if rn < target:
            break
        jac = mp.matrix(len(g0), 2 * D)
        for k in range(2 * D):
            xp, xm = list(x), list(x)
            xp[k] += eps
            xm[k] -= eps
            gp = stationarity_residual(flat_cols, xp, v_ref)
            gm = stationarity_residual(flat_cols, xm, v_ref)
            for r in range(len(g0)):
                jac[r, k] = (gp[r] - gm[r]) / (2 * eps)
        jt = jac.T
        rhs = -(jt * mp.matrix(g0))
        step = mp.lu_solve(jt * jac, rhs)
        x = [x[k] + step[k] for k in range(2 * D)]
    return x, res_hist, f_hist


def schmidt_mp(v: list) -> tuple:
    """Schmidt eigenvalues across C²⊗C³ via the 2×2 reduced Gram closed
    form (v assumed unit): λ± = (s ± √(s² − 4·det G))/2, s = tr G."""
    g00 = sum((v[j].real ** 2 + v[j].imag ** 2 for j in range(3)), mp.mpf(0))
    g11 = sum((v[3 + j].real ** 2 + v[3 + j].imag ** 2 for j in range(3)),
              mp.mpf(0))
    g01 = sum((v[j].conjugate() * v[3 + j] for j in range(3)), mp.mpc(0))
    det = g00 * g11 - (g01.real ** 2 + g01.imag ** 2)
    disc = mp.sqrt((g00 + g11) ** 2 - 4 * det)
    return (g00 + g11 + disc) / 2, (g00 + g11 - disc) / 2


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
# PSLQ menu (the asked bases, T1 flavor: √2, √3, √6 native; √5 bonus row)
# ---------------------------------------------------------------------------

def pslq_menu():
    one = mp.mpf(1)
    s2, s3, s5, s6 = mp.sqrt(2), mp.sqrt(3), mp.sqrt(5), mp.sqrt(6)
    return [
        # label, vector builder, x-dependent indices, maxcoeff
        ("linear[x,1,sqrt2,sqrt3,sqrt6]",
         lambda x: [x, one, s2, s3, s6], (0,), 10 ** 8),
        ("linear[x,1,sqrt2,sqrt3,sqrt5,sqrt6]",
         lambda x: [x, one, s2, s3, s5, s6], (0,), 10 ** 8),
        ("minpoly_deg2[x^2,x,1]",
         lambda x: [x * x, x, one], (0, 1), 10 ** 8),
        ("minpoly_deg3[x^3,...,1]",
         lambda x: [x ** 3, x * x, x, one], (0, 1, 2), 10 ** 6),
        ("minpoly_deg4[x^4,...,1]",
         lambda x: [x ** 4, x ** 3, x * x, x, one], (0, 1, 2, 3), 10 ** 5),
        ("quad_over_Q(sqrt6)[x^2,x,1,s*x^2,s*x,s]",
         lambda x: [x * x, x, one, s6 * x * x, s6 * x, s6],
         (0, 1, 3, 4), 10 ** 6),
        ("quad_over_Q(sqrt2)[x^2,x,1,s*x^2,s*x,s]",
         lambda x: [x * x, x, one, s2 * x * x, s2 * x, s2],
         (0, 1, 3, 4), 10 ** 6),
        ("quad_over_Q(sqrt3)[x^2,x,1,s*x^2,s*x,s]",
         lambda x: [x * x, x, one, s3 * x * x, s3 * x, s3],
         (0, 1, 3, 4), 10 ** 6),
    ]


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


LINEAR_SURDS = {"linear[x,1,sqrt2,sqrt3,sqrt6]": (2, 3, 6),
                "linear[x,1,sqrt2,sqrt3,sqrt5,sqrt6]": (2, 3, 5, 6)}


def linear_closed_form(hits: list[dict], name: str, val) -> dict | None:
    """If a validated linear-basis PSLQ hit exists for `name`, reconstruct
    the exact expression x = (a + Σ b_k√n_k)/c (gcd-reduced, positive
    denominator), plug it back at 60 digits, and return it human-readably."""
    for h in hits:
        if h["target"] != name or h["basis"] not in LINEAR_SURDS:
            continue
        surds = LINEAR_SURDS[h["basis"]]
        c = h["coefficients"]
        den, nums = c[0], [-ci for ci in c[1:]]
        if den < 0:
            den, nums = -den, [-n for n in nums]
        g = math.gcd(den, *(abs(n) for n in nums))
        den //= g
        nums = [n // g for n in nums]
        x = (nums[0] + sum(nums[1 + k] * mp.sqrt(s)
                           for k, s in enumerate(surds))) / den
        gap = abs(x - val)
        terms = [str(nums[0])] if nums[0] else []
        for k, s in enumerate(surds):
            n = nums[1 + k]
            if n:
                sign = "+" if (n > 0 and terms) else ("-" if n < 0 else "")
                terms.append(f"{sign} {abs(n)}*sqrt({s})".strip())
        expr = f"({' '.join(terms)})/{den}"
        return {"target": name, "expression": expr,
                "from_basis": h["basis"],
                "plug_back_abs_gap": mp.nstr(gap, 5),
                "verified_at_1e-50": bool(gap < mp.mpf(10) ** -50)}
    return None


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

    # --- T1 construction + verification (numpy 1e-10 gate, then Room) ----
    t1 = build_t1_np()
    t1_checks = verify_t1_np(t1)
    print("T1 verified at float64 (1e-10 gate): "
          f"orthonormality err {t1_checks['orthonormality_max_abs_err']:.2e}, "
          f"MU err {t1_checks['mutual_unbiasedness_max_abs_err']:.2e}")
    room = Room(6, t1, "d=6 after T1 (McNulty-Weigert indirect product "
                       "triple, Eq. 40)")  # Room re-verifies the chain

    # --- mp T1 (fail fast on construction) --------------------------------
    t1_mp = build_t1_mp()
    mp_checks = verify_t1_mp(t1_mp)
    flat_cols = [col for cols in t1_mp for col in cols]
    # mp ↔ np construction agreement (same column, same entry, < 1e-14)
    build_gap = max(abs(complex(t1_mp[b][m][k].real, t1_mp[b][m][k].imag)
                        - t1[b][k, m])
                    for b in range(3) for m in range(D) for k in range(D))
    assert build_gap < 1e-14, "mp and np T1 constructions disagree"
    print("T1 verified at 60 digits: "
          f"orthonormality err {mp_checks['orthonormality_max_abs_err']}, "
          f"MU err {mp_checks['mutual_unbiasedness_max_abs_err']}; "
          f"np gap {build_gap:.2e}")

    # --- float64 stage ------------------------------------------------------
    f64 = float64_stage(room, t1)
    best_vec = f64.pop("_best_vec")
    print(f"\nfloat64: quick best {f64['quick_best']:.12f} · plateau "
          f"{f64['plateau_hits_within_1e6']}/{RESTARTS} "
          f"({f64['plateau_fraction']*100:.1f}%) · polished top "
          f"{f64['top_value']:.15f}")
    print("  stationary levels: " + ", ".join(
        f"{lv['value']:.10f}(x{lv['representatives']})"
        for lv in f64["polished_stationary_levels"]))
    pc = f64["product_constrained"]
    print(f"  product-constrained max {pc['max']:.12f} "
          f"(minus 4/5: {pc['minus_4_over_5']:+.3e}; plateau "
          f"{pc['plateau_hits_within_1e6']}/{PRODUCT_RESTARTS})")

    # --- 60-digit Newton on the stationarity system -------------------------
    x, res_hist, f_hist = newton_mp(flat_cols, best_vec)
    v_mp = [mp.mpc(x[k], x[D + k]) for k in range(D)]
    nv = mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in v_mp), mp.mpf(0)))
    v_mp = [z / nv for z in v_mp]
    newton_resid = res_hist[-1]
    converged = newton_resid < mp.mpf(10) ** NEWTON_TARGET_EXP
    assert converged, "Newton did not reach the 1e-52 residual target"
    f_star = feasibility_mp(flat_cols, v_mp)
    f_prev = f_hist[-2] if len(f_hist) > 1 else f_hist[-1]
    df = abs(f_star - f_prev)
    stable_digits = (57 if df == 0 else
                     min(57, int(mp.floor(-mp.log10(df)))))
    print(f"\nNewton (dps={DPS}): {len(res_hist)} iterates · residual "
          f"{mp.nstr(newton_resid, 5)} · converged={converged}")
    print(f"f stability across final iterates: {stable_digits} digits")
    print(f"W(T1) (50 digits)   = {mp.nstr(f_star, 50)}")
    print(f"1−W(T1) (50 digits) = {mp.nstr(1 - f_star, 50)}")

    # float64 ↔ mp consistency
    v_cast = np.array([complex(z.real, z.imag) for z in v_mp])
    cast_err = abs(room.feasibility(v_cast) - float(f_star))
    assert cast_err < 1e-12, "mp maximizer disagrees with float64 room"

    # μ = Σ t_j p_j and the affine identity μ = (5/6)(1 − f)
    sixth = mp.mpf(1) / D
    ps = []
    for col in flat_cols:
        ip = _ip(col, v_mp)
        ps.append(ip.real ** 2 + ip.imag ** 2)
    mu_star = sum(((p - sixth) * p for p in ps), mp.mpf(0))
    mu_gap = abs(mu_star - mp.mpf(5) / 6 * (1 - f_star))
    assert mu_gap < mp.mpf(10) ** -48, "μ ≠ (5/6)(1−f) — identity broken"
    print(f"μ (50 digits)       = {mp.nstr(mu_star, 50)}  "
          f"[= (5/6)(1−W), gap {mp.nstr(mu_gap, 3)}]")

    # --- the headline comparisons, exact at 60 digits ------------------------
    t0_wall = (88 + 3 * mp.sqrt(6)) / 100
    walls_gap = f_star - t0_wall
    walls_equal = abs(walls_gap) < mp.mpf(10) ** -50
    ordering = ("W(T1) == W(T0)" if walls_equal else
                ("W(T1) > W(T0)" if walls_gap > 0 else "W(T1) < W(T0)"))
    print(f"\nW(T0) = (88+3√6)/100 = {mp.nstr(t0_wall, 50)}")
    print(f"W(T1) − W(T0) = {mp.nstr(walls_gap, 30)}  → {ordering}")
    print(f"walls equal: {walls_equal}")
    prod_gap_45 = pc["max"] - 0.8
    print(f"product-constrained ceiling vs 4/5: {prod_gap_45:+.3e} "
          "(aligned-product law hypothesis does NOT hold for T1 — "
          "empirical measurement, see JSON note)")

    # overlap profile at 60 digits: sorted p per basis + multiplet structure
    profiles = []
    for bi in range(3):
        pb = sorted(ps[D * bi: D * (bi + 1)])
        psum = abs(sum(pb, mp.mpf(0)) - 1)
        assert psum < mp.mpf(10) ** -50, "profile does not sum to 1"
        profiles.append(pb)
    tol_cluster = mp.mpf(10) ** -40
    structures = [cluster_mp(pb, tol_cluster) for pb in profiles]
    gaps = {}
    for i in range(3):
        for j in range(i + 1, 3):
            gaps[(i, j)] = max(abs(a - b)
                               for a, b in zip(profiles[i], profiles[j]))
    democratic = all(g < tol_cluster for g in gaps.values())
    closest = min(gaps, key=lambda k: gaps[k])
    two_share = gaps[closest] < tol_cluster
    odd_basis = ({0, 1, 2} - set(closest)).pop()
    shared_basis = closest[0]
    if democratic:
        structure_note = ("threefold democratic like T0 — every basis sees "
                          "the same sorted profile")
    elif two_share:
        structure_note = (f"two bases ({closest[0]},{closest[1]}) share one "
                          f"profile of {len(structures[shared_basis])} "
                          f"distinct values; basis {odd_basis} carries its "
                          "own structure — a 2+1 democracy breaking (T0's "
                          "threefold (a,a,b,b,c,c) symmetry is broken, as "
                          "expected from T1's lower symmetry)")
    else:
        structure_note = ("all three profiles distinct (no shared pair) — "
                          "full democracy breaking vs T0's (a,a,b,b,c,c)")
    print("\nprofile multiplicities per basis: "
          + " | ".join(str([m for _, m in st]) for st in structures))
    print("pairwise profile gaps: " + " · ".join(
        f"({i},{j}) {mp.nstr(g, 3)}" for (i, j), g in sorted(gaps.items())))
    print(f"structure: {structure_note}")

    # Schmidt eigenvalues across C²⊗C³
    lam_plus, lam_minus = schmidt_mp(v_mp)
    schmidt_sum_gap = abs(lam_plus + lam_minus - 1)
    assert schmidt_sum_gap < mp.mpf(10) ** -50
    sch64_gap = max(abs(float(lam_plus) - max(f64["schmidt_eigs"])),
                    abs(float(lam_minus) - min(f64["schmidt_eigs"])))
    print(f"Schmidt eigs: {mp.nstr(lam_plus, 50)}\n              "
          f"{mp.nstr(lam_minus, 50)}")

    # --- PSLQ hunt -----------------------------------------------------------
    menu = pslq_menu()
    # distinct profile values, deduplicated across the three bases
    prof_targets, seen = [], []
    for bi, st in enumerate(structures):
        for k, (val, _) in enumerate(st):
            if any(abs(val - s) < tol_cluster for s in seen):
                continue
            seen.append(val)
            prof_targets.append((f"profile_b{bi}_{k}", val))
    targets = ([("W", f_star), ("one_minus_W", 1 - f_star),
                ("mu", mu_star),
                ("schmidt_lambda_plus", lam_plus),
                ("schmidt_lambda_minus", lam_minus)]
               + prof_targets)
    pslq_results, hits = [], []
    for name, val in targets:
        attempts = []
        for label, vecf, xdep, mc in menu:
            res = try_pslq(label, vecf(val), xdep, mc)
            attempts.append(res)
            if res["hit"]:
                hits.append({"target": name,
                             "value_50": mp.nstr(val, 50), **res})
        pslq_results.append({"target": name, "value_50": mp.nstr(val, 50),
                             "attempts": attempts})
    wall_hit = any(h["target"] in ("W", "one_minus_W") for h in hits)

    print(f"\nPSLQ: {len(hits)} validated hit(s) across "
          f"{len(targets)} targets x {len(menu)} bases")
    for h in hits:
        print(f"  HIT {h['target']} · {h['basis']} · coeffs "
              f"{h['coefficients']} · resid {h['residual']} · "
              f"significance {h.get('significance_digits')}")
    if not hits:
        print("  no validated relation found — the T1 wall resists this menu")

    # reconstruct explicit surd expressions from the linear hits
    derived = [cf for name, val in targets
               if (cf := linear_closed_form(hits, name, val)) is not None]
    if derived:
        print("\nderived closed forms (gcd-reduced, plug-back at 1e-50):")
        for cf in derived:
            print(f"  {cf['target']} = {cf['expression']}  "
                  f"(gap {cf['plug_back_abs_gap']}, "
                  f"verified={cf['verified_at_1e-50']})")

    # --- evidence -------------------------------------------------------------
    result = {
        "schema": "invariant_systems.mub6_t1_wall_study.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seed": 16061226,
        "room": {
            "d": D, "k": 3,
            "triple": "T1 (McNulty-Weigert Eq. 40, indirect product): "
                      "{|j_z,J_z>; |j_x,J_x>; |0_y,J_y>, |1_y,J_w>}",
            "reference": "arXiv:1111.3632 Eqs. (11),(16),(17),(40); T0 and "
                         "T1 are the ONLY MU product triples in C^6 up to "
                         "equivalence",
            "third_basis": "{|0_y> x (H_y col m)} U {|1_y> x (H_w col m)} — "
                           "six product vectors, TWO different qutrit bases "
                           "(indirect product; not a direct product basis)",
        },
        "t1_verification": {
            "float64_1e-10_gate": t1_checks,
            "mp_60_digit_gate": mp_checks,
            "np_mp_construction_gap": build_gap,
            "room_verify_chain": "passed (Room re-verifies on construction)",
        },
        "float64_stage": f64,
        "mp_stage": {
            "dps": DPS,
            "newton": {
                "system": "A_v v = mu v (A_v = sum t_j P_j over the 18 T1 "
                          "vectors, t_j = p_j - 1/6) + unit norm + phase "
                          "gauge; 14 eqs, 12 unknowns; central FD Jacobian "
                          "eps 1e-20; normal equations",
                "iterates": len(res_hist),
                "residual_history": [mp.nstr(r, 5) for r in res_hist],
                "final_residual": mp.nstr(newton_resid, 5),
                "converged_below_1e-52": bool(converged),
            },
            "wall_value_50": mp.nstr(f_star, 50),
            "one_minus_wall_50": mp.nstr(1 - f_star, 50),
            "mu_50": mp.nstr(mu_star, 50),
            "mu_identity_gap": mp.nstr(mu_gap, 3),
            "value_stability_digits_across_final_iterates": stable_digits,
            "float64_consistency_abs_err": cast_err,
            "profile": {
                "multiplicities_per_basis": [[m for _, m in st]
                                             for st in structures],
                "pairwise_max_gaps": {f"{i}{j}": mp.nstr(g, 3)
                                      for (i, j), g in sorted(gaps.items())},
                "democratic_like_t0": bool(democratic),
                "structure_note": structure_note,
                "values_50_per_basis": [[mp.nstr(v, 50) for v, _ in st]
                                        for st in structures],
            },
            "schmidt": {
                "lambda_plus_50": mp.nstr(lam_plus, 50),
                "lambda_minus_50": mp.nstr(lam_minus, 50),
                "sum_minus_1": mp.nstr(schmidt_sum_gap, 3),
                "float64_gap": sch64_gap,
            },
        },
        "t0_comparison": {
            "t0_wall_exact": T0_WALL_STR,
            "t0_wall_50": mp.nstr(t0_wall, 50),
            "t1_minus_t0_50": mp.nstr(walls_gap, 50),
            "walls_equal_at_1e-50": bool(walls_equal),
            "ordering": ordering,
            "note": "the two walls are the only two product-triple rooms of "
                    "C^6 (McNulty-Weigert); they are measured here to be "
                    + ("EQUAL" if walls_equal else "DIFFERENT"),
        },
        "product_ceiling_question": {
            "t0_law": f"aligned direct product triples obey the product "
                      f"ceiling {PRODUCT_CEILING_T0} (PRODUCT_CEILING_LAW)",
            "hypothesis_status": "T1 is NOT an aligned direct product triple "
                                 "— its third basis conditions the qutrit "
                                 "basis on the qubit y-outcome, so the law's "
                                 "qubit/qutrit sum separation FAILS and the "
                                 "law does NOT directly apply; T1's qubit "
                                 "chain {z,x,y} is complete, but that alone "
                                 "does not give 4/5",
            "empirical_product_constrained_max": pc["max"],
            "minus_4_over_5": pc["minus_4_over_5"],
            "verdict": ("indistinguishable from 4/5 at sampling precision"
                        if abs(prod_gap_45) < 1e-9 else
                        ("ABOVE 4/5 — the aligned-law ceiling is exceeded"
                         if prod_gap_45 > 0 else
                         "BELOW 4/5 — T1's product vectors are more "
                         "constrained than the aligned law's ceiling")),
            "caveat": "sampled product-constrained value is a lower bound; "
                      "the comparison verdict is empirical, not a theorem",
        },
        "pslq": {
            "dps": DPS,
            "tol": f"1e{PSLQ_TOL_EXP}",
            "hit_validation": f"plug-back residual < 1e{HIT_RESID_EXP}, "
                              "coefficients within maxcoeff, x-coefficients "
                              "not all zero",
            "targets": pslq_results,
            "hits": hits,
        },
        "derived_closed_forms": derived,
        "closed_form_found": bool(wall_hit),
        "non_claims": [
            "sampled_and_polished_values_are_lower_bounds_not_the_proven_max",
            "newton_polish_certifies_a_stationary_point_not_global_optimality",
            "pslq_fits_are_high_precision_numerics_not_algebraic_proofs",
            "a_miss_on_this_menu_does_not_exclude_higher_degree_or_other_fields",
            "product_ceiling_verdict_is_empirical_the_law_hypothesis_fails_for_T1",
            "equivalence_class_caveat_results_are_for_this_T1_representative",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n",
                             encoding="utf-8")
    print(f"\nclosed_form_found: {wall_hit}")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
