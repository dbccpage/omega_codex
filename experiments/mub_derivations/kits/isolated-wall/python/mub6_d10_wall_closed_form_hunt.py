#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Closed-form hunt for the d=10 wall (k=3 product triple) — round 3 move.

The d=10 room of the projector-polytope game: after the product triple
{Z2⊗Z5, X2⊗Q0, Y2⊗Q1} (CHAINS[10] — the componentwise product of the
qubit chain {Z, X, Y} and the 5-chain prefix), the fourth-simplex
feasibility f(v) = ||P_res Q_v||² / ||Q_v||² maxes out strictly below 1:
the second composite wall.  The wall study sampled max f ≈ 0.977554312
(defect ≈ 0.022445688); an earlier round reported 0.977553875.  This
module hunts the wall's closed form with the ladder that cracked d=6
(W₆ = (88+3√6)/100):

  1. float64 — frozen-seed fixed-point ascent (1024 restarts), then long
     re-ascents + float64 stationarity Newton polish of representatives
     down the value histogram.  The d=10 basin has a soft Hessian mode
     (stationarity-Jacobian σ_min ≈ 4e-3), so 600-iteration ascents smear
     ~1e-5 BELOW the true wall: most of the wall study's "second plateau"
     is crawl, not separate maxima.  Polish before believing plateaus.
  2. mpmath dps=60 — the three bases rebuilt at 60 digits (Z₂⊗Z₅
     standard; X₂⊗Q₀ with Q₀ = ω^{jm}/√5 the 5th-root DFT; Y₂⊗Q₁ with
     Q₁ = ω^{j²+jm}/√5; X = [[1,1],[1,−1]]/√2, Y = [[1,1],[i,−i]]/√2
     columns) and VERIFIED (orthonormality + mutual unbiasedness to
     < 1e-54) before use.  Lemma-1 feasibility
         f(v) = 1 − Σ_{i,j} (p_j^{(i)} − 1/10)² / (1 − 1/10)
     over the 30 basis vectors (cross-checked against the wall-study
     Room residual projector at float64).  Newton on the stationarity
     system A_v v = μ v with A_v = Σ_j t_j P_j, t_j = p_j − 1/10, in 20
     real coordinates + unit-norm + phase-gauge constraints, central
     finite-difference Jacobian (eps 1e-20), least squares via normal
     equations, residual target < 1e-52.  The d=6 lesson: at a quadratic
     maximum the COORDINATES carry only half the value's digits — PSLQ
     on raw ascent output is garbage; Newton on stationarity first.
  3. PSLQ (mp.dps=60, mpmath.pslq) on the wall W, 1−W, μ = Σ t_j p_j,
     both Schmidt eigenvalues across C²⊗C⁵, and every distinct
     overlap-profile value, against: linear bases [x,1,√2], [x,1,√5],
     [x,1,√10], [x,1,√2,√5,√10]; minimal polynomials over Q of degree 2
     (maxcoeff 1e8), 3 (1e6), 4 (1e5); 6-term quadratics over Q(√2),
     Q(√5), Q(√10) (e.g. [x²,x,1,√5x²,√5x,√5]); the d=6-style
     small-integer quadratic ([x²,x,1], maxcoeff 1e7); plus a bonus
     degree-6/degree-8 minimal-polynomial probe on the wall value alone.

Every PSLQ return is validated by plugging back at 60 digits (residual
< 1e-38, coefficients within the maxcoeff cap, x-dependent coefficients
not all zero) before it counts as a hit, with a significance estimate
(digits explained minus coefficient digits).  closed_form_found records
the verdict for the wall value itself, honestly, either way.

Evidence JSON; frozen seeds; sampled values remain lower bounds on the
true maximum; PSLQ fits — if any — are high-precision numerics, not
algebraic proofs (the certificate lanes own those).
"""
from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import CHAINS, verify_chain
from mub6_projector_polytope_wall_study import Room
from mub6_symmetry_orbit_study import newton_polish

try:
    from mpmath import mp, pslq
    HAVE_MPMATH = True
except ImportError:  # pragma: no cover — run under the nix sympy shell
    HAVE_MPMATH = False

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "d10-wall-closed-form-hunt-2026-06-11.json")

RNG = np.random.default_rng(10061126)  # frozen seed — replayable

D = 10
RESTARTS = 1024
DPS = 60
FD_EPS_EXP = -20          # central finite-difference step 1e-20
NEWTON_TARGET_EXP = -52   # stationarity residual target (< the asked 1e-50)
PSLQ_TOL_EXP = -44        # PSLQ tolerance (coords are good to ~1e-50)
HIT_RESID_EXP = -38       # plug-back validation threshold

PRIOR = {
    "wall_study_sampled_max": 0.977554312,
    "earlier_round_sampled_max": 0.977553875,
    "note": ("both prior figures are ascent values smeared below the true "
             "stationary value by the soft Hessian mode; this module's "
             "polished value supersedes them as the sampled wall"),
}


# ---------------------------------------------------------------------------
# float64 stage
# ---------------------------------------------------------------------------

def lemma1_feasibility_np(bases: list[np.ndarray], v: np.ndarray) -> float:
    """Lemma 1 (PRODUCT_CEILING_LAW.md): f = 1 − Σ(p − 1/d)²/(1 − 1/d)."""
    v = v / np.linalg.norm(v)
    ssum = 0.0
    for b in bases:
        p = np.abs(b.conj().T @ v) ** 2
        ssum += float(np.sum((p - 1.0 / D) ** 2))
    return 1.0 - ssum / (1.0 - 1.0 / D)


def float64_stage(room: Room) -> dict:
    """Many-restart ascent, plateau census, representative polishing."""
    values, vecs = [], []
    for _ in range(RESTARTS):
        v0 = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
        v, val = room.ascend(v0, iters=600, tol=1e-15)
        values.append(val)
        vecs.append(v)
    arr = np.array(values)
    quick_best = float(arr.max())
    plateau_hits = int(np.sum(arr > quick_best - 1e-6))

    # representatives: top 16 + 8 spread down the sorted list, each given a
    # long re-ascent and a float64 Newton polish of the stationarity system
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
    # cluster the polished values into distinct stationary levels
    levels: list[list[float]] = []
    for fp, _ in sorted(polished, reverse=True):
        if not levels or levels[-1][0] - fp > 1e-9:
            levels.append([fp, 1])
        else:
            levels[-1][1] += 1
            levels[-1][0] = max(levels[-1][0], fp)

    assert best_vec is not None and best_val >= quick_best - 1e-9
    # Lemma-1 vs Room residual-projector cross-check (the mp objective is
    # the same functional as the float64 game's)
    xerr = abs(lemma1_feasibility_np(CHAINS[D], best_vec)
               - room.feasibility(best_vec))
    for _ in range(8):
        w = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
        xerr = max(xerr, abs(lemma1_feasibility_np(CHAINS[D], w)
                             - room.feasibility(w)))
    assert xerr < 1e-10, "Lemma-1 identity broken at float64"

    schmidt64 = np.linalg.svd(best_vec.reshape(2, 5), compute_uv=False) ** 2
    profile64 = [sorted(float(x) for x in np.abs(b.conj().T @ best_vec) ** 2)
                 for b in CHAINS[D]]
    return {
        "restarts": RESTARTS,
        "quick_best": quick_best,
        "plateau_hits_within_1e6": plateau_hits,
        "plateau_fraction": round(plateau_hits / RESTARTS, 4),
        "crawl_note": ("600-iteration ascents smear ~1e-5 below the wall "
                       "(soft Hessian mode); plateau census at 1e-6 mixes "
                       "crawl with genuine lower maxima — see levels"),
        "polished_stationary_levels": [
            {"value": round(v, 12), "representatives": c} for v, c in levels],
        "top_value": best_val,
        "second_stationary_value": (round(levels[1][0], 12)
                                    if len(levels) > 1 else None),
        "lemma1_vs_room_max_abs_err": xerr,
        "schmidt_eigs": [float(x) for x in schmidt64],
        "profile_sorted_per_basis": [[round(x, 12) for x in p]
                                     for p in profile64],
        "_best_vec": best_vec,   # stripped before JSON
    }


# ---------------------------------------------------------------------------
# mpmath stage: bases, Lemma-1 feasibility, stationarity Newton
# ---------------------------------------------------------------------------

def build_bases_mp() -> list[list[list]]:
    """The d=10 triple at mp.dps digits, as 3 lists of 10 column vectors
    (each a list of 10 mpc), kron-indexed exactly like CHAINS[10]:
    row j2*5+j5, column m2*5+m5."""
    one, zero = mp.mpf(1), mp.mpf(0)
    s2 = 1 / mp.sqrt(2)
    s5 = 1 / mp.sqrt(5)
    i1 = mp.mpc(0, 1)
    z2 = [[one, zero], [zero, one]]
    x2 = [[s2, s2], [s2, -s2]]
    y2 = [[s2, s2], [i1 * s2, -i1 * s2]]
    z5 = [[one if j == m else zero for m in range(5)] for j in range(5)]

    def quad_basis(a: int) -> list[list]:
        return [[mp.expjpi(mp.mpf(2 * ((a * j * j + m * j) % 5)) / 5) * s5
                 for m in range(5)] for j in range(5)]

    q0, q1 = quad_basis(0), quad_basis(1)
    bases = []
    for b2, b5 in ((z2, z5), (x2, q0), (y2, q1)):
        cols = []
        for m2 in range(2):
            for m5 in range(5):
                cols.append([b2[j2][m2] * b5[j5][m5]
                             for j2 in range(2) for j5 in range(5)])
        bases.append(cols)
    return bases


def _ip(col: list, v: list):
    return sum((c.conjugate() * z for c, z in zip(col, v)), mp.mpc(0))


def verify_bases_mp(bases: list[list[list]]) -> dict:
    """Orthonormality and mutual unbiasedness at 60 digits — hard gate."""
    on_err = mp.mpf(0)
    for cols in bases:
        for m in range(D):
            for mm in range(m, D):
                ip = _ip(cols[m], cols[mm])
                target = mp.mpf(1) if m == mm else mp.mpf(0)
                on_err = max(on_err, abs(ip - target))
    mu_err = mp.mpf(0)
    tenth = mp.mpf(1) / D
    for b1 in range(3):
        for b2 in range(b1 + 1, 3):
            for m in range(D):
                for mm in range(D):
                    ip = _ip(bases[b1][m], bases[b2][mm])
                    mu_err = max(mu_err, abs(ip.real ** 2 + ip.imag ** 2
                                             - tenth))
    assert on_err < mp.mpf(10) ** -54, "bases not orthonormal at 60 digits"
    assert mu_err < mp.mpf(10) ** -54, "triple not MU at 60 digits"
    return {"orthonormality_max_abs_err": mp.nstr(on_err, 5),
            "mutual_unbiasedness_max_abs_err": mp.nstr(mu_err, 5)}


def feasibility_mp(flat_cols: list, v: list):
    nv2 = sum((z.real ** 2 + z.imag ** 2 for z in v), mp.mpf(0))
    tenth = mp.mpf(1) / D
    ssum = mp.mpf(0)
    for col in flat_cols:
        ip = _ip(col, v)
        p = (ip.real ** 2 + ip.imag ** 2) / nv2
        ssum += (p - tenth) ** 2
    return 1 - ssum / (1 - tenth)


def stationarity_residual(flat_cols: list, x: list, v_ref: list) -> list:
    """22 real equations: A_v v − μ v (20), ||v||² − 1, Im<v_ref, v>."""
    v = [mp.mpc(x[k], x[D + k]) for k in range(D)]
    nv2 = sum((t * t for t in x), mp.mpf(0))
    tenth = mp.mpf(1) / D
    ips = [_ip(col, v) for col in flat_cols]
    ps = [ip.real ** 2 + ip.imag ** 2 for ip in ips]
    ts = [p - tenth for p in ps]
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
    """Schmidt eigenvalues across C²⊗C⁵ via the 2×2 reduced Gram closed
    form (v assumed unit): λ± = (1 ± √(1 − 4·det G))/2."""
    g00 = sum((v[j].real ** 2 + v[j].imag ** 2 for j in range(5)), mp.mpf(0))
    g11 = sum((v[5 + j].real ** 2 + v[5 + j].imag ** 2 for j in range(5)),
              mp.mpf(0))
    g01 = sum((v[j].conjugate() * v[5 + j] for j in range(5)), mp.mpc(0))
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
# PSLQ menu
# ---------------------------------------------------------------------------

def pslq_menu():
    one = mp.mpf(1)
    s2, s5, s10 = mp.sqrt(2), mp.sqrt(5), mp.sqrt(10)
    return [
        # label, vector builder, x-dependent indices, maxcoeff
        ("linear[x,1,sqrt2,sqrt5,sqrt10]",
         lambda x: [x, one, s2, s5, s10], (0,), 10 ** 8),
        ("linear[x,1,sqrt5]", lambda x: [x, one, s5], (0,), 10 ** 8),
        ("linear[x,1,sqrt2]", lambda x: [x, one, s2], (0,), 10 ** 8),
        ("linear[x,1,sqrt10]", lambda x: [x, one, s10], (0,), 10 ** 8),
        ("minpoly_deg2[x^2,x,1]",
         lambda x: [x * x, x, one], (0, 1), 10 ** 8),
        ("minpoly_deg3[x^3,...,1]",
         lambda x: [x ** 3, x * x, x, one], (0, 1, 2), 10 ** 6),
        ("minpoly_deg4[x^4,...,1]",
         lambda x: [x ** 4, x ** 3, x * x, x, one], (0, 1, 2, 3), 10 ** 5),
        ("quad_over_Q(sqrt2)[x^2,x,1,s*x^2,s*x,s]",
         lambda x: [x * x, x, one, s2 * x * x, s2 * x, s2],
         (0, 1, 3, 4), 10 ** 6),
        ("quad_over_Q(sqrt5)[x^2,x,1,s*x^2,s*x,s]",
         lambda x: [x * x, x, one, s5 * x * x, s5 * x, s5],
         (0, 1, 3, 4), 10 ** 6),
        ("quad_over_Q(sqrt10)[x^2,x,1,s*x^2,s*x,s]",
         lambda x: [x * x, x, one, s10 * x * x, s10 * x, s10],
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

    # --- mp bases first (fail fast on construction) -----------------------
    bases_mp = build_bases_mp()
    basis_checks = verify_bases_mp(bases_mp)
    flat_cols = [col for cols in bases_mp for col in cols]
    print("mp bases verified at 60 digits: "
          f"orthonormality err {basis_checks['orthonormality_max_abs_err']}, "
          f"MU err {basis_checks['mutual_unbiasedness_max_abs_err']}")

    # --- float64 stage ------------------------------------------------------
    verify_chain(D, CHAINS[D])
    room = Room(D, CHAINS[D], "d=10 after the known product triple")
    f64 = float64_stage(room)
    best_vec = f64.pop("_best_vec")
    print(f"\nfloat64: quick best {f64['quick_best']:.12f} · plateau "
          f"{f64['plateau_hits_within_1e6']}/{RESTARTS} · polished top "
          f"{f64['top_value']:.15f}")
    print("  stationary levels: " + ", ".join(
        f"{lv['value']:.10f}(x{lv['representatives']})"
        for lv in f64["polished_stationary_levels"]))

    # --- 60-digit Newton on the stationarity system -------------------------
    x, res_hist, f_hist = newton_mp(flat_cols, best_vec)
    v_mp = [mp.mpc(x[k], x[D + k]) for k in range(D)]
    nv = mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in v_mp), mp.mpf(0)))
    v_mp = [z / nv for z in v_mp]
    newton_resid = res_hist[-1]
    converged = newton_resid < mp.mpf(10) ** NEWTON_TARGET_EXP
    f_star = feasibility_mp(flat_cols, v_mp)
    f_prev = f_hist[-2] if len(f_hist) > 1 else f_hist[-1]
    df = abs(f_star - f_prev)
    stable_digits = (57 if df == 0 else
                     min(57, int(mp.floor(-mp.log10(df)))))
    print(f"\nNewton (dps={DPS}): {len(res_hist)} iterates · residual "
          f"{mp.nstr(newton_resid, 5)} · converged={converged}")
    print(f"f stability across final iterates: {stable_digits} digits")
    print(f"W (50 digits)   = {mp.nstr(f_star, 50)}")
    print(f"1−W (50 digits) = {mp.nstr(1 - f_star, 50)}")

    # float64 ↔ mp consistency
    v_cast = np.array([complex(z.real, z.imag) for z in v_mp])
    cast_err = abs(room.feasibility(v_cast) - float(f_star))
    assert cast_err < 1e-12, "mp maximizer disagrees with float64 room"

    # μ = Σ t_j p_j and the affine identity μ = (9/10)(1 − f)
    tenth = mp.mpf(1) / D
    ps = []
    for col in flat_cols:
        ip = _ip(col, v_mp)
        ps.append(ip.real ** 2 + ip.imag ** 2)
    mu_star = sum(((p - tenth) * p for p in ps), mp.mpf(0))
    mu_gap = abs(mu_star - mp.mpf(9) / 10 * (1 - f_star))
    assert mu_gap < mp.mpf(10) ** -48, "μ ≠ (9/10)(1−f) — identity broken"
    print(f"μ (50 digits)   = {mp.nstr(mu_star, 50)}  "
          f"[= (9/10)(1−W), gap {mp.nstr(mu_gap, 3)}]")

    # overlap profile at 60 digits: sorted p per basis + multiplet structure
    profiles = []
    for bi in range(3):
        pb = sorted(ps[10 * bi: 10 * (bi + 1)])
        psum = abs(sum(pb, mp.mpf(0)) - 1)
        assert psum < mp.mpf(10) ** -50, "profile does not sum to 1"
        profiles.append(pb)
    tol_cluster = mp.mpf(10) ** -40
    structures = [cluster_mp(pb, tol_cluster) for pb in profiles]
    # pairwise profile gaps: the cycler symmetry moves the "odd" basis around
    # the orbit, so which basis carries the paired structure is representative-
    # dependent — detect it, never hardcode it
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
        structure_note = "threefold democratic like d=6"
    elif two_share:
        structure_note = (f"two bases ({closest[0]},{closest[1]}) share one "
                          f"profile of {len(structures[shared_basis])} "
                          f"distinct values; basis {odd_basis} carries its "
                          "own paired structure — a 2+1 democracy breaking, "
                          "NOT the threefold (a,a,b,b,c,c)-style of d=6")
    else:
        structure_note = "all three profiles distinct (no shared pair)"
    print("\nprofile multiplicities per basis: "
          + " | ".join(str([m for _, m in st]) for st in structures))
    print("pairwise profile gaps: " + " · ".join(
        f"({i},{j}) {mp.nstr(g, 3)}" for (i, j), g in sorted(gaps.items())))
    print(f"structure: {structure_note}")

    # Schmidt eigenvalues across C²⊗C⁵
    lam_plus, lam_minus = schmidt_mp(v_mp)
    schmidt_sum_gap = abs(lam_plus + lam_minus - 1)
    assert schmidt_sum_gap < mp.mpf(10) ** -50
    sch64_gap = max(abs(float(lam_plus) - max(f64["schmidt_eigs"])),
                    abs(float(lam_minus) - min(f64["schmidt_eigs"])))
    print(f"Schmidt eigs: {mp.nstr(lam_plus, 50)}\n              "
          f"{mp.nstr(lam_minus, 50)}")

    # --- PSLQ hunt -----------------------------------------------------------
    menu = pslq_menu()
    targets = ([("W", f_star), ("one_minus_W", 1 - f_star),
                ("mu", mu_star),
                ("schmidt_lambda_plus", lam_plus),
                ("schmidt_lambda_minus", lam_minus)]
               + [(f"profile_shared_{i}", val)
                  for i, (val, _) in enumerate(structures[shared_basis])]
               + [(f"profile_odd_{i}", val)
                  for i, (val, _) in enumerate(structures[odd_basis])])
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

    # task item 4: the d=6-style small-integer quadratic, explicitly
    one = mp.mpf(1)
    d6_style = {}
    for name, val in (("W", f_star), ("one_minus_W", 1 - f_star)):
        res = try_pslq("d6_style_quadratic[x^2,x,1]",
                       [val * val, val, one], (0, 1), 10 ** 7)
        d6_style[name] = res
        if res["hit"]:
            hits.append({"target": name + " (d6-style)",
                         "value_50": mp.nstr(val, 50), **res})

    # bonus beyond the asked menu: high-degree minimal polynomials for the
    # wall value alone (deg 6 maxcoeff 1e4, deg 8 maxcoeff 1e3) — still
    # meaningful at 60 digits, but any hit here is to be treated with extra
    # suspicion (see significance_digits)
    bonus = {}
    for deg, mc in ((6, 10 ** 4), (8, 10 ** 3)):
        vec = [f_star ** k for k in range(deg, -1, -1)]
        res = try_pslq(f"bonus_minpoly_deg{deg}", vec, tuple(range(deg)), mc)
        bonus[f"deg{deg}"] = res
        if res["hit"]:
            hits.append({"target": "W (bonus)",
                         "value_50": mp.nstr(f_star, 50), **res})

    wall_hit = any(h["target"].startswith(("W", "one_minus_W"))
                   for h in hits)
    print(f"\nPSLQ: {len(hits)} validated hit(s) across "
          f"{len(targets)} targets x {len(menu)} bases "
          f"(+ d6-style quadratic on W, 1−W)")
    for h in hits:
        print(f"  HIT {h['target']} · {h['basis']} · coeffs "
              f"{h['coefficients']} · resid {h['residual']} · "
              f"significance {h.get('significance_digits')}")
    if not hits:
        print("  no validated relation found — the wall resists this menu")

    # --- evidence -------------------------------------------------------------
    result = {
        "schema": "invariant_systems.mub6_d10_wall_closed_form_hunt.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seed": 10061126,
        "room": {
            "d": D, "k": 3,
            "triple": "Z2(x)Z5, X2(x)Q0 (Q0 = DFT5), Y2(x)Q1",
            "chain_source": "CHAINS[10] = componentwise product of the qubit "
                            "chain {Z,X,Y} and the 5-chain prefix",
        },
        "prior_reference": PRIOR,
        "float64_stage": f64,
        "mp_stage": {
            "dps": DPS,
            "basis_verification": basis_checks,
            "newton": {
                "system": "A_v v = mu v (A_v = sum t_j P_j, t_j = p_j - 1/10)"
                          " + unit norm + phase gauge; 22 eqs, 20 unknowns;"
                          " central FD Jacobian eps 1e-20; normal equations",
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
                "democratic_like_d6": bool(democratic),
                "shared_bases": list(closest),
                "odd_basis": odd_basis,
                "structure_note": structure_note,
                "values_50_shared": [mp.nstr(v, 50)
                                     for v, _ in structures[shared_basis]],
                "values_50_odd": [mp.nstr(v, 50)
                                  for v, _ in structures[odd_basis]],
            },
            "schmidt": {
                "lambda_plus_50": mp.nstr(lam_plus, 50),
                "lambda_minus_50": mp.nstr(lam_minus, 50),
                "sum_minus_1": mp.nstr(schmidt_sum_gap, 3),
                "float64_gap": sch64_gap,
            },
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
        "bonus_high_degree_minpoly_W": bonus,
        "d6_style_quadratic_check": {
            "question": "does the wall satisfy a small-integer quadratic "
                        "([x^2,x,1], maxcoeff 1e7) like d=6's "
                        "1000x^2-1760x+769?",
            "W": d6_style["W"],
            "one_minus_W": d6_style["one_minus_W"],
            "verdict": ("YES" if (d6_style["W"]["hit"]
                                  or d6_style["one_minus_W"]["hit"])
                        else "NO — honestly reported"),
        },
        "closed_form_found": bool(wall_hit),
        "non_claims": [
            "sampled_and_polished_values_are_lower_bounds_not_the_proven_max",
            "newton_polish_certifies_a_stationary_point_not_global_optimality",
            "pslq_fits_are_high_precision_numerics_not_algebraic_proofs",
            "a_miss_on_this_menu_does_not_exclude_higher_degree_or_other_fields",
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
