#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""EXACT refutation of low-degree SOS certificates for the d=6 wall.

THE OBJECT.  W = (88+3*sqrt(6))/100 is the (exactly attained) fourth-simplex
wall of the canonical product triple T0 = {Z2(x)Z3, X2(x)Q0, Y2(x)Q1} of C^6.
In real coordinates x = (Re v, Im v) on R^12 the conjectured upper bound
max f <= W is equivalent to global nonnegativity of the even quartic form

    G(x) = (6/5) * sum_{j=1}^{18} (x^T T_j x)^2  -  ((12-3*sqrt(6))/100) |x|^4,

with T_j the real form of |w_j><w_j| - I/6 over the 18 triple columns w_j.
The round-7 scout (mub6_sos_global_scout) reported NUMERICALLY that the
first two rungs of the SOS ladder fail.  This module settles what can be
settled EXACTLY, and corrects what the exact lens revealed.

THEOREM D4 (degree-4 refutation, exact).  G is not a sum of squares of
polynomials.  Consequently no certificate G = sigma + q*(|x|^2-1) with
sigma SOS of degree <= 4 exists (reduction lemma below): the degree-4
sphere level is empty for the wall inequality.

DEGREE 6 — STATUS DECIDED BY THIS MODULE'S RUN (see the evidence JSON and
the printed verdict).  The refutation TARGET is: G*|x|^2 is not a sum of
squares of cubic forms (equivalently, by the reduction lemma, the whole
degree-6 sphere level G = sigma + q*(|x|^2-1), deg sigma <= 6, is empty).
The run either (a) lands the same exact certificate shape as degree 4 —
then the target is a THEOREM — or (b) records an OBSTRUCTION analysis:
the gauge-fixed dual value m* = min{ <M(y), Q0> : M(y) PSD, tr M(y) = 1 }
is measured to converge toward zero, in which case NO separating
functional of useful margin exists and the honest reading flips: the
scout's degree-6 "flat AP gap" verdict was an under-convergence artifact
and the degree-6 level is (numerically) FEASIBLE-or-boundary — i.e. a
degree-6 SOS certificate of the wall itself may exist.  That flip, if it
is the outcome, is the larger discovery: it re-opens degree 6 as a route
to PROVING max f <= W, and the refutation lane retreats to degree 4 only.

CERTIFICATE SHAPE (what is verified exactly when a refutation lands; no
floats trusted).  A rational vector y-hat (dyadic numerators over
2^K_BITS), one entry per monomial of degree 2d, interpreted as a
pseudo-moment functional L(x^m) = y_m:
  (1) PSD: the moment matrix M[a,b] = y_{alpha_a + alpha_b} over the
      degree-d monomials is positive definite, certified by a float
      Cholesky ORACLE L~ plus an EXACT integer residual bound:
      M - s*I = L~ L~^T + E with s dyadic rational and
      max-row-sum |E| < s, all in exact integer arithmetic, hence
      lambda_min(M) >= s - ||E||_inf > 0.
  (2) NEGATIVITY: L(target) = A + B*sqrt(3) + C*sqrt(6) with A, B, C
      exact rationals — the triple's exact coefficient field: T_j entries
      lie in (1/6)*Z[1/2][sqrt 3] (the scout's "rational" shorthand was
      wrong: 120 of 1365 quartic coefficients of sum_j (x^T T_j x)^2 are
      genuinely irrational), and the wall constant contributes sqrt 6.
      The sign is certified by exact rational interval enclosures of
      sqrt(3) and sqrt(6), their defining inequalities verified by
      integer cross-multiplication.
If target = sum p_i^2 with coefficient vectors c_i, then
0 <= sum_i c_i^T M(y) c_i = L(target) < 0 — contradiction.  The pairing
identity <y, coeffs(z^T Q z)> = <M(y), Q>_F is exact ordered-pair
combinatorics; nothing else is used.

HOMOGENEOUS-PARTS FACT.  If a form of degree 2d equals sum p_i^2 with
polynomial p_i, the top and bottom homogeneous parts of the p_i must have
identically vanishing square sums unless their degree is d; hence WLOG
every p_i is a degree-d form, and the monomial Gram frame is fully
general.

REDUCTION LEMMA (sphere level => homogeneous multiplier form).  Suppose
G = sigma + q*(|x|^2 - 1) on R^12 with sigma = sum p_i^2, deg p_i <= d,
q arbitrary.  On the unit sphere G = sigma, so for x != 0,
G(x)|x|^(2d-4) = |x|^(2d) sigma(x/|x|) = sum_i (|x|^d p_i(x/|x|))^2.
Split p_i into even and odd parts; then |x|^d p_i(x/|x|) = |x|*E_i + O_i
with E_i, O_i forms of degree d-1 and d (d odd; swap roles for d even).
Hence G|x|^(2d-4) = |x|^2 sum E_i^2 + sum O_i^2 + 2|x|*h with
h = sum E_i O_i a polynomial.  2|x|h is then a polynomial P with
P^2 = 4(sum x_i^2)h^2; if h != 0 this makes sum x_i^2 a square in the
fraction field, hence in R[x] (UFD) — contradicting the irreducibility
of sum_{i=1}^{12} x_i^2.  So h = 0, and since |x|^2 E^2 = sum_k (x_k E)^2,
G|x|^(2d-4) is a sum of squares of degree-d forms.  For d = 2 this says
the degree-4 sphere level forces G itself SOS; for d = 3 it forces
G*|x|^2 SOS — exactly the two targets above.  QED.

HOW CANDIDATES ARE FOUND (discovery narrative — none of it is trusted by
the verification):  (i) the primal alternating projections are rerun in
the full (unpinned) Gram space and the residual direction at the stall,
y = (A(Q_psd) - g)/N (N = ordered-pair counts), is extracted — by the
stall geometry it satisfies <y, g> = -gap^2 < 0 and M(y) ~>= 0; at
degree 4 the stall is genuinely flat (strong infeasibility), at degree 6
the gap decays sublinearly and the direction fades — the first hint the
two degrees differ;  (ii) the gauge-fixed dual SDP
min{ <y,g> : M(y) >= 0, tr M(y) = 1 } is solved by ADMM (consensus
splitting, rho ramp): plain dual-side alternating projections STALL by
Fejer norm-growth when the separator is weak — measured and recorded —
while ADMM optimizes through;  (iii) THE SPHERE-INTEGRATION TRICK: the
uniform-sphere moment functional L0 (moments exact rationals, moment
matrix exactly PD) is mixed in, y <- y/|<y,g>| + lambda0*L0, buying a
uniform PD margin lambda0*mu0 at exactly-known pairing cost
lambda0*(3/7 - (12-3*sqrt6)/100);  (iv) dyadic rounding at K_BITS bits,
perturbation 364*2^-(K_BITS+1) far below the margin.  A congruence
symmetrization over the 432 x U(1) triple symmetries was evaluated and
DROPPED: it preserves PSD and the pairing but cannot compress the
certificate (the group acts non-monomially), and the sphere mix already
carries the entire exactness budget.

EXACT-FIELD GUARDS.  Exact T_j vs float (~1e-16); exact g vs the scout's
float coefficients (~1e-15); and exact sphere identities
L0(sum_j (x^T T_j x)^2 * |x|^(2d-4)) = 5/14, sqrt3-part = 0,
L0(|x|^(2d)) = 1, all verified as Fraction equalities.

HONEST SCOPE.  Refutations kill certificate SHAPES at their degree; the
upper bound max f <= W itself stays open either way.  Not covered:
general PSD quadratic multipliers s1 != |x|^2, degree >= 8, X-space
lanes.  All discovery numerics are narrative; the theorems rest solely on
the exact integer/rational verifications.
"""
from __future__ import annotations

import json
import math
import time
from datetime import datetime, timezone
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

from mub6_sos_global_scout import (
    GramMap, IDX4, IDX6, MON3, MON4, MON6, ONE_MINUS_W, PAIRS2,
    build_setup, cubic_times_coord, psd_project, quad_coeffs,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "degree6-refutation-exact-2026-06-12.json")

SEED = 20260612
RNG = np.random.default_rng(SEED)
T0 = time.time()

K_BITS = 36                  # dyadic rounding precision
LAMBDA0 = Fr(13, 10)         # sphere mix at pairing -1 (cost 13/10 * 0.382)
SPHERE_PAIR = 0.3820564      # float of 3/7 - (12-3*sqrt6)/100 (exact below)
STALL4_ITERS = 1500
STALL6_ITERS = 4000
ADMM4_ITERS = 20000
ADMM6_ITERS = 220000
ADMM6_TIME_CAP = 2700.0
# certifiability needs normalized mineig > -lambda0*mu0/2 ~ -2.4e-4;
# require 4x slack before attempting the exact stage
WINDOW_TARGET = -1.2e-4

STATE: dict = {
    "schema": "invariant_systems.mub6_degree6_refutation_exact.v1",
    "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "seed": SEED,
    "stages_completed": [],
}


def _json_default(o):
    if isinstance(o, (np.floating,)):
        return float(o)
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, np.ndarray):
        return o.tolist()
    if isinstance(o, (np.bool_,)):
        return bool(o)
    if isinstance(o, Fr):
        return str(o)
    return str(o)


def save(stage: str) -> None:
    STATE["stages_completed"] = sorted(set(STATE["stages_completed"]) | {stage})
    STATE["elapsed_seconds"] = round(time.time() - T0, 1)
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(
        json.dumps(STATE, indent=2, default=_json_default) + "\n",
        encoding="utf-8")
    print(f"  [saved evidence after {stage}; t={STATE['elapsed_seconds']}s]")


# ---------------------------------------------------------------------------
# Exact field layer: Q(sqrt 3) arithmetic, the exact triple, exact sextics
# ---------------------------------------------------------------------------
# Field element = (a, b) meaning a + b*sqrt(3), a, b Fractions.

F0 = (Fr(0), Fr(0))


def fadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def fmul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def root12(k: int):
    """zeta_12^k as exact complex over Q(sqrt3): (cos, sin) pair."""
    half = Fr(1, 2)
    cos_table = {0: (Fr(1), Fr(0)), 1: (Fr(0), half), 2: (half, Fr(0)),
                 3: (Fr(0), Fr(0)), 4: (-half, Fr(0)), 5: (Fr(0), -half),
                 6: (Fr(-1), Fr(0))}

    def cosk(t):
        t %= 12
        return cos_table[t] if t <= 6 else cos_table[12 - t]

    return (cosk(k), cosk(k - 3))            # sin(pi k/6) = cos(pi (k-3)/6)


def cmulx(x, y):
    """Complex multiply; components in Q(sqrt3)."""
    (xr, xi), (yr, yi) = x, y
    m = fmul(xi, yi)
    return (fadd(fmul(xr, yr), (-m[0], -m[1])),
            fadd(fmul(xr, yi), fmul(xi, yr)))


def exact_t_forms():
    """All 18 T_j as 12x12 matrices over Q(sqrt3): T = (1/6)(aa^T + bb^T) - I/6
    with a = (Re w~, Im w~), b = (-Im w~, Re w~), w~ = sqrt6 * w; the 12
    non-standard columns of the triple, scaled by sqrt6, have entries in the
    12th roots of unity."""
    one, neg = root12(0), root12(6)
    eye, nye = root12(3), root12(9)
    x2 = [[one, one], [one, neg]]
    y2 = [[one, eye], [one, nye]]

    def w3(t):
        return root12((4 * t) % 12)

    q0 = [[w3(m * j) for j in range(3)] for m in range(3)]
    q1 = [[w3((j * j + m * j) % 3) for j in range(3)] for m in range(3)]

    forms = []
    for k in range(6):                                  # standard basis
        t = [[F0] * 12 for _ in range(12)]
        t[k][k] = (Fr(1), Fr(0))
        t[k + 6][k + 6] = (Fr(1), Fr(0))
        for i in range(12):
            t[i][i] = (t[i][i][0] - Fr(1, 6), t[i][i][1])
        forms.append(t)
    for qb, qt in ((x2, q0), (y2, q1)):
        for a in range(2):
            for m in range(3):
                col = [cmulx(qb[a][r], qt[m][j])
                       for r in range(2) for j in range(3)]
                re = [c[0] for c in col]
                im = [c[1] for c in col]
                alpha = re + im
                beta = [(-v[0], -v[1]) for v in im] + re
                t = [[F0] * 12 for _ in range(12)]
                for i in range(12):
                    for j in range(i, 12):
                        v = fadd(fmul(alpha[i], alpha[j]),
                                 fmul(beta[i], beta[j]))
                        v = (v[0] / 6, v[1] / 6)
                        t[i][j] = v
                        t[j][i] = v
                for i in range(12):
                    t[i][i] = (t[i][i][0] - Fr(1, 6), t[i][i][1])
                forms.append(t)
    return forms


def _dfact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


def exact_layer(t_float):
    """Exact data for both degrees: S4 (Q(sqrt3) quartic coefficients of
    sum_j (x^T T_j x)^2), its sextic lift S6 = S4*|x|^2, the powers-of-|x|^2
    coefficient vectors h4, h6, sphere moments y0_4, y0_6, plus guards."""
    forms = exact_t_forms()
    sqrt3 = math.sqrt(3.0)
    t_dev = 0.0
    for te, tf in zip(forms, t_float):
        for i in range(12):
            for j in range(12):
                v = float(te[i][j][0]) + float(te[i][j][1]) * sqrt3
                t_dev = max(t_dev, abs(v - tf[i, j]))
    assert t_dev < 1e-12, t_dev

    s4 = [F0] * len(MON4)
    for t in forms:
        c = [None] * 78
        for k, (i, j) in enumerate(PAIRS2):
            c[k] = t[i][i] if i == j else (2 * t[i][j][0], 2 * t[i][j][1])
        nz = [k for k in range(78) if c[k][0] != 0 or c[k][1] != 0]
        for ai in range(len(nz)):
            k1 = nz[ai]
            for bi in range(ai, len(nz)):
                k2 = nz[bi]
                m = IDX4[tuple(sorted(PAIRS2[k1] + PAIRS2[k2]))]
                p = fmul(c[k1], c[k2])
                if k1 != k2:
                    p = (2 * p[0], 2 * p[1])
                s4[m] = fadd(s4[m], p)
    s4r = [v[0] for v in s4]
    s4i = [v[1] for v in s4]

    s6r = [Fr(0)] * len(MON6)
    s6i = [Fr(0)] * len(MON6)
    for m4i, v in enumerate(s4):
        if v[0] == 0 and v[1] == 0:
            continue
        m4 = MON4[m4i]
        for i in range(12):
            k = IDX6[tuple(sorted(m4 + (i, i)))]
            s6r[k] += v[0]
            s6i[k] += v[1]

    h4 = [Fr(0)] * len(MON4)
    for i in range(12):
        for j in range(i, 12):
            h4[IDX4[tuple(sorted((i, i, j, j)))]] += 1 if i == j else 2
    h6 = [Fr(0)] * len(MON6)
    for i in range(12):
        for j in range(i, 12):
            for k in range(j, 12):
                mult = 6 if i < j < k else (1 if i == j == k else 3)
                h6[IDX6[tuple(sorted((i, i, j, j, k, k)))]] += mult

    def sphere_moments(mons, denom):
        out = [Fr(0)] * len(mons)
        for kk, m in enumerate(mons):
            e = [0] * 12
            for i in m:
                e[i] += 1
            if all(v % 2 == 0 for v in e):
                num = 1
                for v in e:
                    num *= _dfact(v - 1)
                out[kk] = Fr(num, denom)
        return out

    y0_4 = sphere_moments(MON4, 168)                 # 12*14
    y0_6 = sphere_moments(MON6, 2688)                # 12*14*16

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    assert dot(y0_4, s4r) == Fr(5, 14)
    assert dot(y0_4, s4i) == 0
    assert dot(y0_4, h4) == 1
    assert dot(y0_6, s6r) == Fr(5, 14)
    assert dot(y0_6, s6i) == 0
    assert dot(y0_6, h6) == 1
    return {"s4r": s4r, "s4i": s4i, "s6r": s6r, "s6i": s6i,
            "h4": h4, "h6": h6, "y0_4": y0_4, "y0_6": y0_6,
            "t_dev": t_dev,
            "s4_sqrt3_support": sum(1 for v in s4i if v != 0)}


# ---------------------------------------------------------------------------
# Float layer: Gram representatives, coefficient vectors, moment machinery
# ---------------------------------------------------------------------------

def build_g4(setup, gmap4):
    q40 = -ONE_MINUS_W * np.outer(quad_coeffs(np.eye(12)),
                                  quad_coeffs(np.eye(12)))
    for t in setup["t_forms"]:
        c = quad_coeffs(t)
        q40 += 1.2 * np.outer(c, c)
    return q40, gmap4.apply_mat(q40)


def build_g6(setup, gmap6):
    q60 = np.zeros((364, 364))
    c_eye = quad_coeffs(np.eye(12))
    for t in setup["t_forms"]:
        c2 = quad_coeffs(t)
        for i in range(12):
            c3 = cubic_times_coord(c2, i)
            q60 += 1.2 * np.outer(c3, c3)
    for i in range(12):
        d3 = cubic_times_coord(c_eye, i)
        q60 -= ONE_MINUS_W * np.outer(d3, d3)
    return q60, gmap6.apply_mat(q60)


def to_moment_matrix(yv, gmap):
    m = np.zeros((gmap.n, gmap.n))
    v = yv[gmap.m_idx]
    m[gmap.ia, gmap.ib] = v
    m[gmap.ib, gmap.ia] = v
    return m


def class_average(mat, gmap):
    s = np.zeros(gmap.n_target)
    np.add.at(s, gmap.m_idx, gmap.w_poly * mat[gmap.ia, gmap.ib])
    return s / gmap.row_diag


def stage_stall(gmap, g, q0, iters, label) -> tuple[np.ndarray, dict]:
    """Primal (unpinned) AP; extract the separating direction at the end:
    y = (A(Q_psd) - g)/N.  At a genuine stall <y,g> = -gap^2 and M(y) >~ 0."""
    print(f"STAGE stall[{label}] — primal AP, separating direction")
    u = gmap.vecsym(q0)
    history = []
    gap = float("nan")
    for it in range(iters + 1):
        u_aff = gmap.affine_project(u, g)
        q_psd, _ = psd_project(gmap.unvecsym(u_aff))
        u = gmap.vecsym(q_psd)
        if it % max(1, iters // 4) == 0:
            gap = float(np.linalg.norm(u_aff - u))
            history.append({"iter": it, "ap_gap_fro": gap})
            print(f"    it {it}: gap {gap:.4e}")
    y = (gmap.apply_vec(u) - g) / gmap.row_diag
    pair = float(y @ g)
    ev = np.linalg.eigvalsh(to_moment_matrix(y, gmap))
    flat = (len(history) >= 3 and
            abs(history[-1]["ap_gap_fro"] - history[-2]["ap_gap_fro"])
            < 0.02 * history[-1]["ap_gap_fro"])
    info = {"iterations": iters, "history": history, "gap_flat": bool(flat),
            "separating_direction": {
                "construction": "y = (A(Q_psd) - g)/ordered_pair_counts",
                "pairing": pair,
                "min_eig": float(ev[0]), "max_eig": float(ev[-1]),
                "normalized_min_eig": float(ev[0] / abs(pair)) if pair else None}}
    print(f"  stall[{label}]: gap {gap:.4e} flat={flat}, <y,g> = {pair:+.5f}, "
          f"mineig {ev[0]:+.3e}")
    return y, info


def stage_dual_admm(gmap, g, iters, label, time_cap=None,
                    target=None) -> tuple[np.ndarray, dict]:
    """ADMM for the gauge-fixed dual:  min <y,g>  s.t. M(y) PSD, tr M(y) = 1.
    Strictly negative optimum <=> a separating pseudo-moment functional
    exists <=> the primal SOS problem is infeasible with margin."""
    print(f"STAGE dual[{label}] — ADMM on min pairing over the "
          f"trace-normalized PSD moment cone")
    n = gmap.n
    tvec = np.zeros(gmap.n_target)
    diag_pos = np.where(gmap.ia == gmap.ib)[0]
    for p in diag_pos:
        tvec[gmap.m_idx[p]] += 1.0
    tn2 = float(np.sum(tvec * tvec / gmap.row_diag))
    rd = gmap.row_diag
    z = np.eye(n) / n
    u_dual = np.zeros((n, n))
    rho = 1.0
    y = class_average(z, gmap)
    history = []
    t_start = time.time()
    ramp_points = {int(iters * 0.2), int(iters * 0.45), int(iters * 0.7)}
    it = 0
    obj = mineig = pr = float("nan")
    for it in range(iters + 1):
        w = class_average(z - u_dual, gmap)
        y = w - (g / rd) / rho
        y -= (float(tvec @ y) - 1.0) * (tvec / rd) / tn2
        my = to_moment_matrix(y, gmap)
        z, _ = psd_project(my + u_dual)
        u_dual = u_dual + my - z
        if it in ramp_points:
            rho *= 4.0
            u_dual /= 4.0
        if it % max(1, iters // 20) == 0 or it == iters:
            obj = float(y @ g)
            pr = float(np.linalg.norm(my - z))
            mineig = float(np.linalg.eigvalsh(my)[0])
            score = mineig / abs(obj) if obj < 0 else float("-inf")
            history.append({"iter": it, "obj": obj, "primal_res": pr,
                            "min_eig": mineig, "rho": rho,
                            "normalized_min_eig": score})
            print(f"    it {it}: obj {obj:+.7f} res {pr:.2e} "
                  f"mineig {mineig:+.2e} norm-mineig {score:+.2e} rho {rho:g}")
            if target is not None and obj < 0 and score > target:
                break
        if time_cap and time.time() - t_start > time_cap:
            break
    info = {"iterations": it, "final_obj_m_star_estimate": obj,
            "final_primal_res": pr, "final_min_eig": mineig,
            "rho_final": rho, "history": history,
            "gauge": "tr M(y) = 1",
            "meaning": ("m* < 0 (strictly) <=> separating functional "
                        "exists <=> no SOS representation; m* -> 0 <=> "
                        "the SOS cone reaches the target (no refutation)")}
    return y, info


def stage_mix_round(gmap, g, y_cand, y0_exact, label):
    """Normalize to pairing -1, sphere-mix, dyadically round.  Returns
    (ynum, budget info) or (None, info) when the window is not certifiable."""
    print(f"STAGE round[{label}] — sphere mixing + dyadic rounding")
    pair = float(y_cand @ g)
    info: dict = {"candidate_pairing": pair}
    if pair >= 0:
        info["verdict"] = "candidate does not pair negative — no certificate"
        return None, info
    y_base = y_cand / abs(pair)
    y0f = np.array([float(v) for v in y0_exact])
    mu0 = float(np.linalg.eigvalsh(to_moment_matrix(y0f, gmap))[0])
    base_min = float(np.linalg.eigvalsh(to_moment_matrix(y_base, gmap))[0])
    lam = float(LAMBDA0)
    y_mix = y_base + lam * y0f
    m_mix = to_moment_matrix(y_mix, gmap)
    mu_mix = float(np.linalg.eigvalsh(m_mix)[0])
    pair_mix = float(y_mix @ g)
    # adaptive dyadic precision: perturbation n*2^-(k+1) <= mu_mix/8
    k_bits = max(K_BITS,
                 int(math.ceil(math.log2(8.0 * gmap.n / max(mu_mix, 1e-300)))))
    pert = gmap.n * 2.0 ** (-(k_bits + 1))
    info.update({"sphere_min_eig": mu0, "base_min_eig_at_pairing_-1": base_min,
                 "lambda0": str(LAMBDA0), "mixed_min_eig": mu_mix,
                 "mixed_pairing": pair_mix, "k_bits": k_bits,
                 "rounding_perturbation_2norm_bound": pert})
    print(f"  [{label}] mu0 {mu0:.3e}, base mineig {base_min:+.3e}, mixed "
          f"mineig {mu_mix:.3e}, mixed pairing {pair_mix:+.5f}, pert {pert:.1e}")
    if not (pair_mix < -1e-3 and mu_mix > 4.0 * pert):
        info["verdict"] = ("window not certifiable: mixed candidate lacks "
                           "PSD margin or negative pairing")
        return None, info, k_bits
    scale = 1 << k_bits
    ynum = [int(round(v * scale)) for v in y_mix]
    info["verdict"] = "rounded candidate emitted"
    return ynum, info, k_bits


# ---------------------------------------------------------------------------
# Exact verification
# ---------------------------------------------------------------------------

def exact_psd_certificate(ynum, gmap, mu_est, label, k_bits) -> dict:
    """lambda_min(M) >= s - ||E||_inf > 0 via float-Cholesky oracle + exact
    integer residual.  M = Mint / 2^k_bits."""
    print(f"STAGE psd[{label}] — exact positive-definiteness certificate")
    n = gmap.n
    scale = 1 << k_bits
    yarr = np.array(ynum, dtype=np.float64) / scale
    m_float = to_moment_matrix(yarr, gmap)
    midx_mat = np.zeros((n, n), dtype=np.int64)
    midx_mat[gmap.ia, gmap.ib] = gmap.m_idx
    midx_mat[gmap.ib, gmap.ia] = gmap.m_idx
    mint = [[int(ynum[midx_mat[i, j]]) for j in range(n)] for i in range(n)]

    s_num = None
    chol = None
    for frac in (0.5, 0.25, 0.125, 0.0625):
        cand = int(mu_est * frac * scale)
        if cand <= 0:
            continue
        try:
            chol = np.linalg.cholesky(m_float - (cand / scale) * np.eye(n))
            s_num = cand
            break
        except np.linalg.LinAlgError:
            continue
    assert s_num is not None, "no dyadic shift admitted a float Cholesky"
    s_rat = Fr(s_num, scale)

    lmax = float(np.max(np.abs(chol)))
    chol = np.where(np.abs(chol) < 1e-13 * lmax, 0.0, chol)
    b_bits = k_bits
    for v in chol[np.nonzero(chol)]:
        b_bits = max(b_bits, Fr(float(v)).denominator.bit_length() - 1)
    lint = [[int(Fr(float(chol[i, j])) * (1 << b_bits))
             for j in range(i + 1)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1):
            assert Fr(lint[i][j], 1 << b_bits) == Fr(float(chol[i, j]))

    print(f"    integer residual bound (B = {b_bits} bits) ...")
    shift = 2 * b_bits - k_bits
    assert shift >= 0
    t_start = time.time()
    max_row_sum = 0
    for i in range(n):
        row_sum = 0
        for j in range(n):
            t = min(i, j) + 1
            gg = sum(a * b for a, b in zip(lint[i][:t], lint[j][:t]))
            e = (mint[i][j] << shift) - gg
            if i == j:
                e -= s_num << shift
            row_sum += abs(e)
        max_row_sum = max(max_row_sum, row_sum)
    bound = Fr(max_row_sum, 1 << (2 * b_bits))
    mu_lb = s_rat - bound
    ok = mu_lb > 0
    print(f"    s = {float(s_rat):.4e}, ||E||_inf = {float(bound):.3e}, "
          f"mu_lb = {float(mu_lb):.4e} ({time.time() - t_start:.0f}s) "
          f"PSD certified: {ok}")
    assert ok, "exact PSD certificate failed"
    return {"s": str(s_rat), "residual_inf_norm_float": float(bound),
            "mu_min_lower_bound": str(mu_lb),
            "mu_min_lower_bound_float": float(mu_lb),
            "cholesky_oracle_bits": b_bits,
            "statement": ("M(y_hat) - s*I = L L^T + E exactly, "
                          "max-row-sum |E| < s, hence lambda_min(M) >= "
                          "s - ||E||_inf > 0; integer arithmetic only")}


def exact_negativity(ynum, sr, si, h, label, k_bits) -> dict:
    """L(target) = A + B*sqrt3 + C*sqrt6 < 0, exact (rational intervals)."""
    print(f"STAGE neg[{label}] — exact negativity of the pairing")
    scale = 1 << k_bits
    yfr = [Fr(v, scale) for v in ynum]
    dot_sr = sum(a * b for a, b in zip(yfr, sr))
    dot_si = sum(a * b for a, b in zip(yfr, si))
    dot_h = sum(a * b for a, b in zip(yfr, h))
    a_rat = Fr(6, 5) * dot_sr - Fr(12, 100) * dot_h
    b_3 = Fr(6, 5) * dot_si
    c_6 = Fr(3, 100) * dot_h

    lo3, hi3 = Fr(265, 153), Fr(1351, 780)
    assert lo3 * lo3 < 3 < hi3 * hi3
    lo6, hi6 = Fr(2158, 881), Fr(4801, 1960)
    assert lo6 * lo6 < 6 < hi6 * hi6

    def up(c, lo, hi):
        return c * (hi if c > 0 else lo)

    def dn(c, lo, hi):
        return c * (lo if c > 0 else hi)

    val_hi = a_rat + up(b_3, lo3, hi3) + up(c_6, lo6, hi6)
    val_lo = a_rat + dn(b_3, lo3, hi3) + dn(c_6, lo6, hi6)
    ok = val_hi < 0
    print(f"    L = A + B*sqrt3 + C*sqrt6: A={float(a_rat):+.6f} "
          f"B={float(b_3):+.6f} C={float(c_6):+.6f}")
    print(f"    exact enclosure [{float(val_lo):.6f}, {float(val_hi):.6f}] "
          f"NEGATIVE: {ok}")
    assert ok, "exact negativity failed"
    assert c_6 >= 0
    return {"A_rational": str(a_rat), "B_sqrt3": str(b_3), "C_sqrt6": str(c_6),
            "L_of_|x|^2d": str(dot_h),
            "enclosure": [str(val_lo), str(val_hi)],
            "enclosure_float": [float(val_lo), float(val_hi)],
            "sqrt_enclosures": {"sqrt3": [str(lo3), str(hi3)],
                                "sqrt6": [str(lo6), str(hi6)],
                                "verified": "integer cross-multiplication"},
            "statement": "L(target) < 0 exactly"}


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    print("SETUP — triple, coefficient vectors, exact field layer")
    setup = build_setup()
    gmap4 = GramMap(PAIRS2, IDX4, 1365)
    gmap6 = GramMap(MON3, IDX6, 12376)
    q40, g4 = build_g4(setup, gmap4)
    q60, g6 = build_g6(setup, gmap6)
    exact = exact_layer(setup["t_forms"])
    sqrt3, sqrt6 = math.sqrt(3.0), math.sqrt(6.0)

    def exact_float(sr, si, h):
        return (1.2 * (np.array([float(v) for v in sr])
                       + sqrt3 * np.array([float(v) for v in si]))
                - (0.12 - 0.03 * sqrt6) * np.array([float(v) for v in h]))

    g4_dev = float(np.max(np.abs(exact_float(exact["s4r"], exact["s4i"],
                                             exact["h4"]) - g4)))
    g6_dev = float(np.max(np.abs(exact_float(exact["s6r"], exact["s6i"],
                                             exact["h6"]) - g6)))
    assert g4_dev < 1e-9 and g6_dev < 1e-9, (g4_dev, g6_dev)
    STATE["setup"] = {
        "exact_T_vs_float_max_dev": exact["t_dev"],
        "exact_g4_vs_float_max_dev": g4_dev,
        "exact_g6_vs_float_max_dev": g6_dev,
        "s4_sqrt3_nonzero_coefficients": exact["s4_sqrt3_support"],
        "field_note": ("sum_j (x^T T_j x)^2 has 120 genuinely irrational "
                       "(sqrt3) quartic coefficients — the scout's "
                       "'rational' shorthand corrected; pairings live in "
                       "Q(sqrt3, sqrt6) and are sign-certified by exact "
                       "rational interval enclosures"),
        "sphere_guards_exact": ["L0(S * |x|^(2d-4)) == 5/14 at both degrees",
                                "sqrt3 parts == 0", "L0(|x|^2d) == 1"],
        "sphere_pairing_exact": "L0(target) = 3/7 - (12-3*sqrt6)/100 > 0",
    }
    save("setup")

    # ---------------- degree 4 ----------------
    d4: dict = {}
    y_st4, d4["stall"] = stage_stall(gmap4, g4, q40, STALL4_ITERS, "deg4")
    y4, d4["dual_admm"] = stage_dual_admm(gmap4, g4, ADMM4_ITERS, "deg4",
                                          target=WINDOW_TARGET)
    ynum4, d4["round"], kb4 = stage_mix_round(gmap4, g4, y4,
                                              exact["y0_4"], "deg4")
    STATE["degree4"] = d4
    save("deg4-numeric")
    if ynum4 is not None:
        d4["exact_psd"] = exact_psd_certificate(
            ynum4, gmap4, d4["round"]["mixed_min_eig"], "deg4", kb4)
        d4["exact_negativity"] = exact_negativity(
            ynum4, exact["s4r"], exact["s4i"], exact["h4"], "deg4", kb4)
        d4["certificate"] = {"format": "y_hat = numerators/2^k over MON4",
                             "k_bits": kb4, "numerators": ynum4}
        d4["status"] = ("THEOREM: G is not SOS — no degree-4 certificate "
                        "(multiplier or sphere form)")
    else:
        d4["status"] = "OBSTRUCTION at degree 4 (unexpected — see round info)"
    save("deg4")

    # ---------------- degree 6 ----------------
    d6: dict = {}
    y_st6, d6["stall"] = stage_stall(gmap6, g6, q60, STALL6_ITERS, "deg6")
    y6, d6["dual_admm"] = stage_dual_admm(gmap6, g6, ADMM6_ITERS, "deg6",
                                          time_cap=ADMM6_TIME_CAP,
                                          target=WINDOW_TARGET)
    ynum6, d6["round"], kb6 = stage_mix_round(gmap6, g6, y6,
                                              exact["y0_6"], "deg6")
    STATE["degree6"] = d6
    save("deg6-numeric")
    if ynum6 is not None:
        d6["exact_psd"] = exact_psd_certificate(
            ynum6, gmap6, d6["round"]["mixed_min_eig"], "deg6", kb6)
        d6["exact_negativity"] = exact_negativity(
            ynum6, exact["s6r"], exact["s6i"], exact["h6"], "deg6", kb6)
        d6["certificate"] = {"format": "y_hat = numerators/2^k over MON6",
                             "k_bits": kb6, "numerators": ynum6}
        d6["status"] = ("THEOREM: G*|x|^2 is not SOS — no degree-6 "
                        "certificate (multiplier or sphere form)")
    else:
        d6["status"] = "OBSTRUCTION — see obstruction_analysis"
        d6["obstruction_analysis"] = {
            "finding": (
                "the gauge-fixed dual value m* = min{<y,g6> : M(y) PSD, "
                "tr M(y)=1} does not stabilize at a usefully negative "
                "level within budget (trajectory in dual_admm.history), "
                "while the degree-4 control converges decisively negative "
                "under the identical engine"),
            "interpretation": (
                "a separating pseudo-moment functional for degree 6 either "
                "does not exist (m* = 0: G*|x|^2 lies in the CLOSED SOS "
                "cone, i.e. the scout's round-7 'flat AP gap' was an "
                "under-convergence artifact and the degree-6 level is "
                "FEASIBLE — re-opening degree 6 as a route to PROVING the "
                "wall) or exists only with margin below this engine's "
                "resolution; either way the planned exact refutation "
                "cannot be rounded at this scale"),
            "boundedness_note": (
                "tr(Q M0_sphere) = L0(g6) = 3/7-(12-3*sqrt6)/100 for every "
                "feasible Gram Q, and M0_sphere is exactly PD, so the "
                "primal feasible set is BOUNDED and the SOS image closed: "
                "weak infeasibility cannot hide here — m* = 0 genuinely "
                "implies a degree-6 SOS representation exists"),
            "next_moves": [
                "push the kernel-pinned primal solve (FISTA/ADMM) to "
                "high precision and attempt Gram extraction + exact "
                "rounding over Q(sqrt2,sqrt3) — a degree-6 SOS would "
                "PROVE max f <= W and close the wall conjecture",
                "if a tiny-margin separator is suspected instead, rerun "
                "this engine with longer budget / higher rho ladder",
            ],
        }
    save("deg6")

    STATE["non_claims"] = [
        "this_module_refutes_low_degree_certificates_only_the_upper_bound_was_subsequently_proven_at_level_2_see_mub6_global_wall_exact_certificate_and_verify_global_certificate",
        "general_PSD_quadratic_multipliers_s1_other_than_powers_of_x2_not_covered",
        "degree_8_and_X_space_lanes_unaffected",
        "discovery_numerics_are_narrative_only_the_exact_integer_rational_checks_carry_theorems",
    ]
    STATE["verdict"] = {"degree4": STATE["degree4"]["status"],
                        "degree6": STATE["degree6"]["status"]}
    save("summary")
    print("\nDONE —", STATE["verdict"])
    print("evidence at", EVIDENCE_PATH.relative_to(REPO_ROOT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
