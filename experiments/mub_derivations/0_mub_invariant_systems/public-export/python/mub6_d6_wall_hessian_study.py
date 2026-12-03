#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Round 3 core 3: the wall's real-tangent Hessian, done properly.

Round 1's Hessian probe was flagged WRONG (a complex QR collapsed the
real 10-dimensional tangent of CP⁵ at the maximizer to 6 dimensions).
This is the honest redo, at 60-digit precision, on BOTH exact critical
points of round 2/3:

  - v*  (the wall witness, f = W  = (88+3√6)/100), and
  - v'  (the Galois shadow,  f = W' = (88−3√6)/100).

METHOD (analytic, no finite differences): on the unit sphere of C⁶ ≅ R¹²
with the real metric ⟨h,k⟩ = Re(h†k), the tangent at v mod the phase
direction iv is 10-dimensional.  With α_j = ⟨w_j, v⟩, β_j(h) = ⟨w_j, h⟩,
p_j = |α_j|², t_j = p_j − 1/6, the covariant Hessian of
f = 1 − (6/5)Σ t_j² is

    Hess f (h,k) = −(12/5) Σ_j [ 4·Re(ᾱ_jβ_j(h))·Re(ᾱ_jβ_j(k))
                                 + t_j·( 2Re(β_j(h)* β_j(k)) − 2 p_j Re(h†k) ) ].

The basis of the tangent space is an explicit deterministic
Gram–Schmidt (no QR library), and all inputs are the EXACT closed forms
of rounds 2–3 evaluated at 60 digits — so the eigenvalues below are
solid to ~50 digits and are fitted by PSLQ against [1, √2, √3, √5, √6,
√30] and small-degree minimal polynomials.

The eigenvalue count answers two standing questions:
  - the NULLITY at v* = the local dimension of the maximizer manifold
    (how flat the wall is — the obstruction profile for SOS/interval
    certification);
  - the INDEX at v' (saddle vs local max).

Numeric module (60-digit deterministic evidence, no exact-arithmetic
claims); evidence JSON with the spectra and fits.
"""
from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from pathlib import Path

from mpmath import mp, mpf, mpc, sqrt, exp, pi, fabs, mpmathify, pslq, chop, matrix

mp.dps = 60

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "d6-wall-hessian-study-2026-06-11.json")


def build_triple_mp():
    w3 = exp(2j * pi / 3)
    z2 = [[mpf(1), mpf(0)], [mpf(0), mpf(1)]]
    x2 = [[1 / sqrt(2), 1 / sqrt(2)], [1 / sqrt(2), -1 / sqrt(2)]]
    y2 = [[1 / sqrt(2), 1 / sqrt(2)], [1j / sqrt(2), -1j / sqrt(2)]]
    z3 = [[mpf(1) if j == m else mpf(0) for m in range(3)] for j in range(3)]
    q0 = [[w3 ** (j * m) / sqrt(3) for m in range(3)] for j in range(3)]
    q1 = [[w3 ** (j * j + m * j) / sqrt(3) for m in range(3)] for j in range(3)]
    cols = []
    for b2, b3 in [(z2, z3), (x2, q0), (y2, q1)]:
        for m2 in range(2):
            for m3 in range(3):
                c2 = [b2[j][m2] for j in range(2)]
                c3 = [b3[j][m3] for j in range(3)]
                cols.append([u * w for u in c2 for w in c3])
    return cols


def witness_mp(conjugate_shadow: bool = False):
    """The exact witness (or its σ₇ shadow) at 60 digits, from closed forms."""
    from mub6_d6_wall_attainment_exact import W0, W1, W2
    from mub6_d6_w_prime_galois_shadow import sigma_cyc

    s5, s6, s30 = sqrt(5), sqrt(6), sqrt(30)
    if not conjugate_shadow:
        n_b = (13 - 2 * s30 + 3 * s5 - 2 * s6) / 40
        n_c = (7 + 2 * s6) / 20
        n_a = (13 + 2 * s30 - 3 * s5 - 2 * s6) / 40
        eig = [W0, W1, W2]
    else:
        # σ: √6 → −√6, √30 → −√30 (√5 fixed); eigenvectors σ-transported
        n_b = (13 + 2 * s30 + 3 * s5 + 2 * s6) / 40
        n_c = (7 - 2 * s6) / 20
        n_a = (13 - 2 * s30 - 3 * s5 + 2 * s6) / 40
        eig = [[sigma_cyc(x) for x in w] for w in (W0, W1, W2)]

    zeta = exp(1j * pi / 12)

    def cyc_mp(c):
        return sum((mpf(x.numerator) / mpf(x.denominator)) * zeta ** k
                   for k, x in enumerate(c.a) if x)

    ws = []
    for w in eig:
        wx = [cyc_mp(x) for x in w]
        nn = sqrt(sum((abs(z)) ** 2 for z in wx).real)
        ws.append([z / nn for z in wx])
    phases = [exp(-1j * pi / 3), exp(1j * pi / 3), mpc(1)]
    amps = [sqrt(n_b), sqrt(n_c), sqrt(n_a)]
    v = [sum(amps[k] * phases[k] * ws[k][i] for k in range(3)) for i in range(6)]
    nn = sqrt(sum(abs(z) ** 2 for z in v).real)
    return [z / nn for z in v]


def real_tangent_basis(v):
    """Deterministic Gram–Schmidt: 10 real-orthonormal tangent vectors ⊥ v, iv."""
    def rdot(x, y):
        return sum((x[i].conjugate() * y[i]).real for i in range(6))

    basis = [list(v), [1j * z for z in v]]
    out = []
    seeds = []
    for i in range(6):
        e = [mpc(0)] * 6
        e[i] = mpc(1)
        seeds.append(e)
        e2 = [mpc(0)] * 6
        e2[i] = mpc(0, 1)
        seeds.append(e2)
    for s in seeds:
        h = list(s)
        for b in basis + out:
            c = rdot(b, h)
            h = [h[i] - c * b[i] for i in range(6)]
        nn = sqrt(rdot(h, h))
        if nn > mpf(10) ** -20:
            out.append([z / nn for z in h])
        if len(out) == 10:
            break
    assert len(out) == 10
    return out


def hessian_spectrum(v, cols):
    alpha = [sum(c[i].conjugate() * v[i] for i in range(6)) for c in cols]
    p = [abs(a) ** 2 for a in alpha]
    t = [pj - mpf(1) / 6 for pj in p]
    tang = real_tangent_basis(v)
    beta = [[sum(c[i].conjugate() * h[i] for i in range(6)) for h in tang]
            for c in cols]

    H = matrix(10, 10)
    for a in range(10):
        for b in range(a, 10):
            acc = mpf(0)
            rhk = sum((tang[a][i].conjugate() * tang[b][i]).real for i in range(6))
            for j in range(18):
                da = (alpha[j].conjugate() * beta[j][a]).real
                db = (alpha[j].conjugate() * beta[j][b]).real
                hpp = ((beta[j][a].conjugate() * beta[j][b]).real - p[j] * rhk)
                acc += 4 * da * db + t[j] * 2 * hpp
            H[a, b] = H[b, a] = -(mpf(12) / 5) * acc
    ev = mp.eigsy(H, eigvals_only=True)
    return sorted([mpf(x) for x in ev])


def fit(x):
    """PSLQ against [x, 1, √2, √3, √5, √6, √30] then small minpolys."""
    basis = [mpmathify(x), mpf(1), sqrt(2), sqrt(3), sqrt(5), sqrt(6), sqrt(30)]
    rel = pslq(basis, maxcoeff=10 ** 6, maxsteps=10 ** 6)
    if rel is not None:
        return {"relation_basis": "[x,1,s2,s3,s5,s6,s30]", "coeffs": rel}
    for deg in (2, 3, 4):
        rel = pslq([mpmathify(x) ** k for k in range(deg, -1, -1)],
                   maxcoeff=10 ** 5, maxsteps=10 ** 6)
        if rel is not None:
            return {"minpoly_degree": deg, "coeffs": rel}
    return None


def main() -> int:
    cols = build_triple_mp()
    report = {}
    for label, shadow in [("v_star (W)", False), ("v_prime (W')", True)]:
        v = witness_mp(shadow)
        ev = hessian_spectrum(v, cols)
        tolz = mpf(10) ** -45
        neg = sum(1 for x in ev if x < -tolz)
        zero = sum(1 for x in ev if fabs(x) <= tolz)
        pos = sum(1 for x in ev if x > tolz)
        print(f"\n{label}: tangent Hessian spectrum (10 real dims):")
        for x in ev:
            print(f"  {chop(x, tol=mpf(10)**-50)}")
        print(f"signature: {neg} negative / {zero} zero / {pos} positive")
        fits = []
        for x in ev:
            if fabs(x) <= tolz:
                fits.append({"eigenvalue": "0", "fit": "exact zero (≤1e-45)"})
            else:
                f_ = fit(x)
                fits.append({"eigenvalue": mp.nstr(x, 30), "fit": f_})
                if f_:
                    print(f"  fit {mp.nstr(x, 15)}: {f_}")
        report[label] = {
            "spectrum_30_digits": [mp.nstr(x, 30) for x in ev],
            "signature": {"negative": neg, "zero": zero, "positive": pos},
            "fits": fits,
        }

    result = {
        "schema": "invariant_systems.mub6_d6_wall_hessian_study.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "method": ("analytic covariant Hessian on the unit sphere mod phase "
                   "(10 real tangent dims), exact closed-form witnesses "
                   "evaluated at 60 digits; deterministic Gram-Schmidt basis; "
                   "this is high-precision EVIDENCE, not exact arithmetic"),
        "round1_bug_resolution": ("the earlier probe lost 4 tangent dimensions "
                                  "to a complex QR; this redo certifies the "
                                  "true 10-dimensional signature"),
        "critical_points": report,
        "non_claims": [
            "signatures_are_60_digit_numerics_not_field_identities",
            "nullity_counts_flat_directions_at_the_point_not_global_manifold_structure",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
