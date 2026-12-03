#!/usr/bin/env python3
"""Finite-interval M4 majorant for one explicitly declared spline geometry.

AuthorityEffect: None. This bound alone is not a matrix certificate.
The premise |Psi(t)| <= log(t+2)+6 is named, not proved by this program.
"""
from __future__ import annotations

if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath
    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint
    route_direct_entrypoint(__file__)

import json
import math
from pathlib import Path
from typing import Sequence

from mpmath.ctx_iv import MPIntervalContext

iv = MPIntervalContext()
iv.dps = 30


def upper_float(value) -> float:
    """Round the exported binary float outward, never inward."""
    return math.nextafter(float(value.b), math.inf)


def sinc4(z: float) -> float:
    return 1.0 if z == 0 else (math.sin(z) / z)**4


def hatg_cos(t: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    if len(b) != len(centers) or not math.isfinite(h) or h <= 0:
        raise ValueError("matching coefficient/center dimensions and positive finite h required")
    return sum(bk * 2 * h * math.cos(t * c) * sinc4(t * h / 2) for bk, c in zip(b, centers))


def phi_val(t: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    return hatg_cos(t, b, centers, h)**2


def max_f_deriv_sampled(b, centers, h, T0, order=4, n=40000) -> float:
    """Optional finite-difference diagnostic; endpoints are omitted, so not a bound."""
    import numpy as np
    from src.archimedean import psi_density
    if type(order) is not int or order < 1 or type(n) is not int or n <= 2 * max(order * 4, 20):
        raise ValueError("positive derivative order and a nonempty interior sample grid required")
    if not math.isfinite(T0) or T0 <= 0:
        raise ValueError("T0 must be positive and finite")
    ts = np.linspace(0, T0, n)
    values = np.array([psi_density(float(t)) * phi_val(float(t), b, centers, h) for t in ts])
    for _ in range(order):
        values = np.gradient(values, ts[1] - ts[0])
    margin = max(order * 4, 20)
    return float(np.max(np.abs(values[margin:-margin])))


def iv_hurwitz_zeta(k: int, a_val: float, K: int = 2000):
    if type(k) is not int or k <= 1 or type(K) is not int or K < 2:
        raise ValueError("k > 1 and K >= 2 must be integers")
    if not math.isfinite(a_val) or a_val <= 0:
        raise ValueError("a must be positive and finite")
    a = iv.mpf(a_val)
    partial = sum((1 / (iv.mpf(n) + a)**k for n in range(K)), iv.mpf(0))
    low = 1 / ((k - 1) * (iv.mpf(K) + a)**(k - 1))
    high = 1 / ((k - 1) * (iv.mpf(K - 1) + a)**(k - 1))
    return partial + iv.mpf([low.a, high.b])


def compute_m4_enclosure(N: int = 16, M: int = 3, T0: float = 200.0, sample_points: int = 0) -> dict:
    if type(N) is not int or N < 2 or type(M) is not int or M < 0:
        raise ValueError("N >= 2 and M >= 0 must be integers")
    if not math.isfinite(T0) or T0 <= 0 or type(sample_points) is not int or sample_points < 0:
        raise ValueError("positive finite T0 and nonnegative integer sample_points required")
    L_g = iv.log(N) / 2
    h = L_g / (M + 4)
    # Unlike the old constant |Psi(0)| claim, this premise grows with T0.
    psi_sup = iv.log(iv.mpf(T0) + 2) + 6
    p = [None] + [iv.mpf(math.factorial(m)) * iv_hurwitz_zeta(m + 1, 0.25) / 2**m for m in range(1, 5)]
    directions = []
    for j in range(M + 1):
        b = [0] * (M + 1)
        b[j] = 1
        directions.append(b)
    for j in range(M + 1):
        for k in range(j + 1, M + 1):
            b = [0] * (M + 1)
            b[j] = b[k] = 1
            directions.append(b)
    rows = []
    for index, b in enumerate(directions):
        L_eff = (max(k for k, value in enumerate(b) if value) + 4) * h
        phi0 = (sum(b) * 2 * h)**2
        bounds = [(2 * L_eff)**m * phi0 for m in range(5)]
        bound = psi_sup * bounds[4] + sum(math.comb(4, m) * p[m] * bounds[4-m] for m in range(1, 5))
        row = {"index": index, "b": b, "m4_enclosure": upper_float(bound), "m4_sampled": None}
        if sample_points:
            hf = float(h.b)
            row["m4_sampled"] = max_f_deriv_sampled(b, [(k + 2) * hf for k in range(M + 1)], hf, T0, n=sample_points)
        rows.append(row)
    return {
        "id": "EXP-C045-M4-ENCLOSURE-REVIEWED",
        "historical_result": "experiments/exp_c045_m4_enclosure_result.json",
        "reviewed_status": "CONDITIONAL_INTERVAL_M4_BOUND",
        "claim_type": "CONDITIONAL_ANALYTIC_BOUND",
        "authority_effect": "None", "certificate_authority": False,
        "packet": "RH-PATH-A-M4", "N": N, "M": M, "d": M + 1, "T0": T0,
        "geometry": "h=log(N)/(2*(M+4)); centers=(k+2)*h; cubic B-spline symmetric pairs",
        "norm_and_domain": "supremum of |(Psi*phi)^(4)| on [0,T0], only the listed nonnegative polarization directions",
        "hypotheses": ["|Psi(t)| <= log(t+2)+6 for t>=0", "the displayed compactly supported cubic spline geometry", "classical polygamma series majorants"],
        "psi_majorant_upper": upper_float(psi_sup),
        "enclosure_method": "interval_majorants_with_outward_float_export",
        "directions": rows,
        "max_m4_enclosure": max(row["m4_enclosure"] for row in rows),
        "sample_status": "FINITE_DIFFERENCE_DIAGNOSTIC" if sample_points else "NOT_RUN",
        "sample_points": sample_points,
        "limitation": "No quadrature sum, arithmetic assembly, matrix perturbation, or eigensolver error is certified here.",
    }


def main() -> None:
    data = compute_m4_enclosure()
    dest = Path(__file__).resolve().parents[1] / "evidence/reviewed/exp_c045_m4_enclosure_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(data["reviewed_status"])


if __name__ == "__main__":
    main()
