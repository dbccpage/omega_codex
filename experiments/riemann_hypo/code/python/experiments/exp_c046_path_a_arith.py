#!/usr/bin/env python3
"""Audit arithmetic obligations; interval widths alone do not certify a matrix.

AuthorityEffect: None. This experiment does not assemble a new Gram matrix.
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

from mpmath.ctx_iv import MPIntervalContext

iv = MPIntervalContext()
iv.dps = 30


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / 2


def iv_sinh(x):
    return (iv.exp(x) - iv.exp(-x)) / 2


def iv_sinhc4(z):
    if z.a == 0 and z.b == 0:
        return iv.mpf(1)
    if 0 in z:
        raise ValueError("nontrivial interval crossing zero requires a separate sinhc series bound")
    return (iv_sinh(z) / z)**4


def validate_all_stages() -> dict:
    N, M = 16, 3
    h = iv.log(N) / (2 * (M + 4))
    centers = [(k + 2) * h for k in range(M + 1)]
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
    pole_diagnostics = []
    for b in directions:
        transform = sum((bk * 2 * h * iv_cosh(c / 2) * iv_sinhc4(h / 4)
                         for bk, c in zip(b, centers)), iv.mpf(0))
        poles = 2 * transform**2
        pole_diagnostics.append({"b": b,
                                 "lower": math.nextafter(float(poles.a), -math.inf),
                                 "upper": math.nextafter(float(poles.b), math.inf)})
    log_diagnostics = []
    for n in range(2, N + 1):
        exact_log = iv.log(n)
        difference = abs(iv.mpf(math.log(n)) - exact_log)
        log_diagnostics.append({"n": n, "float_log_error_upper": math.nextafter(float(difference.b), math.inf)})
    missing = {
        "poles": "No error bound compares the actual float pole implementation with the enclosed formula.",
        "F": "No interval evaluation of F(log n), spline knots, arithmetic coefficients, and finite sum is performed.",
        "arch": "No interval finite quadrature sum or arithmetic error on its samples and accumulation is performed.",
        "assembly": "No new matrix is assembled and no arithmetic assembly error is bounded.",
        "eigensign": "No certified eigensolver residual or exact-matrix lower bound is computed.",
    }
    return {
        "id": "EXP-C046-PATH-A-ARITH-REVIEWED",
        "historical_result": "experiments/exp_c046_path_a_arith_result.json",
        "reviewed_status": "NOT_CERTIFIED",
        "claim_type": "INTERVAL_DIAGNOSTICS_WITH_OPEN_OBLIGATIONS",
        "authority_effect": "None", "certificate_authority": False,
        "packet": "RH-PATH-A-ARITH", "N": N, "M": M, "d": M + 1,
        "pole_formula_intervals": pole_diagnostics,
        "float_log_diagnostics": log_diagnostics,
        "stages": [{"stage": name, "validated": False, "missing": reason} for name, reason in missing.items()],
        "stages_covered": len(missing), "all_stages_validated": False,
        "lambda_min_numerical": None, "certified_lambda_min_lower_bound": None,
        "withdrawal": "The historical hard-coded eigenvalue and interval-width thresholds did not validate the five claimed stages. Neither the displayed intervals nor source-hash checks close these gaps.",
    }


def main() -> None:
    data = validate_all_stages()
    dest = Path(__file__).resolve().parents[1] / "evidence/reviewed/exp_c046_path_a_arith_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(data["reviewed_status"])


if __name__ == "__main__":
    main()
