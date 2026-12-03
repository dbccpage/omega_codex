#!/usr/bin/env python3
"""Audit real-even square factorization with an explicit zero-multiplicity test.

AuthorityEffect: None. Autocorrelation factorization is not an even square.
"""
from __future__ import annotations

if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath
    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint
    route_direct_entrypoint(__file__)

import cmath
import json
import math
from pathlib import Path


def evaluate_boas_kac_factorization_checks() -> dict:
    # b is the fourfold convolution of normalized boxes on [-eps, eps].
    # q(x)=b(x-u/2)+2*b(x+u/2); F=q*tilde(q) is even and positive type.
    # F_hat(z)=b_hat(z)^2*(5+4*cos(u*z)); its displayed zero is simple.
    eps, u = 1 / 16, 1 / 2
    z = complex(math.pi / u, math.log(2) / u)
    hat_b = (cmath.sin(eps * z) / (eps * z))**4
    multiplier = 5 + 4 * cmath.cos(u * z)
    derivative_at_exact_zero = hat_b**2 * (-4 * u * cmath.sin(u * z))
    fejer_checks = []
    for t in (0.1, 0.5, 1.0, 2.0, 5.0, 10.0):
        hat_g = math.sqrt(2) * math.sin(t) / t
        hat_F = 2 * (math.sin(t) / t)**2
        fejer_checks.append({"t": t, "hat_F": hat_F, "hat_g_squared": hat_g**2,
                             "abs_err": abs(hat_F - hat_g**2)})
    return {
        "id": "EXP-C049-BOAS-KAC-BRIDGE-REVIEWED",
        "historical_result": "experiments/exp_c049_boas_kac_bridge_result.json",
        "reviewed_status": "REAL_EVEN_FACTOR_CLAIM_REFUTED",
        "claim_type": "EXPLICIT_COUNTEREXAMPLE_ARGUMENT_WITH_NUMERICAL_CHECK",
        "authority_effect": "None", "certificate_authority": False,
        "packet": "RH-SQUARE-TO-SLICE", "bridge_status": "OPEN",
        "counterexample": {
            "eps": "1/16", "u": "1/2", "F_support_half_width": 8 * eps + u,
            "construction": "b=box_eps*box_eps*box_eps*box_eps; q=b(. - u/2)+2*b(. + u/2); F=q*tilde(q)",
            "transform": "F_hat(z)=sinc(eps*z)^8*(5+4*cos(u*z))",
            "simple_zero": "z=(pi+i*log(2))/u",
            "exact_argument": "The second factor vanishes simply there; sinc(eps*z) has only real zeros. A compactly supported even-square factor would give an entire square with only even-multiplicity zeros, a contradiction.",
            "numerical_zero_residual": abs(multiplier),
            "numerical_derivative_magnitude": abs(derivative_at_exact_zero),
            "numerical_checks_are_not_the_proof": True,
        },
        "retained_special_case_checks": fejer_checks,
        "withdrawal": "Positive type and evenness of F do not imply an entire real-even square root. A general autocorrelation factor can be non-even or complex; its transfer into this estate's even-generator class is not supplied.",
        "remaining_obligations": ["Specify the target factor class", "prove a support-preserving approximation in the actual class and norm", "do not infer density from special factorizable fixtures"],
    }


def main() -> None:
    data = evaluate_boas_kac_factorization_checks()
    dest = Path(__file__).resolve().parents[1] / "evidence/reviewed/exp_c049_boas_kac_bridge_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(data["reviewed_status"])


if __name__ == "__main__":
    main()
