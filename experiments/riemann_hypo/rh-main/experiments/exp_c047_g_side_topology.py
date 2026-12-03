#!/usr/bin/env python3
"""Weighted Fourier norm identity, without an identification with another space.

AuthorityEffect: None. The finite Gaussian check is not a density theorem.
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


def evaluate_g_side_topology() -> dict:
    checks = []
    a, dt, t_max = 2.0, 0.001, 12.0
    for s in (0.75, 1.0, 1.5, 2.0):
        int_F_sq = int_g_4 = 0.0
        for i in range(int(t_max / dt)):
            t = (i + 0.5) * dt
            weight = (1 + t * t) ** s
            hat_g = math.sqrt(math.pi / a) * math.exp(-t * t / (4 * a))
            hat_F = hat_g * hat_g
            int_F_sq += 2 * weight * hat_F**2 * dt
            int_g_4 += 2 * weight * hat_g**4 * dt
        checks.append({"s": s, "int_F_sq": int_F_sq, "int_g_4": int_g_4,
                       "abs_diff": abs(int_F_sq - int_g_4)})
    return {
        "id": "EXP-C047-G-SIDE-TOPOLOGY-REVIEWED",
        "historical_result": "experiments/exp_c047_g_side_topology_result.json",
        "reviewed_status": "WEIGHTED_FOURIER_IDENTITY_ONLY",
        "claim_type": "CONDITIONAL_IDENTITY",
        "authority_effect": "None", "certificate_authority": False,
        "packet": "RH-CONTINUUM-PRICE",
        "g_side_norm_definition": "Q_s(g) = (integral_R (1+t^2)^s |g_hat(t)|^4 dt)^(1/4)",
        "F_norm_definition": "||F||_Hs^2 = (1/(2*pi)) integral_R (1+t^2)^s |F_hat(t)|^2 dt",
        "F_norm_relation": "||g*g||_Hs = Q_s(g)^2/sqrt(2*pi)",
        "hypotheses": ["g is real and even", "the stated weighted integrals are finite"],
        "lipschitz_bound": "||g1*g1-g2*g2||_Hs <= (Q_s(g1)+Q_s(g2))*Q_s(g1-g2)/sqrt(2*pi)",
        "space_identification": "Only the displayed weighted Fourier space is asserted.",
        "density_status": "OPEN",
        "numerical_identity_checks": checks,
        "numerical_scope": {"a": a, "dt": dt, "t_max": t_max,
                            "compact_support": False, "tail_enclosed": False},
        "limitation": "The Gaussian computation checks one algebraic identity on a finite integration window, not an embedding, compact-support approximation, or density statement.",
    }


def main() -> None:
    data = evaluate_g_side_topology()
    dest = Path(__file__).resolve().parents[1] / "evidence/reviewed/exp_c047_g_side_topology_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(data["reviewed_status"])


if __name__ == "__main__":
    main()
