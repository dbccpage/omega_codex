"""SP5b: Sign evaluation for a supplied discrete-action fixture.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from typing import Any

THETA_4D = math.acos(0.25)
GAMMA_BI = 0.274066


def discrete_k6_sign_fixture() -> dict[str, Any]:
    """Evaluate the supplied deficit and action formulas at k=6."""
    eps_6 = 2 * math.pi - 6 * THETA_4D
    s_6 = eps_6 + (1.0 / GAMMA_BI) * math.sin(eps_6)
    return {
        "epsilon_6": eps_6,
        "s_6": s_6,
        "epsilon_is_negative": eps_6 < 0,
        "action_is_negative": s_6 < 0,
        "deficit_sign": "negative" if eps_6 < 0 else "nonnegative",
    }


def lambda_residual_unsigned(s_k: float) -> float:
    """Unsigned geometric frustration magnitude |Phi| (not dark energy)."""
    return abs(s_k)


def matter_deceleration(rho: float, p: float, G: float = 1.0) -> dict[str, Any]:
    """Compute Friedmann deceleration for matter with equation of state w = p/rho."""
    if rho < 0:
        raise ValueError("rho must be nonnegative")
    if p < 0:
        raise ValueError("p must be nonnegative")

    q = -(4 * math.pi * G / 3) * (rho + 3 * p)
    w = p / rho if rho > 0 else 0.0
    return {
        "rho": rho,
        "p": p,
        "w": w,
        "a_ddot_over_a": q,
        "decelerates": q < 0,
        "requires_w_below_minus_third_for_acceleration": True,
    }


def evaluate_declared_sign_cases() -> dict[str, Any]:
    """Evaluate k=6 and three supplied matter cases without physical transport."""
    gc = discrete_k6_sign_fixture()
    matter_cases: list[tuple[str, float, float]] = [
        ("dust", 1.0, 0.0),
        ("radiation", 1.0, 1.0 / 3),
        ("stiff_matter", 1.0, 1.0),
    ]
    deceleration_results: list[dict[str, Any]] = []
    for label, rho, p in matter_cases:
        result = matter_deceleration(rho, p)
        result["label"] = label
        deceleration_results.append(result)

    all_decelerate = all(bool(r["decelerates"]) for r in deceleration_results)
    return {
        "k6_fixture": gc,
        "matter_cases": deceleration_results,
        "all_normal_matter_decelerates": all_decelerate,
        "scope": (
            "Arithmetic evaluation of supplied discrete-action and Friedmann "
            "formulas; no spacetime or matter coupling is derived."
        ),
    }


__all__ = [
    "GAMMA_BI",
    "THETA_4D",
    "discrete_k6_sign_fixture",
    "evaluate_declared_sign_cases",
    "lambda_residual_unsigned",
    "matter_deceleration",
]
