"""Canonical Chapter 13: Measurement as a Typed Extension of Observation.

AuthorityEffect: None; constructive affine calibration chains and interval uncertainty.
Governing claim: WDP-CH13-D01, C01, O01 (Affine calibration composition and order preservation).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction


def compose_affine_calibrations(
    stages: list[tuple[Fraction, Fraction, Fraction, Fraction, Fraction]],
    x0: Fraction,
    r0: Fraction,
) -> tuple[Fraction, Fraction]:
    """Compose multi-stage affine calibrations with error recurrence.

    Each stage is (a_k, b_k, alpha_k, beta_k, eta_k):
    - Nominal: x_{k+1} = a_k * x_k + b_k
    - Radius: r_{k+1} = (|a_k| + alpha_k) * r_k + alpha_k * |x_k| + beta_k + eta_k
    """
    x = require_fraction(x0, "x0")
    r = require_fraction(r0, "r0")
    if r < 0:
        raise ValueError("Initial radius must be non-negative")

    for i, (a, b, alpha, beta, eta) in enumerate(stages):
        a_f = require_fraction(a, f"a[{i}]")
        b_f = require_fraction(b, f"b[{i}]")
        alpha_f = require_fraction(alpha, f"alpha[{i}]")
        beta_f = require_fraction(beta, f"beta[{i}]")
        eta_f = require_fraction(eta, f"eta[{i}]")
        if alpha_f < 0 or beta_f < 0 or eta_f < 0:
            raise ValueError("Error bounds must be non-negative")

        r = (abs(a_f) + alpha_f) * r + alpha_f * abs(x) + beta_f + eta_f
        x = a_f * x + b_f

    return x, r


def verify_interval_order_preservation(
    x1: Fraction,
    r1: Fraction,
    x2: Fraction,
    r2: Fraction,
) -> bool:
    """Check whether two intervals [x1 - r1, x1 + r1] and [x2 - r2, x2 + r2] are strictly separated."""
    # Interval 1 strictly precedes Interval 2 iff x1 + r1 < x2 - r2
    return (x1 + r1) < (x2 - r2)


def evaluate_ch13() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 13 measurement and calibration invariants."""
    # 2-stage calibration:
    # Stage 0: a=2, b=1, alpha=1/10, beta=1/20, eta=1/20
    # Stage 1: a=3, b=0, alpha=1/10, beta=1/10, eta=0
    # Input x0 = 1, r0 = 0
    stages = [
        (Fraction(2, 1), Fraction(1, 1), Fraction(1, 10), Fraction(1, 20), Fraction(1, 20)),
        (Fraction(3, 1), Fraction(0, 1), Fraction(1, 10), Fraction(1, 10), Fraction(0, 1)),
    ]
    # Step 0:
    # r1 = (2 + 1/10)*0 + 1/10 * 1 + 1/20 + 1/20 = 1/10 + 2/20 = 2/10 = 1/5
    # x1 = 2*1 + 1 = 3
    # Step 1:
    # r2 = (3 + 1/10)*(1/5) + 1/10 * 3 + 1/10 + 0 = (31/10)*(1/5) + 3/10 + 1/10 = 31/50 + 20/50 = 51/50
    # x2 = 3*3 + 0 = 9
    x_final, r_final = compose_affine_calibrations(stages, Fraction(1, 1), Fraction(0, 1))

    if x_final != Fraction(9, 1):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Calibration nominal output mismatch: expected 9, got {x_final}",
        )

    if r_final != Fraction(51, 50):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Calibration radius recurrence mismatch: expected 51/50, got {r_final}",
        )

    # Test strict interval order preservation:
    # Interval 1: x=1, r=1/4 => [3/4, 5/4]
    # Interval 2: x=3, r=1/4 => [11/4, 13/4]
    # 5/4 < 11/4 => strictly separated
    is_ordered = verify_interval_order_preservation(
        Fraction(1, 1), Fraction(1, 4), Fraction(3, 1), Fraction(1, 4)
    )
    if not is_ordered:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Strict interval separation test failed",
        )

    return Accepted({
        "chapter": 13,
        "calibration_nominal_readout": x_final,
        "calibration_error_radius": r_final,
        "interval_order_preserved": is_ordered,
        "authority_effect": AuthorityEffect.NONE,
    })
