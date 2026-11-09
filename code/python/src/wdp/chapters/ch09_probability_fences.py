"""Canonical Chapter 9: Probability Scope Fences.

AuthorityEffect: None; constructive Lp-norm valuations and Born rule nonselection fence.
Governing claim: WDP-CH09-P01 (Distinction between L1 and L2^2 probability normalizations).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction, require_int


def normalize_lp(amplitudes: tuple[Fraction, ...], p: int) -> tuple[Fraction, ...]:
    """Compute normalized probability weights under p-th power norm."""
    p_int = require_int(p, "p")
    if p_int <= 0:
        raise ValueError("Power p must be positive integer")
    frac_amps = tuple(require_fraction(a, "amplitude") for a in amplitudes)
    powers = tuple(abs(a) ** p_int for a in frac_amps)
    total = sum(powers, Fraction(0, 1))
    if total == 0:
        raise ValueError("Total weight must be positive")
    return tuple(pw / total for pw in powers)


def verify_lp_norms_distinct(amplitudes: tuple[Fraction, ...], p: int, q: int) -> bool:
    """Verify that p-norm and q-norm normalizations produce distinct probability distributions."""
    dist_p = normalize_lp(amplitudes, p)
    dist_q = normalize_lp(amplitudes, q)
    return dist_p != dist_q


def evaluate_ch09() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 9 probability scope fences."""
    # Amplitudes (1, 2):
    # p = 1 (L1 classical): 1/(1+2) = 1/3, 2/(1+2) = 2/3
    # p = 2 (L2^2 Born rule): 1^2 / (1^2 + 2^2) = 1/5, 2^2 / (1^2 + 2^2) = 4/5
    # (1/3, 2/3) != (1/5, 4/5)
    amps = (Fraction(1, 1), Fraction(2, 1))
    dist_l1 = normalize_lp(amps, 1)
    dist_l2sq = normalize_lp(amps, 2)

    if dist_l1 != (Fraction(1, 3), Fraction(2, 3)):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"L1 normalization mismatch: expected (1/3, 2/3), got {dist_l1}",
        )

    if dist_l2sq != (Fraction(1, 5), Fraction(4, 5)):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"L2^2 normalization mismatch: expected (1/5, 4/5), got {dist_l2sq}",
        )

    distinct = verify_lp_norms_distinct(amps, 1, 2)
    if not distinct:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="L1 and L2^2 distributions failed to be distinct",
        )

    return Accepted({
        "chapter": 9,
        "l1_distribution": dist_l1,
        "l2sq_distribution": dist_l2sq,
        "lp_norms_distinct": distinct,
        "born_rule_is_external_selection": True,
        "authority_effect": AuthorityEffect.NONE,
    })
