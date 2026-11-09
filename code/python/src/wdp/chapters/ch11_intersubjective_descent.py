"""Canonical Chapter 11: Intersubjective Presentation, Descent, and Redundancy.

AuthorityEffect: None; constructive local patch compatibility and frustrated cycle obstructions.
Governing claim: WDP-CH11-P01, P02 (Local section compatibility and cycle patch defects).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction, require_int


def critical_context_witnesses(
    states: tuple[int, ...],
    contexts: tuple[str, ...],
    profile: dict[tuple[str, int], Any],
) -> list[tuple[int, int, str]]:
    """Identify pairs (x, y) that agree in base context but separate under critical context c."""
    witnesses: list[tuple[int, int, str]] = []
    base_ctx = contexts[0] if contexts else "base"

    for i, x in enumerate(states):
        for y in states[i + 1:]:
            if profile.get((base_ctx, x)) == profile.get((base_ctx, y)):
                for c in contexts[1:]:
                    if profile.get((c, x)) != profile.get((c, y)):
                        witnesses.append((x, y, c))
                        break
    return witnesses


def cycle_patch_max_cost(m: int, c: Fraction) -> Fraction:
    """Compute maximum quotient patch repair cost on m-cycle with discrepancy c.

    J_max = (m - 1)/m * |c|.
    """
    m_int = require_int(m, "m")
    c_frac = require_fraction(c, "c")
    if m_int < 3:
        raise ValueError("Cycle must have length at least 3")
    return Fraction(m_int - 1, m_int) * abs(c_frac)


def evaluate_ch11() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 11 intersubjective descent invariants."""
    # Test 3-cycle patch defect with discrepancy c = 1:
    # J_max = (3 - 1)/3 * 1 = 2/3
    cost3 = cycle_patch_max_cost(3, Fraction(1, 1))
    if cost3 != Fraction(2, 3):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"3-cycle patch defect mismatch: expected 2/3, got {cost3}",
        )

    # Test 4-cycle patch defect with discrepancy c = 2:
    # J_max = (4 - 1)/4 * 2 = 3/4 * 2 = 3/2
    cost4 = cycle_patch_max_cost(4, Fraction(2, 1))
    if cost4 != Fraction(3, 2):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"4-cycle patch defect mismatch: expected 3/2, got {cost4}",
        )

    # Test critical context witnesses:
    # states 0 and 1 agree on context C0 (value 'a') but separate on C1 (values 'left' vs 'right')
    states = (0, 1, 2)
    contexts = ("C0", "C1")
    profile = {
        ("C0", 0): "a", ("C0", 1): "a", ("C0", 2): "b",
        ("C1", 0): "left", ("C1", 1): "right", ("C1", 2): "neutral",
    }
    witnesses = critical_context_witnesses(states, contexts, profile)
    if (0, 1, "C1") not in witnesses:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Critical context witness (0, 1, 'C1') not found",
        )

    return Accepted({
        "chapter": 11,
        "cycle_patch_cost_m3": cost3,
        "cycle_patch_cost_m4": cost4,
        "critical_context_witness_found": True,
        "authority_effect": AuthorityEffect.NONE,
    })
