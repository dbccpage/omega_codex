"""Rational phase boundary and telescoping measurement bounds.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction


def verify_phase_boundary_telescoping(phases: Sequence[object]) -> Outcome[Fraction]:
    """Verify that boundary cochain deltas on 1-paths telescope to endpoint difference."""
    try:
        p_list = [require_fraction(p, "phase") for p in phases]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(p_list) < 2:
        return Refused(RefusalCode.INVALID_INPUT, "Path requires at least 2 vertices")

    # Telescope sum: sum_{i=0}^{n-2} (p[i+1] - p[i]) == p[n-1] - p[0]
    total_diff = sum((p_list[i + 1] - p_list[i] for i in range(len(p_list) - 1)), Fraction(0, 1))
    expected = p_list[-1] - p_list[0]
    if total_diff != expected:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Path cochain fails to telescope")
    return Accepted(total_diff)
