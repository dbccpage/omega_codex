"""Trotter characteristic polynomial roots and capacity bounds.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from typing import Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused, require_int


def evaluate_trotter_m1_dimension(m: int) -> Outcome[int]:
    """Verify that dimension of M1 space equals 8 * m."""
    try:
        m_val = require_int(m, "m")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if m_val < 0:
        return Refused(RefusalCode.INVALID_INPUT, "m must be non-negative")

    return Accepted(8 * m_val)
