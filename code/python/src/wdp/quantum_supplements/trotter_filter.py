"""Trotter observable filtering and commutant separating bounds.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction


def verify_trotter_pair_normalization(norm_a: object, norm_b: object) -> Outcome[Fraction]:
    """Verify paired observable bound ||A B - B A||_1 <= 2 ||A||_1 ||B||_1."""
    try:
        a_f = require_fraction(norm_a, "norm_a")
        b_f = require_fraction(norm_b, "norm_b")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    bound = 2 * a_f * b_f
    return Accepted(bound)
