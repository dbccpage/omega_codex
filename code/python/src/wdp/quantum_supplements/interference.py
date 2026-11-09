"""Higher-order Sorkin interference and Born rule vanishing.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ..core import (
    Accepted,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
)


def evaluate_sorkin_i3(
    p_abc: object,
    p_ab: object,
    p_bc: object,
    p_ac: object,
    p_a: object,
    p_b: object,
    p_c: object,
) -> Outcome[Fraction]:
    """Evaluate 3-slit Sorkin interference parameter I3."""
    try:
        f_abc = require_fraction(p_abc, "p_abc")
        f_ab = require_fraction(p_ab, "p_ab")
        f_bc = require_fraction(p_bc, "p_bc")
        f_ac = require_fraction(p_ac, "p_ac")
        f_a = require_fraction(p_a, "p_a")
        f_b = require_fraction(p_b, "p_b")
        f_c = require_fraction(p_c, "p_c")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    # I3 = P(A,B,C) - P(A,B) - P(B,C) - P(A,C) + P(A) + P(B) + P(C)
    i3 = f_abc - f_ab - f_bc - f_ac + f_a + f_b + f_c
    return Accepted(i3)
