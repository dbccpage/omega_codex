"""Complex growth and topological subdivision residual invariance.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def subdivision_residual_invariance(w: object, x1: object, x2: object, fu: object, fv: object) -> Outcome[Fraction]:
    w_f = require_fraction(w, "w")
    x1_f = require_fraction(x1, "x1")
    x2_f = require_fraction(x2, "x2")
    fu_f = require_fraction(fu, "fu")
    fv_f = require_fraction(fv, "fv")
    # Residual = w * |(x1 + x2) - (fv - fu)|
    diff = (x1_f + x2_f) - (fv_f - fu_f)
    return Accepted(w_f * abs(diff))
