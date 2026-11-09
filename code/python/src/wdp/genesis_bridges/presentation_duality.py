"""Presentation duality and unique character completion extension.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def character_lipschitz_bound(c1: object, c2: object, l_const: object, dist: object) -> Outcome[bool]:
    try:
        val1 = require_fraction(c1, "c1")
        val2 = require_fraction(c2, "c2")
        l_val = require_fraction(l_const, "L")
        d_val = require_fraction(dist, "dist")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    diff = abs(val1 - val2)
    bound = l_val * d_val
    if diff > bound:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Lipschitz bound violated: {diff} > {bound}")
    return Accepted(True)
