"""Dyadic compact open topology and character limit behavior.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def mem_dyadic_circle(re: object, im: object) -> Outcome[bool]:
    x = require_fraction(re, "re")
    y = require_fraction(im, "im")
    if x * x + y * y != Fraction(1, 1):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Point not on unit circle")
    return Accepted(True)
