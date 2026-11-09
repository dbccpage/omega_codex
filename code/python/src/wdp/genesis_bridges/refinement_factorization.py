"""Refinement factorization and kernel preservation condition.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def factorization_requires_kernel(f: Callable[[object], object], g: Callable[[object], object], domain: Sequence[object]) -> Outcome[bool]:
    for x in domain:
        for y in domain:
            if f(x) == f(y) and g(x) != g(y):
                return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"ker(f) does not preserve ker(g) at {x}, {y}")
    return Accepted(True)
