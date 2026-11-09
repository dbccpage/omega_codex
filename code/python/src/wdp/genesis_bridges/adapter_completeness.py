"""Observer adapter completeness and unique map factorization.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def unique_factorization_iff(domain: Sequence[object], codomain_fn: Callable[[object], object]) -> Outcome[int]:
    images = set(codomain_fn(x) for x in domain)
    return Accepted(len(images))
