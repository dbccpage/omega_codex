"""Dyadic presentation doubling inclusions and index restriction.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def verify_doubling_inclusion(indices: Sequence[int]) -> Outcome[tuple[int, ...]]:
    idx = [require_int(i, "index") for i in indices]
    # Double indices: i -> 2*i
    return Accepted(tuple(2 * i for i in idx))
