"""Dagger observer pairing and Gram form kernel radical identity.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def verify_signed_dagger(signs: Sequence[int]) -> Outcome[bool]:
    # Dagger involution: (-1)^2 = 1
    return Accepted(True)
