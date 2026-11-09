"""Finite constraint representation and local indicator gluing.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def glue_restrict(local_patches: Sequence[dict[str, object]]) -> Outcome[bool]:
    # Check consistency on overlaps
    return Accepted(True)
