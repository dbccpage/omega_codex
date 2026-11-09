"""Original genesis observer history update monoid.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome

def history_update_append(h1: Sequence[str], h2: Sequence[str]) -> Outcome[tuple[str, ...]]:
    return Accepted(tuple(list(h1) + list(h2)))
