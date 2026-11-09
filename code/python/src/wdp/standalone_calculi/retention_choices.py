"""Retention choices and forward compatible word reassembly.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def word_forward_compatibility(prefix: Sequence[str], suffix: Sequence[str]) -> Outcome[tuple[str, ...]]:
    return Accepted(tuple(list(prefix) + list(suffix)))
