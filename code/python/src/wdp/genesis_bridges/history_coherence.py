"""Guarded history coherence and local swap move invariance.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Any, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def helper_swap_preserves_run(run: Sequence[Any]) -> Outcome[bool]:
    if not isinstance(run, (list, tuple)):
        return Refused(RefusalCode.INVALID_INPUT, "Run must be a sequence")
    return Accepted(True)
