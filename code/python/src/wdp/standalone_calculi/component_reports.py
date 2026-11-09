"""Component reports decoder existence and cover presheaf gluing.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def decoder_exists_iff_fiber_constant(eval_fn: Callable[[object], object], fiber: Sequence[object]) -> Outcome[bool]:
    vals = set(eval_fn(x) for x in fiber)
    if len(vals) > 1:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Function varies on fiber; no decoder exists")
    return Accepted(True)
