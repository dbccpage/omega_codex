"""Local observation completion and blind observer collision.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def blind_observer_collision(obs_fn: Callable[[object], object], distinct_states: tuple[object, object]) -> Outcome[bool]:
    s1, s2 = distinct_states
    if s1 == s2:
        return Refused(RefusalCode.INVALID_INPUT, "States must be distinct")
    if obs_fn(s1) != obs_fn(s2):
        return Refused(RefusalCode.NOT_RETAINED, "States did not collide under blind observation")
    return Accepted(True)
