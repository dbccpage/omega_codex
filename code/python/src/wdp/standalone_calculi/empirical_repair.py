"""Empirical repair and integer primal-dual duality bounds.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def sum_add_mul_duality(weights: Sequence[int], residuals: Sequence[int]) -> Outcome[int]:
    w = [require_int(x, "w") for x in weights]
    r = [require_int(x, "r") for x in residuals]
    return Accepted(sum(w[i] * r[i] for i in range(len(w))))
