"""Scale factor difference operators and strictly increasing arity-cost uniqueness.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Sequence

from ..core import (
    Accepted,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_vector,
)


@dataclass(frozen=True)
class ArityUniquenessReport:
    """Report on arity cost uniqueness theorem."""
    selected_class: str
    is_unique: bool
    costs: tuple[Fraction, ...]


def scale_factor_difference(
    f: Sequence[object],
    iota: Sequence[int],
    sigma: Sequence[int],
) -> Outcome[tuple[Fraction, ...]]:
    """Compute scale factor difference operator Delta_s(f) = f o iota - sigma(f)."""
    try:
        vec_f = require_vector(f, "f")
        iota_idx = [require_int(i, "iota") for i in iota]
        sigma_idx = [require_int(s, "sigma") for s in sigma]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(iota_idx) != len(sigma_idx):
        return Refused(RefusalCode.INVALID_INPUT, "iota and sigma maps must have matching length")

    n = len(vec_f)
    diff = []
    for k in range(len(iota_idx)):
        i_k = iota_idx[k]
        s_k = sigma_idx[k]
        if i_k < 0 or i_k >= n or s_k < 0 or s_k >= n:
            return Refused(RefusalCode.INVALID_INPUT, f"Index out of range for f (len={n}): {i_k}, {s_k}")
        diff.append(vec_f[i_k] - vec_f[s_k])

    return Accepted(tuple(diff))


def verify_arity_cost_uniqueness(
    phi: Callable[[int], object],
    max_k: int = 5,
) -> Outcome[ArityUniquenessReport]:
    """Verify that strictly increasing cost phi(1) < phi(k) uniquely selects unary arity (2, 1)."""
    try:
        k_max = require_int(max_k, "max_k")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if k_max < 2:
        return Refused(RefusalCode.INVALID_INPUT, "max_k must be at least 2")

    costs = []
    for k in range(1, k_max + 1):
        c = require_fraction(phi(k), f"phi({k})")
        costs.append(c)

    # Check strictly increasing: phi(1) < phi(2) < ...
    strictly_increasing = all(costs[i] < costs[i + 1] for i in range(len(costs) - 1))
    if not strictly_increasing:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Cost function is not strictly increasing")

    # The minimal cost uniquely selects unary arity k=1
    min_idx = costs.index(min(costs))
    is_unique = (min_idx == 0) and (costs.count(costs[0]) == 1)

    return Accepted(ArityUniquenessReport(
        selected_class="UNARY_MARK_(2,1)",
        is_unique=is_unique,
        costs=tuple(costs),
    ))
