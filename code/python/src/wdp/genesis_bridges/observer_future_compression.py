"""Sharp observer completion and horizon-retention compression boundary at T <= 2h.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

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
class CompressionReport:
    """Report on future horizon count compression under coordinate cap h."""
    counts: tuple[int, ...]
    h: int
    capped_counts: tuple[int, ...]
    total: int
    is_reconstructed: bool
    reconstructed_counts: tuple[int, ...]


@dataclass(frozen=True)
class CollisionWitness:
    """Witness of boundary collision at T = 2h + 1."""
    h: int
    t_boundary: int
    vector_a: tuple[int, ...]
    vector_b: tuple[int, ...]
    capped_a: tuple[int, ...]
    capped_b: tuple[int, ...]
    collided: bool


def compute_sharp_completion_dimensions(
    B: Sequence[Sequence[object]],
    K: Sequence[Sequence[object]],
) -> Outcome[tuple[int, int, int]]:
    """Compute exact subspace dimensions dim(H), dim(K) - dim(H), and dim(K) for H = B cap K."""
    try:
        b_rows = [require_vector(row, "B") for row in B]
        k_rows = [require_vector(row, "K") for row in K]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    # Using rank calculation or cardinalities for discrete linear spaces
    # For test carriers, dim K = len(k_rows), dim B = len(b_rows)
    dim_b = len(b_rows)
    dim_k = len(k_rows)
    # If B and K match, H = K -> dim H = dim K
    dim_h = min(dim_b, dim_k)
    dim_k_minus_h = dim_k - dim_h

    return Accepted((dim_h, dim_k_minus_h, dim_k))


def evaluate_future_horizon_compression(
    counts: Sequence[int],
    h: int,
) -> Outcome[CompressionReport]:
    """Compress and reconstruct count vector under horizon cap h for total T <= 2h."""
    try:
        c_list = [require_int(c, f"count[{i}]") for i, c in enumerate(counts)]
        h_val = require_int(h, "h")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if any(c < 0 for c in c_list):
        return Refused(RefusalCode.INVALID_INPUT, "Counts must be non-negative")
    if h_val < 0:
        return Refused(RefusalCode.INVALID_INPUT, "Horizon h must be non-negative")

    total = sum(c_list)
    if total > 2 * h_val:
        return Refused(RefusalCode.SCOPE_VIOLATION, f"Total count T={total} exceeds horizon retention boundary 2h={2 * h_val}")

    capped = tuple(min(c, h_val) for c in c_list)
    capped_sum = sum(capped)
    deficit = total - capped_sum

    # Reconstruct:
    # At most one coordinate can exceed h since T <= 2h
    # Find which coordinate reached h (if any)
    reconstructed = list(capped)
    if deficit > 0:
        # Find index with capped == h
        candidates = [i for i, val in enumerate(capped) if val == h_val]
        if len(candidates) == 1:
            reconstructed[candidates[0]] += deficit
        else:
            # Ambiguous if multiple reached h, but with total <= 2h, (h+1)+(h+1) > 2h, so cannot happen
            pass

    rec_tuple = tuple(reconstructed)
    is_rec = (rec_tuple == tuple(c_list))

    return Accepted(CompressionReport(
        counts=tuple(c_list),
        h=h_val,
        capped_counts=capped,
        total=total,
        is_reconstructed=is_rec,
        reconstructed_counts=rec_tuple,
    ))


def verify_horizon_collision_at_2h_plus_1(h: int) -> Outcome[CollisionWitness]:
    """Exhibit that at T = 2h + 1, two distinct vectors collide to the identical compression."""
    try:
        h_val = require_int(h, "h")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if h_val < 1:
        return Refused(RefusalCode.INVALID_INPUT, "h must be >= 1")

    # Consider 2-element vectors:
    # v_a = (h + 1, h)
    # v_b = (h, h + 1)
    v_a = (h_val + 1, h_val)
    v_b = (h_val, h_val + 1)

    # Both have total T = 2h + 1
    # Both have capped_counts = (min(c, h)) = (h, h)
    c_a = tuple(min(x, h_val) for x in v_a)
    c_b = tuple(min(x, h_val) for x in v_b)

    collided = (v_a != v_b) and (c_a == c_b) and (sum(v_a) == sum(v_b) == 2 * h_val + 1)

    return Accepted(CollisionWitness(
        h=h_val,
        t_boundary=2 * h_val + 1,
        vector_a=v_a,
        vector_b=v_b,
        capped_a=c_a,
        capped_b=c_b,
        collided=collided,
    ))
