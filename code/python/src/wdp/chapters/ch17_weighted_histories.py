"""Canonical Chapter 17: Finite Weighted Histories.

AuthorityEffect: None; constructive semiring matrix powers, zerosumfree cancellation, and Dynkin lumpability.
Governing claim: WDP-CH17-P01, O01 (Matrix history powers and Dynkin lumpability).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Sequence

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction, require_int


def history_matrix_power_sum(
    matrix: Sequence[Sequence[object]],
    start_idx: int,
    end_idx: int,
    steps: int,
) -> Fraction:
    """Compute the total weighted history sum [M^steps]_{start, end}."""
    s_idx = require_int(start_idx, "start_idx")
    e_idx = require_int(end_idx, "end_idx")
    n_steps = require_int(steps, "steps")
    if n_steps < 0:
        raise ValueError(f"Steps must be non-negative: {n_steps}")

    n = len(matrix)
    if n == 0:
        raise ValueError("Matrix cannot be empty")
    if not (0 <= s_idx < n and 0 <= e_idx < n):
        raise IndexError(f"Indices ({s_idx}, {e_idx}) out of bounds for {n}x{n} matrix")

    exact_matrix: list[list[Fraction]] = []
    for r in range(n):
        if len(matrix[r]) != n:
            raise ValueError(f"Matrix row {r} length {len(matrix[r])} != {n}")
        row: list[Fraction] = []
        for c in range(n):
            row.append(require_fraction(matrix[r][c], f"matrix[{r}][{c}]"))
        exact_matrix.append(row)

    # Start with identity matrix
    result = [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n)] for i in range(n)]

    for _ in range(n_steps):
        next_mat = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    next_mat[i][j] += result[i][k] * exact_matrix[k][j]
        result = next_mat

    return result[s_idx][e_idx]


def verify_zerosumfree_semiring(weights: tuple[Fraction, ...]) -> bool:
    """Verify zerosumfree property on non-negative rationals: sum w_i = 0 iff all w_i = 0."""
    total = Fraction(0, 1)
    all_zero = True
    for w in weights:
        w_frac = require_fraction(w, "weight")
        if w_frac < 0:
            return False  # Not in non-negative semiring
        if w_frac > 0:
            all_zero = False
        total += w_frac
    return (total == 0) == all_zero


def matrix_lumpability_block_sums(
    matrix: tuple[tuple[Fraction, ...], ...],
    partition: tuple[frozenset[int], ...],
) -> tuple[bool, tuple[tuple[Fraction, ...], ...]]:
    """Verify Dynkin lumpability condition: transition rates from block i to block j are constant across all states in block i."""
    k = len(partition)
    block_rates: list[list[Fraction]] = []

    for bi in partition:
        row_rates: list[Fraction] = []
        for bj in partition:
            # For every state s in bi, sum_{t in bj} M_{s, t} must be identical
            rate_for_bi: Fraction | None = None
            for s in bi:
                sum_to_bj = sum((matrix[s][t] for t in bj), Fraction(0, 1))
                if rate_for_bi is None:
                    rate_for_bi = sum_to_bj
                elif rate_for_bi != sum_to_bj:
                    return False, ()
            row_rates.append(rate_for_bi if rate_for_bi is not None else Fraction(0, 1))
        block_rates.append(row_rates)

    return True, tuple(tuple(r) for r in block_rates)


def evaluate_ch17() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 17 weighted history and lumpability invariants."""
    # 2-state Markov transition: 0 -> 1 with 1/2, 1 -> 0 with 1/3
    M = (
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(2, 3)),
    )
    # Step 2 from 0 to 1:
    # M^2 = [[1/4 + 1/6, 1/4 + 1/3], [1/6 + 2/9, 1/6 + 4/9]]
    # [M^2]_{0, 1} = 1/4 + 1/3 = 7/12
    p2_01 = history_matrix_power_sum(M, 0, 1, 2)
    if p2_01 != Fraction(7, 12):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Matrix power mismatch: expected 7/12, got {p2_01}",
        )

    # Zerosumfree check
    zsf_valid = verify_zerosumfree_semiring((Fraction(0, 1), Fraction(0, 1)))
    zsf_pos = verify_zerosumfree_semiring((Fraction(0, 1), Fraction(1, 3)))
    if not (zsf_valid and zsf_pos):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Zerosumfree semiring property failed",
        )

    # Lumpability on 3-state chain partitioned into {0}, {1, 2}
    M3 = (
        (Fraction(0, 1), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
        (Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)),
    )
    part = (frozenset({0}), frozenset({1, 2}))
    is_lumpable, B = matrix_lumpability_block_sums(M3, part)
    if not is_lumpable or len(B) != 2:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Dynkin lumpability verification failed",
        )

    return Accepted({
        "chapter": 17,
        "two_step_path_weight": p2_01,
        "zerosumfree_semiring_verified": True,
        "dynkin_lumpability_verified": True,
        "coarse_grained_block_matrix": B,
        "authority_effect": AuthorityEffect.NONE,
    })
