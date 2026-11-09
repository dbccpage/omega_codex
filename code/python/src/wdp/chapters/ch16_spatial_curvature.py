"""Canonical Chapter 16: Spatial/History Diagnostics and the Curved-Complex Fork.

AuthorityEffect: None; constructive fiber constancy descent, chain contractions, and projector leakage.
Governing claim: WDP-CH16-P01, P02, P03 (Fiber constancy theorem and normalized chain contractions).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Sequence

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction


def function_descends_obstruction(
    states: tuple[Any, ...],
    presentations: tuple[Any, ...],
    q: dict[Any, Any],
    target: dict[Any, Any],
) -> tuple[bool, frozenset[tuple[Any, Any]]]:
    """Compute obstruction set to function factorization: {(x, y) : q(x) == q(y) and target(x) != target(y)}."""
    obstructions: set[tuple[Any, Any]] = set()
    for i, x in enumerate(states):
        for y in states[i + 1:]:
            if q[x] == q[y] and target[x] != target[y]:
                obstructions.add((x, y))

    descends = len(obstructions) == 0
    return descends, frozenset(obstructions)


def normalized_chain_contraction_check(
    inclusion: Sequence[Sequence[object]],
    retraction: Sequence[Sequence[object]],
) -> bool:
    """Verify standard chain contraction retraction condition r o i == id."""
    dim_small = len(retraction)
    dim_large = len(inclusion)
    if dim_small == 0 or dim_large == 0:
        return False

    exact_inclusion: list[list[Fraction]] = []
    for k in range(dim_large):
        if len(inclusion[k]) != dim_small:
            return False
        row_inc = [
            require_fraction(inclusion[k][col], f"inclusion[{k}][{col}]")
            for col in range(dim_small)
        ]
        exact_inclusion.append(row_inc)

    exact_retraction: list[list[Fraction]] = []
    for row in range(dim_small):
        if len(retraction[row]) != dim_large:
            return False
        row_ret = [
            require_fraction(retraction[row][k], f"retraction[{row}][{k}]")
            for k in range(dim_large)
        ]
        exact_retraction.append(row_ret)

    # Product r * i
    ri = [[Fraction(0, 1) for _ in range(dim_small)] for _ in range(dim_small)]
    for row in range(dim_small):
        for col in range(dim_small):
            for k in range(dim_large):
                ri[row][col] += exact_retraction[row][k] * exact_inclusion[k][col]

    # Check ri == I
    for r_idx in range(dim_small):
        for c_idx in range(dim_small):
            expected = Fraction(1, 1) if r_idx == c_idx else Fraction(0, 1)
            if ri[r_idx][c_idx] != expected:
                return False
    return True


def evaluate_ch16() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 16 spatial diagnostics and descent invariants."""
    states = (0, 1, 2, 3)
    pres = ("p0", "p1")
    q = {0: "p0", 1: "p0", 2: "p1", 3: "p1"}

    # Case 1: Fiber-constant target F1: 0, 1 -> 10, 2, 3 -> 20 => obstruction is empty
    target_good = {0: 10, 1: 10, 2: 20, 3: 20}
    descends1, obs1 = function_descends_obstruction(states, pres, q, target_good)
    if not descends1 or len(obs1) != 0:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Fiber-constant target falsely failed descent",
        )

    # Case 2: Fiber-varying target F2: 0 -> 10, 1 -> 99 => obstruction (0, 1) detected
    target_bad = {0: 10, 1: 99, 2: 20, 3: 20}
    descends2, obs2 = function_descends_obstruction(states, pres, q, target_bad)
    if descends2 or (0, 1) not in obs2:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Fiber-varying target was erroneously claimed to descend",
        )

    # Test chain contraction: inclusion R1 -> R2, retraction R2 -> R1
    # i = [[1], [0]], r = [[1, 0]] => r * i = [[1]] = id_1
    inclusion = ((Fraction(1, 1),), (Fraction(0, 1),))
    retraction = ((Fraction(1, 1), Fraction(0, 1)),)
    is_contraction = normalized_chain_contraction_check(inclusion, retraction)
    if not is_contraction:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Chain contraction retraction condition failed",
        )

    return Accepted({
        "chapter": 16,
        "fiber_constant_descends": True,
        "fiber_varying_obstructed": True,
        "chain_contraction_verified": True,
        "authority_effect": AuthorityEffect.NONE,
    })
