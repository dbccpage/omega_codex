"""Exact exhaustive algebra-law checks for finite Boolean cochain carriers.

For a displayed finite carrier ``Ck = D^nk`` with ``D = {0, 1}`` and XOR,
this solver checks the group laws and both matrix-defined coboundary
homomorphism laws on every carrier element and every ordered pair.  Arithmetic
is integer/mod-2 only.  The receipt is evidence for the displayed carrier, not
a theorem about modal or unexhibited totalities and not authority.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from itertools import product
import json
from typing import Iterable, Sequence, TypeAlias


BitVector: TypeAlias = tuple[int, ...]
BitMatrix: TypeAlias = tuple[BitVector, ...]
FINITE_COHCHAIN_LAW_SCHEMA = "omega.finite_boolean_cochain_laws.v1"


class FiniteCochainLawError(ValueError):
    """Fail-closed shape or resource refusal."""


def _matrix(
    rows: Iterable[Iterable[int]],
    expected_rows: int,
    expected_columns: int,
    label: str,
) -> BitMatrix:
    checked = tuple(tuple(value for value in row) for row in rows)
    if len(checked) != expected_rows or any(
        len(row) != expected_columns for row in checked
    ):
        raise FiniteCochainLawError(
            f"{label} must have shape {expected_rows}x{expected_columns}"
        )
    if any(
        isinstance(value, bool) or not isinstance(value, int)
        for row in checked
        for value in row
    ):
        raise FiniteCochainLawError(f"{label} must contain integers")
    return tuple(tuple(value % 2 for value in row) for row in checked)


def _xor(left: Sequence[int], right: Sequence[int]) -> BitVector:
    return tuple(a ^ b for a, b in zip(left, right))


def _apply(matrix: BitMatrix, vector: BitVector) -> BitVector:
    return tuple(sum(a * b for a, b in zip(row, vector)) % 2 for row in matrix)


def _states(dimension: int, max_states: int) -> tuple[BitVector, ...]:
    if dimension < 0:
        raise FiniteCochainLawError("cochain dimensions must be non-negative")
    count = 1 << dimension
    if count > max_states:
        raise FiniteCochainLawError(
            f"carrier D^{dimension} has {count} states; max_states={max_states}"
        )
    return tuple(product((0, 1), repeat=dimension))


@dataclass(frozen=True)
class FiniteCochainLawReceipt:
    schema: str
    dimensions: tuple[int, int, int]
    state_counts: tuple[int, int, int]
    coefficient_group_laws: bool
    cochain_group_laws: tuple[bool, bool, bool]
    d0_homomorphism: bool
    d1_homomorphism: bool
    delta1_delta0_zero: bool
    ordered_pairs_checked: tuple[int, int, int]
    scope_note: str
    authority_effect: str = "None"

    @property
    def conformant(self) -> bool:
        return all(
            (
                self.coefficient_group_laws,
                *self.cochain_group_laws,
                self.d0_homomorphism,
                self.d1_homomorphism,
                self.delta1_delta0_zero,
            )
        )

    def canonical_payload(self) -> dict:
        return {
            "authority_effect": self.authority_effect,
            "cochain_group_laws": list(self.cochain_group_laws),
            "coefficient_group_laws": self.coefficient_group_laws,
            "conformant": self.conformant,
            "d0_homomorphism": self.d0_homomorphism,
            "d1_homomorphism": self.d1_homomorphism,
            "delta1_delta0_zero": self.delta1_delta0_zero,
            "dimensions": list(self.dimensions),
            "ordered_pairs_checked": list(self.ordered_pairs_checked),
            "schema": self.schema,
            "scope_note": self.scope_note,
            "state_counts": list(self.state_counts),
        }

    @property
    def evidence_sha256(self) -> str:
        encoded = json.dumps(
            self.canonical_payload(),
            separators=(",", ":"),
            sort_keys=True,
        ).encode("utf-8")
        return sha256(encoded).hexdigest()


def solve_finite_boolean_cochain_laws(
    dimensions: tuple[int, int, int],
    d0: Iterable[Iterable[int]],
    d1: Iterable[Iterable[int]],
    *,
    max_states: int = 64,
) -> FiniteCochainLawReceipt:
    """Exhaust all Boolean states/pairs for one displayed finite complex."""

    if (
        len(dimensions) != 3
        or any(
            isinstance(value, bool) or not isinstance(value, int)
            for value in dimensions
        )
        or max_states < 1
    ):
        raise FiniteCochainLawError(
            "dimensions must be three integers and max_states positive"
        )
    n0, n1, n2 = dimensions
    states0 = _states(n0, max_states)
    states1 = _states(n1, max_states)
    states2 = _states(n2, max_states)
    matrix0 = _matrix(d0, n1, n0, "d0")
    matrix1 = _matrix(d1, n2, n1, "d1")

    coefficient_states = (0, 1)
    coefficient_group_laws = (
        all(
            (a ^ b) in coefficient_states
            for a in coefficient_states
            for b in coefficient_states
        )
        and all((a ^ 0) == a and (0 ^ a) == a for a in coefficient_states)
        and all((a ^ a) == 0 for a in coefficient_states)
        and all(
            ((a ^ b) ^ c) == (a ^ (b ^ c))
            for a in coefficient_states
            for b in coefficient_states
            for c in coefficient_states
        )
    )

    def carrier_laws(states: tuple[BitVector, ...]) -> bool:
        if not states:
            return False
        dimension = len(states[0])
        zero = (0,) * dimension
        state_set = set(states)
        return (
            all(_xor(a, b) in state_set for a in states for b in states)
            and all(_xor(a, zero) == a and _xor(zero, a) == a for a in states)
            and all(_xor(a, a) == zero for a in states)
            and all(
                _xor(_xor(a, b), c) == _xor(a, _xor(b, c))
                for a in states
                for b in states
                for c in states
            )
        )

    def homomorphism(matrix: BitMatrix, domain: tuple[BitVector, ...]) -> bool:
        return all(
            _apply(matrix, _xor(left, right))
            == _xor(_apply(matrix, left), _apply(matrix, right))
            for left in domain
            for right in domain
        )

    zero2 = (0,) * n2
    chain_zero = all(
        _apply(matrix1, _apply(matrix0, state)) == zero2 for state in states0
    )
    return FiniteCochainLawReceipt(
        schema=FINITE_COHCHAIN_LAW_SCHEMA,
        dimensions=dimensions,
        state_counts=(len(states0), len(states1), len(states2)),
        coefficient_group_laws=coefficient_group_laws,
        cochain_group_laws=(
            carrier_laws(states0),
            carrier_laws(states1),
            carrier_laws(states2),
        ),
        d0_homomorphism=homomorphism(matrix0, states0),
        d1_homomorphism=homomorphism(matrix1, states1),
        delta1_delta0_zero=chain_zero,
        ordered_pairs_checked=(
            len(states0) ** 2,
            len(states1) ** 2,
            len(states2) ** 2,
        ),
        scope_note=(
            "exhaustive only on the displayed finite Boolean carriers; does not quantify "
            "over unexhibited or modal carriers and mints no authority"
        ),
    )


__all__ = [
    "FINITE_COHCHAIN_LAW_SCHEMA",
    "FiniteCochainLawError",
    "FiniteCochainLawReceipt",
    "solve_finite_boolean_cochain_laws",
]
