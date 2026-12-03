"""Railway-Oriented Programming (ROP) Result monad, Landau Minimum receipts, and value objects.

Pure Python standard library only. AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import dataclass
from typing import Generic, Literal, Protocol, TypeVar

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")
F = TypeVar("F")

GateStatus = Literal["PASS", "FAIL", "NOT_RUN"]
EvidenceKind = Literal[
    "exact_algebra",
    "numerical_evaluation",
    "admitted_assumption",
    "hybrid_exact_and_numerical",
]


def _exact_typed_equal(left: object, right: object) -> bool:
    """Compare two values with exact-type discipline, safely handling array-like booleans."""
    if type(left) is not type(right):
        return False
    if isinstance(left, tuple) and isinstance(right, tuple):
        if len(left) != len(right):
            return False
        return all(_exact_typed_equal(a, b) for a, b in zip(left, right, strict=True))
    left_shape = getattr(left, "shape", None)
    right_shape = getattr(right, "shape", None)
    if left_shape != right_shape:
        return False
    eq = left == right
    if eq is NotImplemented:
        return False
    if isinstance(eq, bool):
        return eq
    all_fn = getattr(eq, "all", None)
    if callable(all_fn):
        return bool(all_fn())
    return bool(eq)


@dataclass(frozen=True, slots=True)
class DomainError:
    """Typed domain failure or contract refusal descriptor."""

    code: str
    message: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DomainError):
            return False
        return (self.code, self.message) == (other.code, other.message)


@dataclass(frozen=True, slots=True)
class Ok(Generic[T]):
    """Successful ROP result branch."""

    value: T

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Ok):
            return False
        return _exact_typed_equal(self.value, other.value)

    def is_ok(self) -> bool:
        return True

    def is_err(self) -> bool:
        return False

    def is_refusal(self) -> bool:
        return False

    def map(self, fn: Callable[[T], U]) -> Ok[U]:
        return Ok(fn(self.value))

    def bind(self, fn: Callable[[T], Ok[U] | Err[E]]) -> Ok[U] | Err[E]:
        return fn(self.value)

    def and_then(self, fn: Callable[[T], Ok[U] | Err[E]]) -> Ok[U] | Err[E]:
        return fn(self.value)

    def map_err(self, fn: Callable[[E], F]) -> Ok[T]:
        del fn
        return self


@dataclass(frozen=True, slots=True)
class Err(Generic[E]):
    """Failure or contract-refusal ROP result branch."""

    error: E
    refusal: bool = False

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Err):
            return False
        return self.refusal == other.refusal and _exact_typed_equal(self.error, other.error)

    def is_ok(self) -> bool:
        return False

    def is_err(self) -> bool:
        return True

    def is_refusal(self) -> bool:
        return self.refusal

    def map(self, fn: Callable[[T], U]) -> Err[E]:
        del fn
        return self

    def bind(self, fn: Callable[[T], Ok[U] | Err[E]]) -> Err[E]:
        del fn
        return self

    def and_then(self, fn: Callable[[T], Ok[U] | Err[E]]) -> Err[E]:
        del fn
        return self

    def map_err(self, fn: Callable[[E], F]) -> Err[F]:
        return Err(error=fn(self.error), refusal=self.refusal)


Result = Ok[T] | Err[E]


@dataclass(frozen=True, slots=True)
class LandauReceipt:
    """Evidence-bound Landau Theoretical Minimum self-gate receipt."""

    claim_id: str
    invariant: str
    boundary: str
    witness: str
    falsifier: str
    status: GateStatus
    passed: bool
    observations_checked: int
    observed_value: float | None
    tolerance: float | None
    evidence_kind: EvidenceKind
    input_summary: str
    assumptions: tuple[str, ...] = ()
    authority_effect: Literal["None"] = "None"

    def __post_init__(self) -> None:
        if self.status not in ("PASS", "FAIL", "NOT_RUN"):
            raise ValueError(f"Invalid LandauReceipt status: {self.status!r}")
        if self.passed != (self.status == "PASS"):
            raise ValueError(
                f"passed={self.passed} inconsistent with status={self.status!r}"
            )
        if isinstance(self.observations_checked, bool) or self.observations_checked < 0:
            raise ValueError("observations_checked must be a non-negative int")
        if self.status == "PASS" and self.observations_checked == 0:
            raise ValueError("status='PASS' requires observations_checked >= 1")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, LandauReceipt):
            return False
        return (
            self.claim_id,
            self.invariant,
            self.boundary,
            self.witness,
            self.falsifier,
            self.status,
            self.passed,
            self.observations_checked,
            self.observed_value,
            self.tolerance,
            self.evidence_kind,
            self.input_summary,
            self.assumptions,
            self.authority_effect,
        ) == (
            other.claim_id,
            other.invariant,
            other.boundary,
            other.witness,
            other.falsifier,
            other.status,
            other.passed,
            other.observations_checked,
            other.observed_value,
            other.tolerance,
            other.evidence_kind,
            other.input_summary,
            other.assumptions,
            other.authority_effect,
        )


class DerivationStep(Protocol[T]):
    """Extensible protocol for pure finite derivation steps."""

    @property
    def step_id(self) -> str: ...

    def run(self) -> Result[T, DomainError]: ...


def guard_int(
    value: object, name: str, *, min_val: int | None = None
) -> Result[int, DomainError]:
    """Validate that value is a strict int (rejecting bool) above min_val."""
    if isinstance(value, bool) or not isinstance(value, int):
        return Err(
            DomainError(
                "INVALID_INT_TYPE",
                f"{name} must be int (not bool), got {type(value).__name__}",
            ),
            refusal=True,
        )
    if min_val is not None and value < min_val:
        return Err(
            DomainError("INT_OUT_OF_RANGE", f"{name}={value} < {min_val}"),
            refusal=True,
        )
    return Ok(value)


def guard_finite_float(value: object, name: str) -> Result[float, DomainError]:
    """Validate that value is a finite real number (rejecting bool, NaN, and Inf)."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return Err(
            DomainError(
                "INVALID_FLOAT_TYPE",
                f"{name} must be real number (not bool), got {type(value).__name__}",
            ),
            refusal=True,
        )
    fval = float(value)
    if not math.isfinite(fval):
        return Err(
            DomainError("NON_FINITE_FLOAT", f"{name}={fval} must be finite"),
            refusal=True,
        )
    return Ok(fval)


def guard_nonnegative_float(value: object, name: str) -> Result[float, DomainError]:
    """Validate that value is a finite non-negative number (rejecting bool)."""
    res = guard_finite_float(value, name)
    if isinstance(res, Err):
        return res
    if res.value < 0.0:
        return Err(
            DomainError("NEGATIVE_FLOAT", f"{name}={res.value} must be >= 0"),
            refusal=True,
        )
    return res


def guard_positive_float(value: object, name: str) -> Result[float, DomainError]:
    """Validate that value is a finite positive number (rejecting bool)."""
    res = guard_finite_float(value, name)
    if isinstance(res, Err):
        return res
    if res.value <= 0.0:
        return Err(
            DomainError("NON_POSITIVE_FLOAT", f"{name}={res.value} must be finite and > 0"),
            refusal=True,
        )
    return res


__all__ = [
    "DerivationStep",
    "DomainError",
    "Err",
    "EvidenceKind",
    "GateStatus",
    "LandauReceipt",
    "Ok",
    "Result",
    "guard_finite_float",
    "guard_int",
    "guard_nonnegative_float",
    "guard_positive_float",
]
