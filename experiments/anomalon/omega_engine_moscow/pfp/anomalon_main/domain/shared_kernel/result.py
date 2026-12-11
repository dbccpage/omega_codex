"""Railway-Oriented Programming (ROP) result monad and domain error primitives.

Zero host I/O, zero external framework imports.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Callable, Generic, NoReturn, Optional, Sequence, Tuple, TypeVar

T = TypeVar("T")
E = TypeVar("E")
U = TypeVar("U")
E2 = TypeVar("E2")


class _BoolCallable:
    """Boolean proxy supporting both property inspection and callable invocation."""

    __slots__ = ("_val",)

    def __init__(self, val: bool) -> None:
        self._val = bool(val)

    def __bool__(self) -> bool:
        return self._val

    def __call__(self) -> bool:
        return self._val

    def __eq__(self, other: object) -> bool:
        if isinstance(other, bool):
            return self._val == other
        if isinstance(other, _BoolCallable):
            return self._val == other._val
        return False

    def __repr__(self) -> str:
        return str(self._val)


class ResultError(ValueError):
    """Exception raised when attempting an unsafe unwrap on a Failure or Refusal."""


class TerminalStatus(str, Enum):
    """PFP Canonical terminal statuses."""

    EXACT = "Exact"
    STABILIZED_SURVIVOR = "StabilizedSurvivor"
    OPEN_OBSTRUCTION = "OpenObstruction"
    REFUSED = "Refused"
    VERIFIED = "Verified"
    VERIFIED_WITH_RESIDUALS = "VerifiedWithResiduals"
    BLOCKED_BY_EVIDENCE = "BlockedByEvidence"
    NEEDS_EXTERNAL_ORACLE = "NeedsExternalOracle"
    BUDGET_EXHAUSTED = "BudgetExhausted"
    INFRASTRUCTURE_FAILURE = "InfrastructureFailure"


class RefusalCode(str, Enum):
    """PFP Canonical typed refusal codes."""

    ENUMERATION_LIMIT_EXCEEDED = "ENUMERATION_LIMIT_EXCEEDED"
    MAP_UNDEFINED = "MAP_UNDEFINED"
    CARRIER_REGRESS = "CARRIER_REGRESS"
    NILPOTENCY_BROKEN = "NILPOTENCY_BROKEN"
    DUALITY_GAP_NONZERO = "DUALITY_GAP_NONZERO"
    SYNTAX_VIOLATION = "SYNTAX_VIOLATION"
    POLICY_VIOLATION = "POLICY_VIOLATION"
    CELL_BOUND_EXCEEDED = "CELL_BOUND_EXCEEDED"
    HOMOLOGY_CYCLE_OBSTRUCTION = "HOMOLOGY_CYCLE_OBSTRUCTION"
    TORSION_OBSTRUCTION = "TORSION_OBSTRUCTION"
    NON_INTEGRAL_BOUNDARY = "NON_INTEGRAL_BOUNDARY"
    SCHEMA_VIOLATION = "SCHEMA_VIOLATION"
    GATE_REJECTED = "GATE_REJECTED"
    UNFILLED_SLOTS = "UNFILLED_SLOTS"
    MISSING_GOVERNANCE = "MISSING_GOVERNANCE"
    BYTE_BUDGET_EXCEEDED = "BYTE_BUDGET_EXCEEDED"
    PARSER_ERROR = "PARSER_ERROR"
    UNKNOWN_STAGE = "UNKNOWN_STAGE"
    UNKNOWN_MODE = "UNKNOWN_MODE"
    INFRASTRUCTURE_FAILURE = "INFRASTRUCTURE_FAILURE"
    UNKNOWN_DEMO = "UNKNOWN_DEMO"
    HOST_VERIFIER_UNAVAILABLE = "HOST_VERIFIER_UNAVAILABLE"
    HOST_CHECK_FAILED = "HOST_CHECK_FAILED"
    MISSING_ATTESTATION = "MISSING_ATTESTATION"
    CATALOG_UNAVAILABLE = "CATALOG_UNAVAILABLE"
    TYPING_VIOLATION = "TYPING_VIOLATION"
    CRYPTOGRAPHIC_BINDING_FAILURE = "CRYPTOGRAPHIC_BINDING_FAILURE"
    UNEARNED_VERDICT = "UNEARNED_VERDICT"

    SINGULAR_SYSTEM_OBSTRUCTION = "SINGULAR_SYSTEM_OBSTRUCTION"
    MISSING_PREMISE = "MISSING_PREMISE"
    SIGN_INVERSION = "SIGN_INVERSION"
    ARITHMETIC_ERROR = "ARITHMETIC_ERROR"
    COMPOSITE_INCLUSION = "COMPOSITE_INCLUSION"
    ORDERING_VIOLATION = "ORDERING_VIOLATION"
    BOUNDARY_OMISSION = "BOUNDARY_OMISSION"
    INVALID_VERDICT_VALUE = "INVALID_VERDICT_VALUE"
    DEDUCTION_MISMATCH = "DEDUCTION_MISMATCH"
    PREMISE_COUNT_MISMATCH = "PREMISE_COUNT_MISMATCH"
    UNGROUNDED_HALLUCINATION = "UNGROUNDED_HALLUCINATION"
    MISSING_EPISTEMIC_GROUNDING = "MISSING_EPISTEMIC_GROUNDING"
    DETERMINANT_SIGN_FLIP = "DETERMINANT_SIGN_FLIP"


@dataclass(frozen=True)
class DomainError:
    """Typed domain error for ROP failure tracks."""

    code: RefusalCode
    message: str
    stage: Optional[int] = None
    gate_name: Optional[str] = None
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        if not isinstance(other, DomainError):
            return False
        return (
            self.code == other.code
            and self.message == other.message
            and self.stage == other.stage
            and self.gate_name == other.gate_name
            and self.authority_effect == other.authority_effect
        )


class Result(Generic[T, E]):
    """Abstract base class and factory for Railway-Oriented Programming (ROP) Result."""

    @classmethod
    def ok(cls, val: T) -> Result[T, E]:
        return Success(val)

    @classmethod
    def err(cls, error: E) -> Result[T, E]:
        return Failure(error)

    @property
    def is_ok(self) -> _BoolCallable:
        raise NotImplementedError

    @property
    def is_err(self) -> _BoolCallable:
        raise NotImplementedError

    @property
    def is_refusal(self) -> _BoolCallable:
        raise NotImplementedError

    @property
    def is_success(self) -> bool:
        raise NotImplementedError

    @property
    def is_failure(self) -> bool:
        raise NotImplementedError

    @property
    def value(self) -> Optional[T]:
        raise NotImplementedError

    @property
    def error(self) -> Optional[E]:
        raise NotImplementedError

    @property
    def refusal(self) -> Optional[E]:
        raise NotImplementedError

    def unwrap(self) -> T:
        raise NotImplementedError

    def unwrap_err(self) -> E:
        raise NotImplementedError

    def unwrap_or(self, default: Any) -> Any:
        raise NotImplementedError

    def map(self, fn: Callable[[T], U]) -> Result[U, E]:
        raise NotImplementedError

    def map_err(self, fn: Callable[[E], U]) -> Result[T, U]:
        raise NotImplementedError

    def bind(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        raise NotImplementedError

    def and_then(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        return self.bind(fn)


@dataclass(frozen=True, slots=True, eq=False)
class Success(Result[T, Any]):
    """Successful computation track holding a value of type T."""

    _value: T

    def __init__(self, value: T) -> None:
        object.__setattr__(self, "_value", value)

    @property
    def value(self) -> T:
        return self._value

    @property
    def error(self) -> None:
        return None

    @property
    def refusal(self) -> None:
        return None

    @property
    def is_ok(self) -> _BoolCallable:
        return _BoolCallable(True)

    @property
    def is_err(self) -> _BoolCallable:
        return _BoolCallable(False)

    @property
    def is_refusal(self) -> _BoolCallable:
        return _BoolCallable(False)

    @property
    def is_success(self) -> bool:
        return True

    @property
    def is_failure(self) -> bool:
        return False

    def unwrap(self) -> T:
        return self._value

    def unwrap_err(self) -> NoReturn:
        raise ResultError("Called unwrap_err on Ok")

    def unwrap_or(self, default: Any) -> T:
        return self._value

    def map(self, fn: Callable[[T], U]) -> Result[U, Any]:
        return Success(fn(self._value))

    def map_err(self, fn: Callable[[Any], Any]) -> Result[T, Any]:
        return self

    def bind(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        return fn(self._value)

    def and_then(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        return self.bind(fn)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, Success):
            return self._value == other._value
        return False

    def __hash__(self) -> int:
        return hash((Success, self._value))

    def __repr__(self) -> str:
        return f"Ok({self._value!r})"


@dataclass(frozen=True, slots=True, eq=False)
class Failure(Result[Any, E]):
    """Failure computation track holding an error of type E."""

    _error: E

    def __init__(self, error: E) -> None:
        object.__setattr__(self, "_error", error)

    @property
    def value(self) -> None:
        return None

    @property
    def error(self) -> E:
        return self._error

    @property
    def refusal(self) -> None:
        return None

    @property
    def is_ok(self) -> _BoolCallable:
        return _BoolCallable(False)

    @property
    def is_err(self) -> _BoolCallable:
        return _BoolCallable(True)

    @property
    def is_refusal(self) -> _BoolCallable:
        return _BoolCallable(False)

    @property
    def is_success(self) -> bool:
        return False

    @property
    def is_failure(self) -> bool:
        return True

    def unwrap(self) -> NoReturn:
        raise ResultError(f"Called unwrap on Err: {self._error}")

    def unwrap_err(self) -> E:
        return self._error

    def unwrap_or(self, default: U) -> U:
        return default

    def map(self, fn: Callable[[Any], Any]) -> Result[Any, E]:
        return self

    def map_err(self, fn: Callable[[E], U]) -> Result[Any, U]:
        return Failure(fn(self._error))

    def bind(self, fn: Callable[[Any], Result[Any, Any]]) -> Result[Any, E]:
        return self

    def and_then(self, fn: Callable[[Any], Result[Any, Any]]) -> Result[Any, E]:
        return self

    def __eq__(self, other: object) -> bool:
        if isinstance(other, Failure) and not isinstance(other, Refusal):
            return self._error == other._error
        return False

    def __hash__(self) -> int:
        return hash((Failure, self._error))

    def __repr__(self) -> str:
        return f"Err({self._error!r})"


@dataclass(frozen=True, slots=True, eq=False)
class Refusal(Result[Any, E]):
    """Typed domain refusal for boundary violations and unadmitted requests."""

    _refusal: E

    def __init__(self, refusal: E) -> None:
        object.__setattr__(self, "_refusal", refusal)

    @property
    def value(self) -> None:
        return None

    @property
    def refusal(self) -> E:
        return self._refusal

    @property
    def error(self) -> E:
        return self._refusal

    @property
    def is_ok(self) -> _BoolCallable:
        return _BoolCallable(False)

    @property
    def is_err(self) -> _BoolCallable:
        return _BoolCallable(True)

    @property
    def is_refusal(self) -> _BoolCallable:
        return _BoolCallable(True)

    @property
    def is_success(self) -> bool:
        return False

    @property
    def is_failure(self) -> bool:
        return True

    def unwrap(self) -> NoReturn:
        raise ResultError(f"Called unwrap on Refusal: {self._refusal}")

    def unwrap_err(self) -> E:
        return self._refusal

    def unwrap_refusal(self) -> E:
        return self._refusal

    def map_err(self, fn: Callable[[E], U]) -> Result[Any, U]:
        return Refusal(fn(self._refusal))

    def __eq__(self, other: object) -> bool:
        if isinstance(other, Refusal):
            return self._refusal == other._refusal
        return False

    def __hash__(self) -> int:
        return hash((Refusal, self._refusal))

    def __repr__(self) -> str:
        return f"Refusal({self._refusal!r})"


Ok = Success
Err = Failure

ok = Success
err = Failure
refusal = Refusal


def refuse_if(
    condition: bool,
    code: RefusalCode,
    message: str,
    stage: Optional[int] = None,
    gate_name: Optional[str] = None,
) -> Result[bool, DomainError]:
    """Helper creating a typed refusal Result if condition is true."""
    if condition:
        return Failure(
            DomainError(
                code=code,
                message=message,
                stage=stage,
                gate_name=gate_name,
                authority_effect="None",
            )
        )
    return Success(True)


def collect_results(results: Sequence[Result[T, E]]) -> Result[Tuple[T, ...], E]:
    """Short-circuiting collector for a sequence of ROP results."""
    values: list[T] = []
    for r in results:
        if not r.is_ok:
            return Failure(r.unwrap_err())
        values.append(r.unwrap())
    return Success(tuple(values))


@dataclass(frozen=True)
class EvaluationVerdict:
    """Deterministic PFP evaluation verdict emitted by the host gate."""

    packet_id: str
    status: TerminalStatus
    phi1: Fraction
    gamma2: Fraction
    duality_gap: Optional[Fraction]
    evidence_ceiling: str = "LocalReplay"
    authority_effect: str = "None"
    remaining_delta: Tuple[str, ...] = ()
    refusal_code: Optional[RefusalCode] = None


@dataclass(frozen=True)
class GenesisCycleVerdict:
    """Deterministic verdict for Genesis cycle balance."""

    proposal_id: str
    is_balanced: bool
    status: TerminalStatus
    h1_free_rank: int
    torsion_coefficients: Tuple[int, ...]
    invariant_factors: Tuple[int, ...]
    boundary_preimage: Optional[Tuple[int, ...]] = None
    cocycle_witness: Optional[Tuple[int, ...]] = None
    cycle_boundary: Tuple[int, ...] = ()
    evidence_ceiling: str = "ExactIntegerSmithNormalForm"
    authority_effect: str = "None"
    refusal_code: Optional[RefusalCode] = None
    message: str = ""


__all__ = [
    "DomainError",
    "Err",
    "EvaluationVerdict",
    "Failure",
    "GenesisCycleVerdict",
    "Ok",
    "Refusal",
    "RefusalCode",
    "Result",
    "ResultError",
    "Success",
    "TerminalStatus",
    "collect_results",
    "err",
    "ok",
    "refusal",
    "refuse_if",
]
