"""Railway-Oriented Programming Result, Ok, Err, and Refusal types."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from enum import StrEnum
from typing import Generic, NoReturn, TypeVar

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")
F = TypeVar("F")


class StudioErrorCode(StrEnum):
    """Typed refusal codes for Codex Studio domain and infrastructure."""

    INVALID_DAG_ID = "INVALID_DAG_ID"
    INVALID_SHA256 = "INVALID_SHA256"
    INVALID_STAGE_KEY = "INVALID_STAGE_KEY"
    INVALID_BUCKET_CODE = "INVALID_BUCKET_CODE"
    INVALID_EDGE_KIND = "INVALID_EDGE_KIND"
    INVALID_READINESS_COLOR = "INVALID_READINESS_COLOR"
    INVALID_CLOSURE_INPUT = "INVALID_CLOSURE_INPUT"
    CYCLE_DETECTED = "CYCLE_DETECTED"
    MISSING_DEPENDENCY = "MISSING_DEPENDENCY"
    SCHEMA_INVARIANT_VIOLATION = "SCHEMA_INVARIANT_VIOLATION"
    PERSISTENCE_ERROR = "PERSISTENCE_ERROR"
    INVALID_CORPUS_PAYLOAD = "INVALID_CORPUS_PAYLOAD"
    DANGLING_EDGE = "DANGLING_EDGE"
    UNKNOWN_TERM_REFERENCE = "UNKNOWN_TERM_REFERENCE"
    UNKNOWN_STATUS_DETAIL = "UNKNOWN_STATUS_DETAIL"
    UNKNOWN_SOURCE_BUCKET = "UNKNOWN_SOURCE_BUCKET"
    ATLAS_READ_ERROR = "ATLAS_READ_ERROR"


@dataclass(frozen=True, slots=True)
class Refusal:
    """Explicit failure carrier replacing silent fallbacks or bare exceptions."""

    code: StudioErrorCode
    message: str
    subject: str = ""
    details: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.code, StudioErrorCode):
            raise TypeError(f"code must be StudioErrorCode, got {type(self.code).__name__}")
        if not self.message:
            raise ValueError("Refusal.message must be non-empty")


class _ResultMeta(type):
    """Prevent direct instantiation of the abstract Result base class."""

    def __call__(cls, *args: object, **kwargs: object) -> object:
        if cls is Result:
            raise TypeError("Result cannot be instantiated directly; use Ok(...) or Err(...).")
        return super().__call__(*args, **kwargs)


class Result(Generic[T, E], metaclass=_ResultMeta):
    """Disjoint union representing either Ok(value) or Err(error)."""

    @property
    def is_ok(self) -> bool:
        return isinstance(self, Ok)

    @property
    def is_err(self) -> bool:
        return isinstance(self, Err)

    def unwrap(self) -> T:
        raise NotImplementedError

    def unwrap_err(self) -> E:
        raise NotImplementedError

    def map(self, fn: Callable[[T], U]) -> Result[U, E]:
        raise NotImplementedError

    def map_err(self, fn: Callable[[E], F]) -> Result[T, F]:
        raise NotImplementedError

    def bind(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        raise NotImplementedError

    def and_then(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        return self.bind(fn)

    def recover(self, fn: Callable[[E], T]) -> T:
        raise NotImplementedError


@dataclass(frozen=True, slots=True)
class Ok(Result[T, E]):
    """Success branch of Result."""

    value: T

    def unwrap(self) -> T:
        return self.value

    def unwrap_err(self) -> NoReturn:
        raise ValueError(f"Called unwrap_err() on Ok({self.value!r})")

    def map(self, fn: Callable[[T], U]) -> Result[U, E]:
        return Ok(fn(self.value))

    def map_err(self, fn: Callable[[E], F]) -> Result[T, F]:
        return Ok(self.value)

    def bind(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        return fn(self.value)

    def recover(self, fn: Callable[[E], T]) -> T:
        return self.value


@dataclass(frozen=True, slots=True)
class Err(Result[T, E]):
    """Failure branch of Result."""

    error: E

    def unwrap(self) -> NoReturn:
        raise ValueError(f"Called unwrap() on Err({self.error!r})")

    def unwrap_err(self) -> E:
        return self.error

    def map(self, fn: Callable[[T], U]) -> Result[U, E]:
        return Err(self.error)

    def map_err(self, fn: Callable[[E], F]) -> Result[T, F]:
        return Err(fn(self.error))

    def bind(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        return Err(self.error)

    def recover(self, fn: Callable[[E], T]) -> T:
        return fn(self.error)


def sequence(results: Iterable[Result[T, E]]) -> Result[tuple[T, ...], E]:
    """Fold an iterable of Results into a tuple, halting on the first Err."""
    collected: list[T] = []
    for item in results:
        if isinstance(item, Err):
            return Err(item.error)
        collected.append(item.unwrap())
    return Ok(tuple(collected))


def traverse(items: Iterable[T], fn: Callable[[T], Result[U, E]]) -> Result[tuple[U, ...], E]:
    """Apply fn to every item and collect values, halting on the first Err."""
    return sequence(fn(item) for item in items)

