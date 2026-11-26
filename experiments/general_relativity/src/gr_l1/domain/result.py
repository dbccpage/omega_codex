"""Railway-Oriented Programming Result and DomainError primitives for gr_l1.

Pure Python standard library only. AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Generic, TypeVar

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")
F = TypeVar("F")


@dataclass(frozen=True, slots=True)
class DomainError:
    """Typed domain failure or refusal descriptor."""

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
        return bool(self.value == other.value)

    def is_ok(self) -> bool:
        return True

    def is_err(self) -> bool:
        return False

    def is_refusal(self) -> bool:
        return False

    def map(self, fn: Callable[[T], U]) -> Ok[U]:
        return Ok(fn(self.value))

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
        return bool((self.error, self.refusal) == (other.error, other.refusal))

    def is_ok(self) -> bool:
        return False

    def is_err(self) -> bool:
        return True

    def is_refusal(self) -> bool:
        return self.refusal

    def map(self, fn: Callable[[T], U]) -> Err[E]:
        del fn
        return self

    def and_then(self, fn: Callable[[T], Ok[U] | Err[E]]) -> Err[E]:
        del fn
        return self

    def map_err(self, fn: Callable[[E], F]) -> Err[F]:
        return Err(error=fn(self.error), refusal=self.refusal)


Result = Ok[T] | Err[E]

__all__ = ["DomainError", "Err", "Ok", "Result"]

