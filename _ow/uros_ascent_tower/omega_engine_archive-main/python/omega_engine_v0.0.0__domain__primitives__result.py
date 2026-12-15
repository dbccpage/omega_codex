"""
--- yaml
title: result
file_name: result.py
file_location: ~/anomalon/anomalon_kernel/domain/
status: Mature
invariance_level: Tier 3
logic_system: Category Theory / DDD
substrate: Python
---
"""

from __future__ import annotations

from collections.abc import Awaitable
from dataclasses import dataclass
from typing import Callable, TypeVar, Generic, Protocol

# Type variables for generic Result
T = TypeVar("T")  # Success value type
E = TypeVar("E")  # Error value type
U = TypeVar("U")  # Mapped value type
V = TypeVar("V")  # Mapped error type

class Monad(Protocol[T]):
    def bind(self, f: Callable[[T], Monad[U]]) -> Monad[U]: ...
    @classmethod
    def pure(cls, value: T) -> Monad[T]: ...

class Bifunctor(Protocol[T, E]):
    def bimap(self, f: Callable[[T], U], g: Callable[[E], V]) -> Bifunctor[U, V]: ...

class Result(Monad[T], Bifunctor[T, E]):
    """
    Gap 10: Result implements Catkit Monad Protocol.
    Gap 2: Result implements Bifunctor Protocol.
    """

    @classmethod
    def pure(cls, value: T) -> "Result[T, E]":
        return Ok(value)

    def bind(self, f: Callable[[T], "Result[U, E]"]) -> "Result[U, E]":
        raise NotImplementedError

    def map(self, f: Callable[[T], U]) -> "Result[U, E]":
        raise NotImplementedError

    def map_err(self, f: Callable[[E], V]) -> "Result[T, V]":
        raise NotImplementedError

    def bimap(self, f: Callable[[T], U], g: Callable[[E], V]) -> "Result[U, V]":
        """Gap 2: Transform both sides."""
        if self.is_ok:
            return Ok(f(self.unwrap()))
        else:
            return Err(g(self.unwrap_err()))

    # Monad.ap (Gap 1)
    def ap(self, f: "Result[Callable[[T], U], E]") -> "Result[U, E]":
        if self.is_ok:
            if f.is_ok:
                return Ok(f.unwrap()(self.unwrap()))
            else:
                return Err(f.unwrap_err())
        else:
            return Err(self.unwrap_err())

    @property
    def is_ok(self) -> bool:
        raise NotImplementedError

    @property
    def is_err(self) -> bool:
        raise NotImplementedError

    def unwrap(self) -> T:
        raise NotImplementedError

    def unwrap_err(self) -> E:
        raise NotImplementedError

    def unwrap_or(self, default: T) -> T:
        if self.is_ok:
            return self.unwrap()
        return default

    def unwrap_or_else(self, f: Callable[[E], T]) -> T:
        if self.is_ok:
            return self.unwrap()
        return f(self.unwrap_err())


@dataclass(frozen=True)
class Ok(Result[T, E]):
    """Represents a successful result containing a value."""
    value: T

    @property
    def is_ok(self) -> bool:
        return True

    @property
    def is_err(self) -> bool:
        return False

    def bind(self, f: Callable[[T], "Result[U, E]"]) -> "Result[U, E]":
        return f(self.value)

    def map(self, f: Callable[[T], U]) -> "Result[U, E]":
        return Ok(f(self.value))

    def map_err(self, f: Callable[[E], V]) -> "Result[T, V]":
        return Ok(self.value)  # Type safety: construct new Ok with V type

    def unwrap(self) -> T:
        return self.value

    def unwrap_err(self) -> E:
        raise ValueError(f"Called unwrap_err on Ok: {self.value}")


@dataclass(frozen=True)
class Err(Result[T, E]):
    """Represents a failed result containing an error."""
    error: E

    @property
    def is_ok(self) -> bool:
        return False

    @property
    def is_err(self) -> bool:
        return True

    def bind(self, f: Callable[[T], "Result[U, E]"]) -> "Result[U, E]":
        return self  # Propagate error

    def map(self, f: Callable[[T], U]) -> "Result[U, E]":
        return self

    def map_err(self, f: Callable[[E], V]) -> "Result[T, V]":
        return Err(f(self.error))

    def unwrap(self) -> T:
        raise ValueError(f"Called unwrap on Err: {self.error}")

    def unwrap_err(self) -> E:
        return self.error


# Helpers for functional style (keeping definitions for backward compatibility)
def collect(results: list[Result[T, E]]) -> Result[list[T], E]:
    """Gap 1: This is technically 'sequence'."""
    values: list[T] = []
    for r in results:
        if r.is_err:
            return Err(r.unwrap_err())
        values.append(r.unwrap())
    return Ok(values)

def pipeline(*funcs: Callable[[T], Result[T, E]]) -> Callable[[T], Result[T, E]]:
    """Compose multiple Result-returning functions into a single pipeline.

    Note: The intermediate types are erased across the variadic chain.
    Each function must accept and return the same T for type-safety.
    For heterogeneous chains, use explicit bind() calls instead.
    """
    def composed(initial: T) -> Result[T, E]:
        result: Result[T, E] = Ok(initial)
        for func in funcs:
            result = result.bind(func)
        return result
    return composed


def async_pipeline(
    *funcs: Callable[[T], Awaitable[Result[T, E]]],
) -> Callable[[T], Awaitable[Result[T, E]]]:
    """Compose multiple async Result-returning functions into a single pipeline.

    Same semantics as ``pipeline`` but each step is awaited.
    Short-circuits on the first Err.
    """

    async def composed(initial: T) -> Result[T, E]:
        result: Result[T, E] = Ok(initial)
        for func in funcs:
            if result.is_err:
                return result
            result = await func(result.unwrap())
        return result

    return composed


# Backwards compatibility synonyms
map_result = lambda r, f: r.map(f)
map_err = lambda r, f: r.map_err(f)
bind = lambda r, f: r.bind(f)
is_ok = lambda r: r.is_ok
is_err = lambda r: r.is_err
unwrap_or = lambda r, d: r.unwrap_or(d)

# Aliases for readability
Success = Ok
Failure = Err

__all__ = [
    "Err",
    "Ok",
    "Result",
    "Success",
    "Failure",
    "async_pipeline",
    "bind",
    "collect",
    "is_err",
    "is_ok",
    "map_err",
    "map_result",
    "pipeline",
    "unwrap_or",
]
