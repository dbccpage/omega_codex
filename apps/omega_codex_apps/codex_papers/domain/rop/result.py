"""Stable public surface for the single canonical Result implementation."""

from __future__ import annotations

from typing import Any, Callable, Iterable, List, Tuple, TypeVar, Union, cast

from .err import Err
from .ok import Ok
from .refusal import Refusal

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")


class _ResultMeta(type):
    def __instancecheck__(cls, instance: Any) -> bool:
        return isinstance(instance, (Ok, Err))

    def __subclasscheck__(cls, subclass: type) -> bool:
        return issubclass(subclass, (Ok, Err))

    def __getitem__(cls, item: Any) -> Any:
        if isinstance(item, tuple):
            if len(item) == 2:
                return Union[Ok[item[0]], Err[item[1]]]
            elif len(item) == 1:
                return Union[Ok[item[0]], Err]
        return Union[Ok[item], Err]


class Result(metaclass=_ResultMeta):
    """Canonical Railway-Oriented Programming Result type supporting isinstance checks."""


def sequence(results: Iterable[Result[T, E]]) -> Result[Tuple[T, ...], E]:
    """Combine an iterable of Results into a Result containing a tuple of values."""
    values: List[T] = []
    for r in results:
        if r.is_err:
            return cast(Err[E], r)
        values.append(r.unwrap())
    return Ok(tuple(values))


def traverse(items: Iterable[T], function: Callable[[T], Result[U, E]]) -> Result[Tuple[U, ...], E]:
    """Map each item to a Result and accumulate into a tuple."""
    values: List[U] = []
    for item in items:
        r = function(item)
        if r.is_err:
            return cast(Err[E], r)
        values.append(r.unwrap())
    return Ok(tuple(values))


__all__ = ["Err", "Ok", "Refusal", "Result", "sequence", "traverse"]
