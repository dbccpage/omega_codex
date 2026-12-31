"""Shared value objects: the unknown marker and typed refusals.

Convention used by every artifact this application writes:

- ``"unknown"``: the information may exist but this run could not establish it.
- ``null`` (Python ``None``): the information is known to be absent or not applicable.
- an empty list: known to be empty (for example a file with no imports).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Generic, TypeVar

UNKNOWN = "unknown"

T = TypeVar("T")


@dataclass(frozen=True)
class Refusal:
    """A typed, recoverable refusal. ``code`` is stable; ``detail`` is for people."""

    code: str
    detail: str = ""

    def to_json(self) -> dict:
        return {"code": self.code, "detail": self.detail}


@dataclass(frozen=True)
class Ok(Generic[T]):
    value: T


Result = Ok[T] | Refusal
