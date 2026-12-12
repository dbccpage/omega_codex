"""Shared Kernel: Value object parsing codes and refusals.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class ValueParseCode(str, Enum):
    """Stable refusal codes for untrusted value-object wire input."""

    TYPE = "TYPE"
    FORMAT = "FORMAT"
    TOO_LONG = "TOO_LONG"


@dataclass(frozen=True)
class ValueParseRefusal:
    """Bounded diagnostic returned when a wire value is not admitted."""

    code: ValueParseCode
    message: str


__all__ = ["ValueParseCode", "ValueParseRefusal"]
