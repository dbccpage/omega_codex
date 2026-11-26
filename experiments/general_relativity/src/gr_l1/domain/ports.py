"""Domain port protocols for trace sinks and exact-rational quotient solvers.

Pure Python standard library only. AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
from typing import Any, Protocol


class TraceSink(Protocol):
    """Output port for emitting structured DDA trace records."""

    def emit(self, record: Mapping[str, object]) -> None: ...


class ExactQuotientPort(Protocol):
    """Port for pluggable exact-rational L1 quotient solvers (Python or Rust)."""

    def solve_exact_l1_quotient(
        self,
        omega: Sequence[Fraction],
        d0: Sequence[Sequence[Fraction]],
    ) -> Any: ...


__all__ = ["ExactQuotientPort", "TraceSink"]

