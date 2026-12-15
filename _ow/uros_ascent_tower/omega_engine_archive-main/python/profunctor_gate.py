"""
--- yaml
title: profunctor_gate
file_name: profunctor_gate.py
file_location: ~/anomalon/anomalon_kernel/gates/
status: Mature
invariance_level: Tier 1
logic_system: Profunctor / Topos
substrate: Python
---
"""

from __future__ import annotations

from typing import Callable, Generic, TypeVar

A = TypeVar("A")
S = TypeVar("S")
C = TypeVar("C")
T = TypeVar("T")


def _identity(x: T) -> T:
    return x


class ProfunctorGate(Generic[A, S]):
    """Gate from artifact to score; supports dimap(lmap, rmap) for composition."""

    __slots__ = ("_run",)

    def __init__(self, run: Callable[[A], S]) -> None:
        self._run = run

    def run(self, artifact: A) -> S:
        """Run the gate on an artifact; returns score."""
        return self._run(artifact)

    def dimap(
        self,
        lmap: Callable[[C], A],
        rmap: Callable[[S], T],
    ) -> ProfunctorGate[C, T]:
        """Pre-process input with lmap, post-process output with rmap."""
        return ProfunctorGate(lambda c: rmap(self._run(lmap(c))))

    def lmap(self, f: Callable[[C], A]) -> ProfunctorGate[C, S]:
        """Adapt input only (rmap = id)."""
        return self.dimap(f, _identity)

    def rmap(self, g: Callable[[S], T]) -> ProfunctorGate[A, T]:
        """Adapt output only (lmap = id)."""
        return self.dimap(_identity, g)
