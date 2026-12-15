from __future__ import annotations
from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar

try:
    from .coloured_operad import AntiMorphism, Residual, Witness, EMPTY
except (ImportError, ValueError):
    from coloured_operad import AntiMorphism, Residual, Witness, EMPTY
from .hott_support import T, U, identity_path, refl, transport, transport_along_path
from .path import Path


@dataclass(frozen=True)
class Homotopy2Cell(Generic[T]):
    """
    A 2-cell alpha : p => q between two parallel 1-cells p, q : source = target.
    Witnesses that path p and path q are homotopic (both valid and agree on boundary).
    """

    name: str
    source_path: Path[T]
    target_path: Path[T]
    residual: Residual = field(default_factory=lambda: EMPTY)

    def __post_init__(self) -> None:
        if (
            self.source_path.source != self.target_path.source
            or self.source_path.target != self.target_path.target
        ):
            raise ValueError(
                f"Boundary mismatch for 2-cell {self.name!r}: p: {self.source_path.source} -> {self.source_path.target} vs q: {self.target_path.source} -> {self.target_path.target}"
            )

    @property
    def is_valid(self) -> bool:
        return self.source_path.is_valid and self.target_path.is_valid

    def compose_vertical(self, other: Homotopy2Cell[T]) -> Homotopy2Cell[T]:
        """
        Vertical composition of 2-cells:
        If self : p => q and other : q => r, then self.compose_vertical(other) : p => r.
        """
        if self.target_path != other.source_path:
            raise ValueError("Vertical composition target-source path mismatch")
        return Homotopy2Cell(
            name=f"({other.name} ∘_v {self.name})",
            source_path=self.source_path,
            target_path=other.target_path,
            residual=self.residual.absorb(other.residual),
        )

    def compose_horizontal(self, other: Homotopy2Cell[T]) -> Homotopy2Cell[T]:
        """
        Horizontal composition (whisker / tensor) of 2-cells:
        If self : p1 => q1 and other : p2 => q2 with p1.target == p2.source,
        then self.compose_horizontal(other) : (p1 @ p2) => (q1 @ q2).
        """
        p_comp = self.source_path.concat(other.source_path)
        q_comp = self.target_path.concat(other.target_path)
        return Homotopy2Cell(
            name=f"({self.name} ∘_h {other.name})",
            source_path=p_comp,
            target_path=q_comp,
            residual=self.residual.absorb(other.residual),
        )
