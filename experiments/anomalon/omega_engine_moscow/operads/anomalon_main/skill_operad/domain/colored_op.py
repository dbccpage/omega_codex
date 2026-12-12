from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, List, Optional, Tuple
from .errors import DomainError
from .evidence import EMPTY, Residual
from .planar_support import (
    Color,
    _is_pure_identity,
    formal_compose,
    identity,
    nullary,
    receipt_to_residual,
)


@dataclass(frozen=True)
class ColoredOp:
    """An operation of a coloured planar multicategory."""

    name: str
    source_colors: Tuple[Color, ...]
    target_color: Color
    body: Callable[..., Tuple[object, Residual]] = field(repr=False, compare=False)
    residual: Residual = EMPTY
    _identity: bool = field(default=False, init=False, repr=False)

    @property
    def arity(self) -> int:
        return len(self.source_colors)

    def __call__(self, *args: object) -> Tuple[object, Residual]:
        from .arity_mismatch import ArityMismatch

        if len(args) != self.arity:
            raise ArityMismatch(self.arity, len(args), self.name)
        result, dyn = self.body(*args)
        return (result, self.residual + dyn)

    def compose(self, *inners: "ColoredOp") -> "ColoredOp":
        from .arity_mismatch import ArityMismatch
        from .color_mismatch import ColorMismatch

        if len(inners) != self.arity:
            raise ArityMismatch(self.arity, len(inners), self.name)
        for i, (inner, expected) in enumerate(zip(inners, self.source_colors)):
            if inner.target_color != expected:
                raise ColorMismatch(i, expected, inner.target_color, self.name, inner.name)
        if self.arity > 0 and all(
            (_is_pure_identity(op, col) for op, col in zip(inners, self.source_colors))
        ):
            return self
        new_residual = EMPTY
        new_sources = tuple((c for op in inners for c in op.source_colors))
        outer = self

        def composed_body(*flat_args_input: object) -> Tuple[object, Residual]:
            from .arity_mismatch import ArityMismatch

            flat_args = flat_args_input
            parts: List[Tuple[object, ...]] = []
            idx = 0
            for op in inners:
                n = op.arity
                parts.append(flat_args[idx : idx + n])
                idx += n
            if idx != len(flat_args):
                raise ArityMismatch(idx, len(flat_args), "composed_body")
            inter: List[object] = []
            total_dyn = EMPTY
            for op, part in zip(inners, parts):
                val, dyn = op(*part)
                inter.append(val)
                total_dyn = total_dyn + dyn
            final, dyn_outer = outer(*inter)
            return (final, total_dyn + dyn_outer)

        if self.arity == 1 and len(inners) == 1:
            name = f"{self.name}∘{inners[0].name}"
        else:
            name = f"({self.name} ∘ {', '.join((op.name for op in inners))})"
        return ColoredOp(
            name=name,
            source_colors=new_sources,
            target_color=self.target_color,
            residual=new_residual,
            body=composed_body,
        )

    def __repr__(self) -> str:
        src = ", ".join(self.source_colors)
        return f"ColoredOp({self.name!r}: ({src}) → {self.target_color})"
