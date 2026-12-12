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
from .colored_op import ColoredOp


@dataclass(frozen=True)
class Term:
    op: ColoredOp
    children: Tuple["Term", ...] = ()

    def __post_init__(self) -> None:
        from .arity_mismatch import ArityMismatch
        from .color_mismatch import ColorMismatch

        if len(self.children) != self.op.arity:
            raise ArityMismatch(self.op.arity, len(self.children), self.op.name)
        for i, (child, expected) in enumerate(zip(self.children, self.op.source_colors)):
            if child.op.target_color != expected:
                raise ColorMismatch(i, expected, child.op.target_color, self.op.name, child.op.name)

    @property
    def color(self) -> Color:
        return self.op.target_color

    def evaluate(self) -> Tuple[object, Residual]:
        if self.op.arity == 0:
            return self.op()
        child_vals = []
        total = EMPTY
        for ch in self.children:
            v, r = ch.evaluate()
            child_vals.append(v)
            total = total + r
        result, op_residual = self.op(*child_vals)
        return (result, total + op_residual)
