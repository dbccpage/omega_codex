from __future__ import annotations

from dataclasses import dataclass
from .colours import ColourSignature
from .errors import OperadAssociativityError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .operation import OperationSignature
from .planar_support import _left_bracketing, _right_bracketing, compose_colour_signatures


@dataclass(frozen=True)
class PlanarTree:
    """Planar rooted tree representing a composite operadic computation."""

    root_op: OperationSignature
    children: tuple[PlanarTree | None, ...] = ()

    @property
    def arity(self) -> int:
        count = 0
        for i, child in enumerate(self.children):
            if child is None:
                count += 1
            else:
                count += child.arity
        return count
