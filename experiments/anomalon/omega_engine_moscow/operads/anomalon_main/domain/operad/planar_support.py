from __future__ import annotations

from dataclasses import dataclass
from .colours import ColourSignature
from .errors import (
    ArityMismatchError,
    IllTypedCompositionError,
    OperadAssociativityError,
    OperadDomainError,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .operation import OperationSignature


def compose_colour_signatures(
    f: ColourSignature, g: ColourSignature, index: int
) -> Result[ColourSignature, OperadDomainError]:
    """The colour signature of ``f o_index g``, or a typed refusal.

    Admissible exactly when ``0 <= index < arity(f)`` and ``g``'s target is the
    colour ``f`` expects at ``index``. The composite consumes ``f``'s inputs with
    position ``index`` replaced, in place, by all of ``g``'s inputs, and produces
    ``f``'s target.
    """
    if type(index) is not int:
        return Err(
            ArityMismatchError(
                "INDEX_TYPE_INVALID",
                f"index must be an exact int, got {type(index).__name__}",
            )
        )
    if not 0 <= index < f.arity:
        return Err(
            ArityMismatchError(
                "INDEX_OUT_OF_BOUNDS",
                f"index {index} out of bounds for arity {f.arity}",
            )
        )
    if g.target != f.source[index]:
        return Err(
            IllTypedCompositionError(
                "ILL_TYPED_COMPOSITION",
                f"composition ill-typed at {index}: expected {f.source[index]}, got {g.target}",
            )
        )
    return Ok(
        ColourSignature(source=f.source[:index] + g.source + f.source[index + 1 :], target=f.target)
    )


def _left_bracketing(
    f: ColourSignature, g: ColourSignature, h: ColourSignature, i: int, j: int
) -> Result[ColourSignature, OperadDomainError]:
    """``(f o_i g) o_{i+j} h``: after ``g`` is spliced in at ``i``, ``g``'s
    input ``j`` sits at position ``i + j`` of the composite."""
    return compose_colour_signatures(f, g, i).bind(
        lambda fg: compose_colour_signatures(fg, h, i + j)
    )


def _right_bracketing(
    f: ColourSignature, g: ColourSignature, h: ColourSignature, i: int, j: int
) -> Result[ColourSignature, OperadDomainError]:
    """``f o_i (g o_j h)``."""
    return compose_colour_signatures(g, h, j).bind(lambda gh: compose_colour_signatures(f, gh, i))
