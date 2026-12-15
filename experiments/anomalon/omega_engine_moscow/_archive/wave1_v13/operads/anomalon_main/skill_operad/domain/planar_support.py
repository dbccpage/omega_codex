from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, List, Optional, Tuple
from .errors import DomainError
from .evidence import EMPTY, Residual

Color = str


def _is_pure_identity(op: ColoredOp, color: Color) -> bool:
    return (
        op.arity == 1
        and op.source_colors[0] == color
        and (op.target_color == color)
        and op.residual.is_empty
        and op._identity
    )


def identity(color: Color, name: Optional[str] = None) -> ColoredOp:
    from .colored_op import ColoredOp

    def id_body(value: object) -> Tuple[object, Residual]:
        return (value, EMPTY)

    result = ColoredOp(
        name=name or f"id_{color}",
        source_colors=(color,),
        target_color=color,
        residual=EMPTY,
        body=id_body,
    )
    object.__setattr__(result, "_identity", True)
    return result


def nullary(color: Color, value: object, name: Optional[str] = None) -> ColoredOp:
    from .colored_op import ColoredOp

    def const_body() -> Tuple[object, Residual]:
        return (value, EMPTY)

    return ColoredOp(
        name=name or f"const_{color}",
        source_colors=(),
        target_color=color,
        residual=EMPTY,
        body=const_body,
    )


def formal_compose(outer: ColoredOp, *children: Term) -> Term:
    from .term import Term

    return Term(op=outer, children=children)


def receipt_to_residual(receipt: object) -> Residual:
    residual_strs = tuple(getattr(receipt, "residual", ()) or ())
    unverified = tuple(getattr(receipt, "unverified_claims", ()) or ())
    witnesses = tuple(getattr(receipt, "witnesses_found", ()) or ())
    if witnesses:
        risk = 1.0
    elif residual_strs or unverified:
        risk = 0.7
    else:
        risk = 0.0
    return Residual(obligations=residual_strs + unverified, risk=risk)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .colored_op import ColoredOp
    from .term import Term
