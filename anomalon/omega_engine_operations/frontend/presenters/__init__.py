"""Presentation adapters and views for operations CLI frontend. AuthorityEffect: None."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .claim_id_bijection_presenter import ClaimIdBijectionPresenter
    from .cli_view import CliView
    from .rc_receipt_presenter import RcReceiptPresenter

__all__ = ['ClaimIdBijectionPresenter', 'CliView', 'RcReceiptPresenter']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'ClaimIdBijectionPresenter': ('.claim_id_bijection_presenter', 'ClaimIdBijectionPresenter'),
    'CliView': ('.cli_view', 'CliView'),
    'RcReceiptPresenter': ('.rc_receipt_presenter', 'RcReceiptPresenter'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
