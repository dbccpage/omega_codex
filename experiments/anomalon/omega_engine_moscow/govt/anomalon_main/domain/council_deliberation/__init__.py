from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .session_status import SessionStatus
    from .council_role import CouncilRole
    from .resolution_decree import ResolutionDecree
    from .deliberation_session import DeliberationSession

__all__ = ['SessionStatus', 'CouncilRole', 'ResolutionDecree', 'DeliberationSession']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'SessionStatus': ('.session_status', 'SessionStatus'),
    'CouncilRole': ('.council_role', 'CouncilRole'),
    'ResolutionDecree': ('.resolution_decree', 'ResolutionDecree'),
    'DeliberationSession': ('.deliberation_session', 'DeliberationSession'),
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
