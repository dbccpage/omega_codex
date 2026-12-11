"""Claim Hygiene Linter Domain (U22).

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .constants import BANNED_LINK_PATTERNS, FORBIDDEN_HYPE_WORDS, HISTORICAL_FENCE_PATTERN
    from .enums import FindingCode, FindingSeverity
    from .value_objects import ClaimBinding, LintFinding, LintReport

__all__ = ['BANNED_LINK_PATTERNS', 'FORBIDDEN_HYPE_WORDS', 'HISTORICAL_FENCE_PATTERN', 'FindingCode', 'FindingSeverity', 'ClaimBinding', 'LintFinding', 'LintReport']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'BANNED_LINK_PATTERNS': ('.constants', 'BANNED_LINK_PATTERNS'),
    'FORBIDDEN_HYPE_WORDS': ('.constants', 'FORBIDDEN_HYPE_WORDS'),
    'HISTORICAL_FENCE_PATTERN': ('.constants', 'HISTORICAL_FENCE_PATTERN'),
    'FindingCode': ('.enums', 'FindingCode'),
    'FindingSeverity': ('.enums', 'FindingSeverity'),
    'ClaimBinding': ('.value_objects', 'ClaimBinding'),
    'LintFinding': ('.value_objects', 'LintFinding'),
    'LintReport': ('.value_objects', 'LintReport'),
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
