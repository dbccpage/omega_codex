"""Pure records for the governance digest. No I/O."""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .apply_outcome import ApplyOutcome
    from .constants import (
        KNOWN_LOCATOR_MODES,
        KNOWN_OUTCOME_STATUSES,
        REQUIRED_FRONTMATTER,
        is_valid_sha256,
        validate_sha256,
    )
    from .corpus_snapshot import CorpusSnapshot, GovernanceCorpus
    from .edit_locator import EditLocator
    from .finding import Finding
    from .indexed_file import IndexedFile
    from .pattern_document import PatternDoc, PatternDocument
    from .proposal import Proposal
    from .repair_spec import RepairSpec
    from .text_document import TextDoc, TextDocument

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "ApplyOutcome": (".apply_outcome", "ApplyOutcome"),
    "CorpusSnapshot": (".corpus_snapshot", "CorpusSnapshot"),
    "EditLocator": (".edit_locator", "EditLocator"),
    "Finding": (".finding", "Finding"),
    "GovernanceCorpus": (".corpus_snapshot", "GovernanceCorpus"),
    "IndexedFile": (".indexed_file", "IndexedFile"),
    "KNOWN_LOCATOR_MODES": (".constants", "KNOWN_LOCATOR_MODES"),
    "KNOWN_OUTCOME_STATUSES": (".constants", "KNOWN_OUTCOME_STATUSES"),
    "PatternDoc": (".pattern_document", "PatternDoc"),
    "PatternDocument": (".pattern_document", "PatternDocument"),
    "Proposal": (".proposal", "Proposal"),
    "REQUIRED_FRONTMATTER": (".constants", "REQUIRED_FRONTMATTER"),
    "RepairSpec": (".repair_spec", "RepairSpec"),
    "TextDoc": (".text_document", "TextDoc"),
    "TextDocument": (".text_document", "TextDocument"),
    "is_valid_sha256": (".constants", "is_valid_sha256"),
    "validate_sha256": (".constants", "validate_sha256"),
}

__all__ = [
    "ApplyOutcome",
    "CorpusSnapshot",
    "EditLocator",
    "Finding",
    "GovernanceCorpus",
    "IndexedFile",
    "KNOWN_LOCATOR_MODES",
    "KNOWN_OUTCOME_STATUSES",
    "PatternDoc",
    "PatternDocument",
    "Proposal",
    "REQUIRED_FRONTMATTER",
    "RepairSpec",
    "TextDoc",
    "TextDocument",
    "is_valid_sha256",
    "validate_sha256",
]


def __getattr__(name: str) -> Any:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module_name, attribute = _EXPORTS[name]
    module = import_module(module_name, __name__)
    value = getattr(module, attribute) if attribute is not None else module
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
