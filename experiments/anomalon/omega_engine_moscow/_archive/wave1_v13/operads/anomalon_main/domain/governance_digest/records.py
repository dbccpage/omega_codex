from __future__ import annotations

"""Frozen records for governance digest and apply.

AuthorityEffect: None. Compatibility facade exporting validated domain values,
plans, and snapshot records.
"""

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
