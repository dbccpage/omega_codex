"""CorpusSnapshot record for governance digest and apply.

AuthorityEffect: None. Composite snapshot, with declared consistency rules.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

from .indexed_file import IndexedFile
from .pattern_document import PatternDocument
from .text_document import TextDocument


def _check_target_conflicts(docs: Sequence[TextDocument], collection_name: str) -> None:
    seen: dict[str, tuple[str, str]] = {}
    for doc in docs:
        if not isinstance(doc, TextDocument):
            raise TypeError(
                f"Items in {collection_name} must be TextDocument instances, got {type(doc).__name__}"
            )
        key = doc.relative_path
        content_sig = (doc.sha256, doc.text)
        if key in seen:
            if seen[key] != content_sig:
                raise ValueError(
                    f"Conflicting target snapshots for {key!r} with different content in {collection_name}"
                )
        else:
            seen[key] = content_sig


def _check_indexed_conflicts(files: Sequence[IndexedFile], collection_name: str) -> None:
    seen: dict[str, str] = {}
    for f in files:
        if not isinstance(f, IndexedFile):
            raise TypeError(
                f"Items in {collection_name} must be IndexedFile instances, got {type(f).__name__}"
            )
        key = f.relative_path
        if key in seen:
            if seen[key] != f.sha256:
                raise ValueError(
                    f"Conflicting indexed snapshots for {key!r} with different hashes in {collection_name}"
                )
        else:
            seen[key] = f.sha256


@dataclass(frozen=True)
class CorpusSnapshot:
    """One composite snapshot of governance corpora.

    Identity and conflict rules:
    - Target documents are identified by relative_path. Conflicting target
      snapshots with different contents produce an explicit ValueError refusal.
    - Pattern observations are preserved as received; duplicate observations
      are intentionally retained because detecting duplicates is an audit purpose.
    """

    documentation: tuple[TextDocument, ...] = ()
    patterns: tuple[PatternDocument, ...] = ()
    teamwork_index: tuple[IndexedFile, ...] = ()
    handoffs: tuple[TextDocument, ...] = ()
    harvest_receipts: tuple[TextDocument, ...] = ()
    harvest_index: tuple[IndexedFile, ...] = ()
    omc_records: tuple[TextDocument, ...] = ()
    paper_reviews: tuple[TextDocument, ...] = ()
    unstructured_counts: tuple[tuple[str, int], ...] = ()
    absent_corpora: tuple[str, ...] = ()
    stale_pointers: tuple[TextDocument, ...] = ()
    rules: tuple[TextDocument, ...] = ()
    skills: tuple[TextDocument, ...] = ()

    def __post_init__(self) -> None:
        # 1. Defensively convert all collections to immutable tuples (Gap 2)
        object.__setattr__(self, "documentation", tuple(self.documentation))
        object.__setattr__(self, "patterns", tuple(self.patterns))
        object.__setattr__(self, "teamwork_index", tuple(self.teamwork_index))
        object.__setattr__(self, "handoffs", tuple(self.handoffs))
        object.__setattr__(self, "harvest_receipts", tuple(self.harvest_receipts))
        object.__setattr__(self, "harvest_index", tuple(self.harvest_index))
        object.__setattr__(self, "omc_records", tuple(self.omc_records))
        object.__setattr__(self, "paper_reviews", tuple(self.paper_reviews))
        object.__setattr__(
            self,
            "unstructured_counts",
            tuple((str(item[0]), int(item[1])) for item in self.unstructured_counts),
        )
        object.__setattr__(self, "absent_corpora", tuple(str(x) for x in self.absent_corpora))
        object.__setattr__(self, "stale_pointers", tuple(self.stale_pointers))
        object.__setattr__(self, "rules", tuple(self.rules))
        object.__setattr__(self, "skills", tuple(self.skills))

        # 2. Check target conflict rules (Gap 3)
        _check_target_conflicts(self.rules, "rules")
        _check_target_conflicts(self.skills, "skills")
        _check_target_conflicts(self.documentation, "documentation")
        _check_target_conflicts(self.handoffs, "handoffs")
        _check_target_conflicts(self.harvest_receipts, "harvest_receipts")
        _check_target_conflicts(self.omc_records, "omc_records")
        _check_target_conflicts(self.paper_reviews, "paper_reviews")
        _check_target_conflicts(self.stale_pointers, "stale_pointers")
        _check_indexed_conflicts(self.teamwork_index, "teamwork_index")
        _check_indexed_conflicts(self.harvest_index, "harvest_index")

        # 3. Validate pattern elements without rejecting duplicate observations
        for p in self.patterns:
            if not isinstance(p, PatternDocument):
                raise TypeError(
                    f"Items in patterns must be PatternDocument instances, got {type(p).__name__}"
                )


# Compatibility alias
GovernanceCorpus = CorpusSnapshot
