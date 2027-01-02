"""Lake Totality Sync Guard domain entities and receipts.

Enforces that formal Lean proof claims in atlas books remain bijectively
synchronized with compiling Lean 4 modules in lake packages without synthetic
axioms or unproved sorry placeholders.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Optional, Tuple

STANDARD_LEAN_AXIOMS: Tuple[str, ...] = ("propext", "Quot.sound", "Classical.choice")


@dataclass(frozen=True)
class FourListTotality:
    """Four-list totality comparison of Lean 4 proof artifacts."""

    filesystem_files: Tuple[str, ...]
    manifest_targets: Tuple[str, ...]
    pinned_list: Tuple[str, ...]
    lakefile_roots: Tuple[str, ...]
    is_bijective: bool
    discrepancies: Dict[str, List[str]] = field(default_factory=dict)
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class AxiomAuditVerdict:
    """Axiom containment evaluation and sorry placeholder check."""

    allowed_axioms: Tuple[str, ...]
    detected_axioms: Tuple[str, ...]
    synthetic_axioms: Tuple[str, ...]
    sorry_occurrences: Tuple[Dict[str, Any], ...]
    passed: bool
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class LakeTotalityReceipt:
    """Complete diagnostic evidence receipt emitted by LakeTotalitySyncGuard."""

    eadc: str
    book_id: str
    lean_root: Optional[str]
    lakefile_path: Optional[str]
    four_list: FourListTotality
    axiom_audit: AxiomAuditVerdict
    compilation_verdict: str  # PASS | FAIL | SKIPPED_NO_LAKE
    findings: Tuple[Dict[str, Any], ...]
    passed: bool
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)
