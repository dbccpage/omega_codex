"""The processing register: where each Lean file stands in the AlephIR batch cycle.

States are bound to ``(path, sha256)``. When a file's bytes change, its entry becomes
stale and the file falls back to the default state. Source indexing is never Lean
verification: nothing reaches KERNEL_CHECKED from this application.

AlephIR's production checkpoint (``omega_engine/alephir/aleph_ir/infrastructure/
production_state.py``) already uses the module statuses ``pending``, ``exported``,
``failed`` and ``blocked``. They map onto this register through ``ALEPHIR_STATUS_MAP``
instead of competing with it.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum


class ProcessingState(str, Enum):
    UNPROCESSED = "UNPROCESSED"
    SOURCE_INDEXED = "SOURCE_INDEXED"
    BUILD_PENDING = "BUILD_PENDING"
    BUILD_FAILED = "BUILD_FAILED"
    KERNEL_CHECKED = "KERNEL_CHECKED"
    EXTRACTED = "EXTRACTED"
    NORMALIZED = "NORMALIZED"
    RELATIONSHIP_CANDIDATE = "RELATIONSHIP_CANDIDATE"
    RELATIONSHIP_VERIFIED = "RELATIONSHIP_VERIFIED"
    REPAIR_PENDING = "REPAIR_PENDING"
    REPAIRED = "REPAIRED"
    ACQUIRED = "ACQUIRED"
    RETIREMENT_CANDIDATE = "RETIREMENT_CANDIDATE"
    RETIREMENT_VERIFIED = "RETIREMENT_VERIFIED"
    RETIRED = "RETIRED"
    BLOCKED = "BLOCKED"


STATE_MEANING = {
    ProcessingState.UNPROCESSED: "In the inventory, but its source could not be read or parsed (see import_refusal).",
    ProcessingState.SOURCE_INDEXED: "Bytes hashed and header imports parsed at source level. No Lean build.",
    ProcessingState.BUILD_PENDING: "Selected for a batch; waiting for an incremental Lean build.",
    ProcessingState.BUILD_FAILED: "The Lean build of this file failed; a repair obligation is owed.",
    ProcessingState.KERNEL_CHECKED: "Built by Lean; declarations accepted by the kernel.",
    ProcessingState.EXTRACTED: "AlephIR export of the declarations completed (AlephIR status exported).",
    ProcessingState.NORMALIZED: "AlephIR normal forms built for the extracted declarations.",
    ProcessingState.RELATIONSHIP_CANDIDATE: "A duplicate or equivalence candidate was found; not yet verified.",
    ProcessingState.RELATIONSHIP_VERIFIED: "A relationship was checked by Lean.",
    ProcessingState.REPAIR_PENDING: "A defect was found in our own mathematics; repair owed in this batch.",
    ProcessingState.REPAIRED: "The defect was repaired and dependents rebuilt.",
    ProcessingState.ACQUIRED: "Verified reusable material admitted into the acquisition records.",
    ProcessingState.RETIREMENT_CANDIDATE: "Proposed for retirement with dependency evidence; owner review owed.",
    ProcessingState.RETIREMENT_VERIFIED: "Retirement checked: dependents rewired and rebuilt.",
    ProcessingState.RETIRED: "Removed by the owner after verified retirement.",
    ProcessingState.BLOCKED: "Cannot advance; the entry names the missing dependency or resource.",
}

DEFAULT_STATE = ProcessingState.SOURCE_INDEXED

ALEPHIR_STATUS_MAP = {
    "pending": ProcessingState.BUILD_PENDING,
    "failed": ProcessingState.BUILD_FAILED,
    "exported": ProcessingState.EXTRACTED,
    "blocked": ProcessingState.BLOCKED,
}


@dataclass
class ProcessingEntry:
    path: str
    sha256: str
    state: ProcessingState
    evidence: str
    batch: str | None = None

    def to_json(self) -> dict:
        return {
            "path": self.path,
            "sha256": self.sha256,
            "state": self.state.value,
            "batch": self.batch,
            "evidence": self.evidence,
        }

    @classmethod
    def from_json(cls, data: dict) -> ProcessingEntry:
        return cls(data["path"], data["sha256"], ProcessingState(data["state"]), data.get("evidence", ""), data.get("batch"))


@dataclass
class ProcessingRegister:
    entries: dict[str, ProcessingEntry] = field(default_factory=dict)
    stale: list[dict] = field(default_factory=list)
    batches: list[dict] = field(default_factory=list)

    def set(self, entry: ProcessingEntry) -> None:
        self.entries[entry.path] = entry

    def reconcile(self, current_sha: dict[str, str] | None, lookup=None) -> int:
        """Move entries whose file changed or vanished to ``stale``. Return how many moved.

        ``lookup(path)`` returns the current sha256 or None when the file is gone.
        """
        get = lookup if lookup is not None else (lambda p: (current_sha or {}).get(p))
        moved = 0
        for path in sorted(self.entries):
            entry = self.entries[path]
            now = get(path)
            if now == entry.sha256:
                continue
            record = entry.to_json()
            record["stale_reason"] = "deleted" if now is None else "content_changed"
            record["current_sha256"] = now
            self.stale.append(record)
            del self.entries[path]
            moved += 1
        return moved

    def counts(self, total_files: int) -> dict:
        tally = {state.value: 0 for state in ProcessingState}
        for entry in self.entries.values():
            tally[entry.state.value] += 1
        tally[DEFAULT_STATE.value] += total_files - len(self.entries)
        return tally
