"""Post-landing maintenance contracts and ledger (pipeline-owned, no OS).

Landing is an externally supplied host fact. Maintenance runs exactly once
per unique validated landing. Fail-closed: never silent pass, self-repair,
rollback, or candidate rewrite.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Protocol, runtime_checkable

from omega_contract_core.kinds import AuthorityEffect
from omega_symbol_game.research_packets import digest_payload

from .types import (
    AgentIdentity,
    LandingReceipt,
    MaintenanceReceipt,
    PaperCandidateSummary,
    ProposalOutcomeDetail,
    RefusalCode,
)


@runtime_checkable
class MaintenanceRunner(Protocol):
    """Trusted command executor. Concrete subprocess I/O lives in omega_runtimes."""

    @property
    def identity(self) -> AgentIdentity: ...

    @property
    def command_config_sha256(self) -> str: ...

    def run(self, landing: LandingReceipt) -> MaintenanceReceipt: ...


@dataclass
class LandingMaintenanceLedger:
    """Append-only hash chain for landing + maintenance receipts."""

    _entries: list[dict] = field(default_factory=list)
    _by_landing: dict[str, dict] = field(default_factory=dict)
    _maintenance_by_landing: dict[str, MaintenanceReceipt] = field(default_factory=dict)

    @property
    def head_sha256(self) -> str | None:
        if not self._entries:
            return None
        return self._entries[-1]["entry_sha256"]

    def append_landing(self, landing: LandingReceipt) -> str:
        existing = self._by_landing.get(landing.receipt_sha256)
        if existing is not None:
            return existing["entry_sha256"]
        payload = {
            "sequence": len(self._entries) + 1,
            "kind": "landing",
            "landing_receipt_sha256": landing.receipt_sha256,
            "landing": landing.canonical_payload(),
            "previous_entry_sha256": self.head_sha256,
            "authority_effect": AuthorityEffect.None_.value,
        }
        entry_sha = digest_payload(payload)
        row = {**payload, "entry_sha256": entry_sha}
        self._entries.append(row)
        self._by_landing[landing.receipt_sha256] = row
        return entry_sha

    def append_maintenance(self, receipt: MaintenanceReceipt) -> str:
        existing = self._maintenance_by_landing.get(receipt.landing_receipt_sha256)
        if existing is not None:
            if existing.receipt_sha256 == receipt.receipt_sha256:
                # Find prior entry hash
                for row in self._entries:
                    if (
                        row.get("kind") == "maintenance"
                        and row.get("maintenance_receipt_sha256")
                        == receipt.receipt_sha256
                    ):
                        return row["entry_sha256"]
                return existing.receipt_sha256
            raise ValueError(
                "maintenance ledger refuses rebinding a landing to a different receipt"
            )
        payload = {
            "sequence": len(self._entries) + 1,
            "kind": "maintenance",
            "landing_receipt_sha256": receipt.landing_receipt_sha256,
            "maintenance_receipt_sha256": receipt.receipt_sha256,
            "maintenance": receipt.canonical_payload(),
            "previous_entry_sha256": self.head_sha256,
            "authority_effect": AuthorityEffect.None_.value,
        }
        entry_sha = digest_payload(payload)
        row = {**payload, "entry_sha256": entry_sha}
        self._entries.append(row)
        self._maintenance_by_landing[receipt.landing_receipt_sha256] = receipt
        return entry_sha

    def maintenance_for(self, landing_sha256: str) -> MaintenanceReceipt | None:
        return self._maintenance_by_landing.get(landing_sha256)


def validate_landing_against_candidate(
    landing: LandingReceipt,
    *,
    paper: PaperCandidateSummary | None = None,
    proposal: ProposalOutcomeDetail | None = None,
) -> RefusalCode | None:
    if paper is not None:
        if landing.source_sha256 != paper.source_sha256:
            return RefusalCode.LANDING_MISMATCH
        if landing.candidate_sha256 != paper.candidate_sha256:
            return RefusalCode.LANDING_MISMATCH
        return None
    if proposal is not None:
        if landing.solution_or_proposal_id != proposal.proposal_id:
            return RefusalCode.LANDING_MISMATCH
        if landing.candidate_sha256 != proposal.proposal_sha256:
            return RefusalCode.LANDING_MISMATCH
        if landing.source_sha256 != proposal.packet_sha256:
            return RefusalCode.LANDING_MISMATCH
        return None
    return RefusalCode.LANDING_NOT_CANDIDATE


__all__ = [
    "LandingMaintenanceLedger",
    "MaintenanceRunner",
    "validate_landing_against_candidate",
]
