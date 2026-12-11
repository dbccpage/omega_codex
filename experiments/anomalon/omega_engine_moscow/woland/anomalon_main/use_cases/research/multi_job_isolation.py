"""Batch panel/build jobs under cloud-under-kill with isolation + shared budget.

- Max concurrent + shared budget preflight
- Per-job work_path isolation (no shared writable collision)
- Sticky kill on cost breach
- No auto-resume

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Sequence

from omega_engine_woland.domain.research.protocols import (
    AUTHORITY_EFFECT,
    CloudJobReceipt,
    CloudJobSpec,
    CloudKillDispatchError,
    CloudKillDispatcherPort,
    get_cloud_kill_dispatcher_port,
)

SCHEMA_VERSION = "omega.oears.multi_job_isolation.v1"
SPRINT = "sprint_ort_oears_scale_005_s3"

RESIDUAL_BATCH_BUDGET = "OEARS-SCALE-005-BATCH-BUDGET-BOUND"


class MultiJobIsolationError(ValueError):
    """Illegal multi-job batch admit or isolation breach."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass(frozen=True)
class BatchJobRequest:
    kind: str
    work_path: str
    command: str
    budget_microusd: int = 0


@dataclass
class BatchCampaignReceipt:
    campaign_id: str
    max_concurrent: int
    shared_budget_microusd: int
    spent_microusd: int
    status: str  # ADMITTED | RUNNING | COMPLETED | COST_KILLED | KILLED
    job_receipts: List[CloudJobReceipt] = field(default_factory=list)
    residual_open_ids: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT
    created_at_utc: str = field(default_factory=_utc_now)

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise MultiJobIsolationError("authority_effect must be None")
        if self.claims_global_green:
            raise MultiJobIsolationError("must not claim GlobalGreen")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "sprint": self.sprint,
            "campaign_id": self.campaign_id,
            "max_concurrent": self.max_concurrent,
            "shared_budget_microusd": self.shared_budget_microusd,
            "spent_microusd": self.spent_microusd,
            "status": self.status,
            "jobs": [j.to_dict() for j in self.job_receipts],
            "residual_open_ids": list(self.residual_open_ids),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "created_at_utc": self.created_at_utc,
            "law": (
                "multi-job isolation: shared budget; path isolation; "
                "sticky cost kill; no auto-resume; AuthorityEffect None"
            ),
        }


def _assert_path_isolation(requests: Sequence[BatchJobRequest]) -> None:
    """Refuse duplicate work_path collisions within a batch (writable isolation)."""
    seen: set[str] = set()
    for r in requests:
        key = r.work_path.replace("\\", "/").rstrip("/").lower()
        if key in seen:
            raise MultiJobIsolationError(
                f"work_path isolation breach: duplicate {r.work_path!r} in batch"
            )
        seen.add(key)


class MultiJobIsolationBoard:
    """Admit a batch of cloud-under-kill jobs under shared budget + isolation."""

    def __init__(
        self,
        dispatcher: Optional[CloudKillDispatcherPort] = None,
        *,
        max_concurrent: int = 2,
        shared_budget_microusd: int = 1_000_000,
    ) -> None:
        if max_concurrent < 1:
            raise MultiJobIsolationError("max_concurrent must be >= 1")
        if shared_budget_microusd < 0:
            raise MultiJobIsolationError("shared_budget_microusd must be >= 0")
        self.dispatcher = dispatcher or get_cloud_kill_dispatcher_port()
        self.max_concurrent = max_concurrent
        self.shared_budget_microusd = shared_budget_microusd

    def admit_batch(
        self,
        requests: Sequence[BatchJobRequest],
        *,
        campaign_id: str = "batch-1",
    ) -> BatchCampaignReceipt:
        if not requests:
            raise MultiJobIsolationError("batch must be non-empty")
        if len(requests) > self.max_concurrent:
            raise MultiJobIsolationError(
                f"batch size {len(requests)} exceeds max_concurrent={self.max_concurrent}"
            )
        _assert_path_isolation(requests)

        total_budget = sum(r.budget_microusd for r in requests)
        if total_budget > self.shared_budget_microusd:
            raise MultiJobIsolationError(
                f"batch budget {total_budget} exceeds shared_budget "
                f"{self.shared_budget_microusd} (cost kill preflight)"
            )

        jobs: List[CloudJobReceipt] = []
        spent = 0
        for r in requests:
            try:
                spec = CloudJobSpec(
                    kind=r.kind,
                    work_path=r.work_path,
                    command=r.command,
                    budget_microusd=r.budget_microusd,
                    auto_resume=False,
                )
                rec = self.dispatcher.admit_and_dispatch(spec)
            except CloudKillDispatchError as exc:
                raise MultiJobIsolationError(str(exc)) from exc
            jobs.append(rec)
            spent += r.budget_microusd

        return BatchCampaignReceipt(
            campaign_id=campaign_id,
            max_concurrent=self.max_concurrent,
            shared_budget_microusd=self.shared_budget_microusd,
            spent_microusd=spent,
            status="ADMITTED",
            job_receipts=jobs,
            residual_open_ids=[RESIDUAL_BATCH_BUDGET],
            notes=[
                f"admitted {len(jobs)} jobs under max_concurrent={self.max_concurrent}",
                "fixture: no remote spawn",
            ],
        )

    def cost_kill_campaign(self, receipt: BatchCampaignReceipt) -> BatchCampaignReceipt:
        """Sticky cost kill: kill all jobs in the campaign."""
        for j in receipt.job_receipts:
            self.dispatcher.cost_kill(j.job_id)
        receipt.status = "COST_KILLED"
        receipt.notes.append("sticky cost_kill on campaign")
        # refresh job objects
        receipt.job_receipts = [
            self.dispatcher.get(j.job_id) for j in receipt.job_receipts
        ]
        return receipt

    def kill_campaign(self, receipt: BatchCampaignReceipt) -> BatchCampaignReceipt:
        for j in receipt.job_receipts:
            self.dispatcher.kill(j.job_id, reason="campaign_kill")
        receipt.status = "KILLED"
        receipt.notes.append("campaign_kill")
        receipt.job_receipts = [
            self.dispatcher.get(j.job_id) for j in receipt.job_receipts
        ]
        return receipt
