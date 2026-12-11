"""OEARS job finite state machine.

DRAFT → QUALIFIED → FROZEN → RUNNING → PROPOSED → AWAITING_HUMAN
  → AUTHORIZED_APPLY → SNAPSHOTTED → COMPLETE | FAILED | UNDONE

AuthorityEffect: None. No auto-promote. The transition table and the step
preconditions are decided by ``omega_woland::oears_job`` through the
``woland_domain`` action; this record keeps the fields, clock and history.
"""

from __future__ import annotations

import uuid
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from pathlib import Path
from typing import Any, Optional

from omega_engine_woland.domain.domain_laws import domain_value


class JobError(ValueError):
    """Illegal OEARS job transition."""


class JobState(str, Enum):
    DRAFT = "DRAFT"
    QUALIFIED = "QUALIFIED"
    FROZEN = "FROZEN"
    RUNNING = "RUNNING"
    PROPOSED = "PROPOSED"
    AWAITING_HUMAN = "AWAITING_HUMAN"
    AUTHORIZED_APPLY = "AUTHORIZED_APPLY"
    SNAPSHOTTED = "SNAPSHOTTED"
    COMPLETE = "COMPLETE"
    FAILED = "FAILED"
    UNDONE = "UNDONE"


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass
class OearsJob:
    job_id: str
    operator_id: str
    paper_stem: str
    paper_root: str
    state: JobState = JobState.DRAFT
    stage_id: str = ""
    proposal_hash: str = ""
    pre_tree_hash: str = ""
    post_tree_hash: str = ""
    freeze_note: str = ""
    last_result_token: str = ""
    residual_open_ids: list[str] = field(default_factory=list)
    dda_tape_path: str = ""
    authorization_receipt_id: str = ""
    created_at_utc: str = ""
    updated_at_utc: str = ""
    authority_effect: str = "None"
    claims_global_green: bool = False
    schema_version: str = "omega.oears.job.v0"
    epic: str = "EPIC-ORT-OEARS-V1"
    sprint: str = "sprint-ort-oears-v1-s1"
    history: list[dict[str, Any]] = field(default_factory=list)

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise JobError("authority_effect must be None")
        if self.claims_global_green:
            raise JobError("jobs must not claim GlobalGreen")
        if not self.job_id.strip():
            raise JobError("job_id required")
        if not self.operator_id.strip():
            raise JobError("operator_id required")
        if not self.paper_stem.strip():
            raise JobError("paper_stem required")
        if not self.paper_root.strip():
            raise JobError("paper_root required")
        if not self.created_at_utc:
            self.created_at_utc = _utc_now()
        if not self.updated_at_utc:
            self.updated_at_utc = self.created_at_utc
        if isinstance(self.state, str):
            self.state = JobState(self.state)

    @classmethod
    def create(
        cls,
        *,
        operator_id: str,
        paper_stem: str,
        paper_root: Path | str,
        job_id: Optional[str] = None,
    ) -> OearsJob:
        return cls(
            job_id=job_id or str(uuid.uuid4()),
            operator_id=operator_id.strip(),
            paper_stem=paper_stem.strip(),
            paper_root=str(Path(paper_root).resolve()),
        )

    def _step(self, step: str) -> tuple[JobState, str]:
        answer = domain_value("job_step", state=self.state.value, step=step)
        if answer["refusal"] is not None:
            raise JobError(answer["refusal"])
        return JobState(answer["to"]), answer["note_kind"]

    def _record(self, to: JobState, note: str) -> None:
        prev = self.state
        self.state = to
        self.updated_at_utc = _utc_now()
        self.history.append(
            {
                "from": prev.value,
                "to": to.value,
                "at": self.updated_at_utc,
                "note": note,
            }
        )

    def _transition(self, step: str, *, note: str = "") -> None:
        to, _ = self._step(step)
        self._record(to, note)

    def qualify(self, *, note: str = "structural qualify") -> None:
        self._transition("qualify", note=note)

    def freeze(self, *, pre_tree_hash: str, freeze_note: str = "") -> None:
        if len(pre_tree_hash) != 64:
            raise JobError("pre_tree_hash must be 64-char hex sha256")
        self.pre_tree_hash = pre_tree_hash.lower()
        self.freeze_note = freeze_note
        self._transition("freeze", note="freeze carrier")

    def start_stage(self, stage_id: str) -> None:
        if not stage_id.strip():
            raise JobError("stage_id required")
        self.stage_id = stage_id.strip()
        to, kind = self._step("start_stage")
        prefix = {"start": "start", "resume": "resume"}.get(kind, "stage receipt")
        self._record(to, f"{prefix} {self.stage_id}")

    def propose(
        self, *, proposal_hash: str, result_token: str = "PROPOSAL_READY"
    ) -> None:
        if len(proposal_hash) != 64:
            raise JobError("proposal_hash must be 64-char hex sha256")
        self.proposal_hash = proposal_hash.lower()
        self.last_result_token = result_token
        self._transition("propose", note=result_token)

    def await_human(self) -> None:
        self._transition("await_human", note="await operator")

    def bind_authorization(self, receipt_id: str) -> None:
        if not receipt_id.strip():
            raise JobError("authorization receipt_id required")
        to, _ = self._step("bind_authorization")
        self.authorization_receipt_id = receipt_id.strip()
        self._record(to, "human authorized")

    def mark_snapshotted(self, *, post_tree_hash: str) -> None:
        if len(post_tree_hash) != 64:
            raise JobError("post_tree_hash must be 64-char hex sha256")
        self.post_tree_hash = post_tree_hash.lower()
        self._transition("mark_snapshotted", note="applied + snapshotted")

    def complete(self, *, result_token: str = "JOB_COMPLETE") -> None:
        self.last_result_token = result_token
        self._transition("complete", note=result_token)

    def fail(self, *, note: str) -> None:
        if not note.strip():
            raise JobError("fail requires honest note")
        self.last_result_token = "JOB_FAILED"
        self._transition("fail", note=note)

    def mark_undone(self, *, note: str = "undo restored pre_tree") -> None:
        self._transition("mark_undone", note=note)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "job_id": self.job_id,
            "operator_id": self.operator_id,
            "paper_stem": self.paper_stem,
            "paper_root": self.paper_root,
            "state": self.state.value,
            "stage_id": self.stage_id,
            "proposal_hash": self.proposal_hash,
            "pre_tree_hash": self.pre_tree_hash,
            "post_tree_hash": self.post_tree_hash,
            "freeze_note": self.freeze_note,
            "last_result_token": self.last_result_token,
            "residual_open_ids": list(self.residual_open_ids),
            "dda_tape_path": self.dda_tape_path,
            "authorization_receipt_id": self.authorization_receipt_id,
            "created_at_utc": self.created_at_utc,
            "updated_at_utc": self.updated_at_utc,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "epic": self.epic,
            "sprint": self.sprint,
            "history": list(self.history),
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> OearsJob:
        return cls(
            job_id=d["job_id"],
            operator_id=d["operator_id"],
            paper_stem=d["paper_stem"],
            paper_root=d["paper_root"],
            state=JobState(d["state"]),
            stage_id=d.get("stage_id", ""),
            proposal_hash=d.get("proposal_hash", ""),
            pre_tree_hash=d.get("pre_tree_hash", ""),
            post_tree_hash=d.get("post_tree_hash", ""),
            freeze_note=d.get("freeze_note", ""),
            last_result_token=d.get("last_result_token", ""),
            residual_open_ids=list(d.get("residual_open_ids") or []),
            dda_tape_path=d.get("dda_tape_path", ""),
            authorization_receipt_id=d.get("authorization_receipt_id", ""),
            created_at_utc=d.get("created_at_utc", ""),
            updated_at_utc=d.get("updated_at_utc", ""),
            authority_effect=d.get("authority_effect", "None"),
            claims_global_green=bool(d.get("claims_global_green", False)),
            schema_version=d.get("schema_version", "omega.oears.job.v0"),
            epic=d.get("epic", "EPIC-ORT-OEARS-V1"),
            sprint=d.get("sprint", "sprint-ort-oears-v1-s1"),
            history=list(d.get("history") or []),
        )
