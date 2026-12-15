"""Durable worker plane (PI8): atomic writes, claim-by-rename, first-writer-wins.

Fail-closed promotion. Budget exhaustion is deferred, never successful.
"""

from __future__ import annotations

import json
import os
import tempfile
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any, Callable

from omega_hashes import blake3_hex


class WorkerState(str, Enum):
    PLANNED = "PLANNED"
    CLAIMED = "CLAIMED"
    RUNNING = "RUNNING"
    STAGE_COMPLETE = "STAGE_COMPLETE"
    BUDGET_EXHAUSTED_DEFERRED = "BUDGET_EXHAUSTED_DEFERRED"
    PROMOTED = "PROMOTED"
    REFUSED = "REFUSED"
    FAILED = "FAILED"


@dataclass
class StageAttempt:
    stage: str
    attempt: int
    status: str
    artifact_blake3: str | None
    detail: str


def atomic_write_text(path: Path, text: str, *, encoding: str = "utf-8") -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=f".{path.name}.", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding=encoding, newline="\n") as fh:
            fh.write(text)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass


def claim_by_rename(claim_path: Path, owner_id: str) -> bool:
    """First-writer-wins claim via exclusive create + rename discipline."""
    claim_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = claim_path.with_suffix(claim_path.suffix + f".{owner_id}.tmp")
    payload = json.dumps(
        {"owner_id": owner_id, "claimed_blake3": blake3_hex(owner_id.encode())},
        sort_keys=True,
    )
    try:
        # Exclusive create of final claim path
        fd = os.open(str(claim_path), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(payload)
        return True
    except FileExistsError:
        return False
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except OSError:
                pass


def recheck_ownership(claim_path: Path, owner_id: str) -> bool:
    if not claim_path.exists():
        return False
    try:
        data = json.loads(claim_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    return data.get("owner_id") == owner_id


@dataclass
class DurableWorkerV1:
    root: Path
    owner_id: str
    stages: tuple[str, ...]
    max_attempts_per_stage: int = 3

    def __post_init__(self) -> None:
        self.root = Path(self.root)
        self.root.mkdir(parents=True, exist_ok=True)
        self.state_path = self.root / "worker_state.json"
        self.claim_path = self.root / "claim.json"
        self.attempts_path = self.root / "stage_attempts.jsonl"

    def load_state(self) -> dict[str, Any]:
        if not self.state_path.exists():
            return {
                "status": WorkerState.PLANNED.value,
                "completed_stages": [],
                "current_stage": self.stages[0] if self.stages else None,
            }
        return json.loads(self.state_path.read_text(encoding="utf-8"))

    def save_state(self, state: dict[str, Any]) -> None:
        atomic_write_text(
            self.state_path, json.dumps(state, indent=2, sort_keys=True) + "\n"
        )

    def append_attempt(self, attempt: StageAttempt) -> None:
        line = json.dumps(
            {
                "stage": attempt.stage,
                "attempt": attempt.attempt,
                "status": attempt.status,
                "artifact_blake3": attempt.artifact_blake3,
                "detail": attempt.detail,
            },
            sort_keys=True,
        )
        with open(self.attempts_path, "a", encoding="utf-8", newline="\n") as fh:
            fh.write(line + "\n")

    def run(
        self,
        stage_fn: Callable[[str], tuple[bool, str, str | None]],
        *,
        budget: int | None = None,
    ) -> dict[str, Any]:
        if not claim_by_rename(self.claim_path, self.owner_id):
            if not recheck_ownership(self.claim_path, self.owner_id):
                return {
                    "status": WorkerState.REFUSED.value,
                    "detail": "first_writer_wins_lost",
                    "authority_effect": "None",
                }
        if not recheck_ownership(self.claim_path, self.owner_id):
            return {
                "status": WorkerState.REFUSED.value,
                "detail": "ownership_recheck_failed",
                "authority_effect": "None",
            }

        state = self.load_state()
        completed = list(state.get("completed_stages") or [])
        remaining = [s for s in self.stages if s not in completed]
        units = 0
        for stage in remaining:
            attempts = 0
            while attempts < self.max_attempts_per_stage:
                if budget is not None and units >= budget:
                    state["status"] = WorkerState.BUDGET_EXHAUSTED_DEFERRED.value
                    state["current_stage"] = stage
                    self.save_state(state)
                    # Deferred, never successful
                    return {
                        "status": WorkerState.BUDGET_EXHAUSTED_DEFERRED.value,
                        "completed_stages": completed,
                        "current_stage": stage,
                        "authority_effect": "None",
                        "promoted": False,
                    }
                attempts += 1
                units += 1
                ok, detail, art = stage_fn(stage)
                self.append_attempt(
                    StageAttempt(stage, attempts, "ok" if ok else "retry", art, detail)
                )
                if ok:
                    completed.append(stage)
                    state["completed_stages"] = completed
                    state["status"] = WorkerState.STAGE_COMPLETE.value
                    state["current_stage"] = stage
                    self.save_state(state)
                    break
            else:
                state["status"] = WorkerState.FAILED.value
                self.save_state(state)
                return {
                    "status": WorkerState.FAILED.value,
                    "stage": stage,
                    "promoted": False,
                    "authority_effect": "None",
                }

        # Fail-closed promotion: only if all stages completed
        if set(completed) == set(self.stages):
            promo = {
                "status": WorkerState.PROMOTED.value,
                "completed_stages": completed,
                "promoted": True,
                "authority_effect": "None",
            }
            atomic_write_text(
                self.root / "promotion.json",
                json.dumps(promo, indent=2, sort_keys=True) + "\n",
            )
            state["status"] = WorkerState.PROMOTED.value
            self.save_state(state)
            return promo
        return {
            "status": WorkerState.FAILED.value,
            "promoted": False,
            "authority_effect": "None",
        }


__all__ = [
    "DurableWorkerV1",
    "StageAttempt",
    "WorkerState",
    "atomic_write_text",
    "claim_by_rename",
    "recheck_ownership",
]
