"""Thread-safe proposal and `(claim_id, snapshot_revision)` lease repository."""

from __future__ import annotations

from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import re
import threading
from typing import Callable
import uuid

from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    Err,
    LeaseClaimRequest,
    LeaseClaimResult,
    Ok,
    ProposalRecord,
    Result,
)


_PROPOSAL_ID_RE = re.compile(r"^[A-Za-z0-9._-]+$")


def is_valid_proposal_id(proposal_id: str) -> bool:
    if not isinstance(proposal_id, str) or not proposal_id:
        return False
    if proposal_id in (".", "..") or ".." in proposal_id:
        return False
    if "/" in proposal_id or "\\" in proposal_id or "\x00" in proposal_id:
        return False
    return _PROPOSAL_ID_RE.fullmatch(proposal_id) is not None


def _is_symlink_or_reparse(path: Path) -> bool:
    if path.is_symlink():
        return True
    try:
        st = path.lstat()
    except OSError:
        return False
    return bool(getattr(st, "st_file_attributes", 0) & 0x400)


class InMemoryProposalAndLeaseRepo:
    """Thread-safe store for staged ProposalV2 records and atomic `(claim_id, snapshot_revision)` leases."""

    def __init__(self, clock: Callable[[], datetime] | None = None) -> None:
        self._lock = threading.Lock()
        self._clock = clock if clock is not None else (lambda: datetime.now(timezone.utc))
        self._proposals: dict[str, ProposalRecord] = {}
        self._proposals_dir: Path | None = None
        self._leases: dict[tuple[str, int], tuple[str, str, str, datetime]] = {}

    def _parse_proposal_file(self, fpath: Path) -> ProposalRecord | None:
        try:
            obj = json.loads(fpath.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            return None
        if not isinstance(obj, dict):
            return None
        raw_pid = obj.get("proposal_id")
        if not isinstance(raw_pid, str) or not raw_pid.strip():
            return None
        pid = raw_pid.strip()
        if not is_valid_proposal_id(pid):
            return None
        snap_raw = obj.get("snapshot_revision", 1)
        if type(snap_raw) is int:
            snap_rev = snap_raw
        elif isinstance(snap_raw, str) and snap_raw.strip().isdigit():
            snap_rev = int(snap_raw.strip())
        else:
            snap_rev = 1
        raw_tk = obj.get("target_kind")
        target_kind = str(raw_tk).strip() if isinstance(raw_tk, str) and raw_tk.strip() else "subgraph"
        raw_actor = obj.get("actor_ref")
        actor_ref = str(raw_actor).strip() if isinstance(raw_actor, str) and raw_actor.strip() else None
        raw_gs = obj.get("gate_status")
        gate_status = str(raw_gs).strip() if isinstance(raw_gs, str) and raw_gs.strip() else "QUARANTINED_UNVERIFIED"
        raw_bkt = obj.get("bucket")
        if not (isinstance(raw_bkt, str) and raw_bkt.strip()):
            raw_nodes = obj.get("nodes")
            if isinstance(raw_nodes, list) and raw_nodes and isinstance(raw_nodes[0], dict):
                raw_bkt = raw_nodes[0].get("bucket")
        bucket = str(raw_bkt).strip() if isinstance(raw_bkt, str) and raw_bkt.strip() else None
        return ProposalRecord(
            proposal_id=pid,
            snapshot_revision=snap_rev,
            target_kind=target_kind,
            actor_ref=actor_ref,
            gate_status=gate_status,
            payload=dict(obj),
            authority_effect="None",
            bucket=bucket,
        )

    def _is_unsafe_proposal_path(self, fpath: Path, base_dir: Path) -> bool:
        try:
            resolved = fpath.resolve()
        except OSError:
            return True
        if not resolved.is_relative_to(base_dir):
            return True
        cur = fpath
        while cur != self._proposals_dir and cur != base_dir and cur != cur.parent:
            if _is_symlink_or_reparse(cur):
                return True
            cur = cur.parent
        return False

    def load_proposals_from_dir(self, proposals_dir: Path) -> int:
        self._proposals_dir = Path(proposals_dir)
        if not self._proposals_dir.is_dir() or _is_symlink_or_reparse(self._proposals_dir):
            return 0
        base_dir = self._proposals_dir.resolve()
        loaded = 0
        for fpath in sorted(self._proposals_dir.rglob("*.json")):
            if self._is_unsafe_proposal_path(fpath, base_dir):
                continue
            record = self._parse_proposal_file(fpath)
            if record is None or not is_valid_proposal_id(record.proposal_id):
                continue
            with self._lock:
                if record.proposal_id not in self._proposals:
                    self._proposals[record.proposal_id] = record
                    loaded += 1
        return loaded

    def save_proposal(self, proposal: ProposalRecord) -> Result[ProposalRecord, ApiError]:
        with self._lock:
            self._proposals[proposal.proposal_id] = proposal
        return Ok(proposal)

    def get_proposal(self, proposal_id: str) -> Result[ProposalRecord, ApiError]:
        if not is_valid_proposal_id(proposal_id):
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, f"Invalid proposal_id: {proposal_id!r}", 400))
        with self._lock:
            rec = self._proposals.get(proposal_id)
        if (
            rec is None
            and self._proposals_dir is not None
            and self._proposals_dir.is_dir()
            and not _is_symlink_or_reparse(self._proposals_dir)
        ):
            base_dir = self._proposals_dir.resolve()
            direct = self._proposals_dir / f"{proposal_id}.json"
            if not self._is_unsafe_proposal_path(direct, base_dir) and direct.is_file():
                rec = self._parse_proposal_file(direct)
            else:
                for fpath in sorted(self._proposals_dir.rglob("*.json")):
                    if self._is_unsafe_proposal_path(fpath, base_dir):
                        continue
                    parsed = self._parse_proposal_file(fpath)
                    if parsed is not None and parsed.proposal_id == proposal_id:
                        rec = parsed
                        break
            if rec is not None:
                with self._lock:
                    self._proposals.setdefault(proposal_id, rec)
                    rec = self._proposals[proposal_id]
        if rec is None:
            return Err(ApiError(ApiErrorCode.NOT_FOUND, f"Unknown proposal_id: {proposal_id}", 404))
        return Ok(rec)

    def update_proposal_verification(
        self,
        proposal_id: str,
        gate_status: str,
        gate_receipt: dict[str, object],
    ) -> Result[ProposalRecord, ApiError]:
        with self._lock:
            existing = self._proposals.get(proposal_id)
            if existing is None:
                return Err(ApiError(ApiErrorCode.NOT_FOUND, f"Unknown proposal_id: {proposal_id}", 404))
            updated = ProposalRecord(
                proposal_id=existing.proposal_id,
                snapshot_revision=existing.snapshot_revision,
                target_kind=existing.target_kind,
                actor_ref=existing.actor_ref,
                gate_status=gate_status,
                payload=existing.payload,
                gate_receipt_sha256=str(gate_receipt.get("receipt_sha256"))
                if gate_receipt.get("receipt_sha256")
                else None,
                gate_receipt=dict(gate_receipt),
                authority_effect=existing.authority_effect,
                bucket=existing.bucket,
            )
            self._proposals[proposal_id] = updated
            return Ok(updated)

    def claim_lease(self, req: LeaseClaimRequest) -> Result[LeaseClaimResult, ApiError]:
        key = (req.claim_id.strip(), req.snapshot_revision)
        now = self._clock()
        expires = now + timedelta(seconds=req.ttl_seconds)
        with self._lock:
            current = self._leases.get(key)
            if current is not None:
                cur_holder, cur_token, cur_queue, cur_exp = current
                if cur_exp > now and cur_holder != req.holder_id:
                    return Ok(
                        LeaseClaimResult(
                            acquired=False,
                            claim_id=req.claim_id,
                            snapshot_revision=req.snapshot_revision,
                            holder_id=cur_holder,
                            lease_token="",
                            queue_kind=cur_queue,
                            expires_at_utc=cur_exp.strftime("%Y-%m-%dT%H:%M:%SZ"),
                        )
                    )
            token = uuid.uuid4().hex
            self._leases[key] = (req.holder_id, token, req.queue_kind, expires)
            return Ok(
                LeaseClaimResult(
                    acquired=True,
                    claim_id=req.claim_id,
                    snapshot_revision=req.snapshot_revision,
                    holder_id=req.holder_id,
                    lease_token=token,
                    queue_kind=req.queue_kind,
                    expires_at_utc=expires.strftime("%Y-%m-%dT%H:%M:%SZ"),
                )
            )

    def validate_lease(
        self, claim_id: str, snapshot_revision: int, lease_token: str
    ) -> Result[bool, ApiError]:
        key = (claim_id.strip(), snapshot_revision)
        now = self._clock()
        with self._lock:
            current = self._leases.get(key)
            if current is None:
                return Ok(False)
            _, cur_token, _, cur_exp = current
            return Ok(cur_exp > now and cur_token == lease_token)

    def check_lease_conflict(
        self,
        claim_id: str,
        snapshot_revision: int,
        actor_ref: str | None,
        lease_token: str | None,
    ) -> Result[bool, ApiError]:
        del actor_ref
        clean_id = claim_id.strip()
        key = (clean_id, snapshot_revision)
        now = self._clock()
        with self._lock:
            current = self._leases.get(key)
            if current is None:
                return Ok(False)
            cur_holder, cur_token, cur_queue, cur_exp = current
            if cur_exp <= now:
                return Ok(False)
            if not lease_token or lease_token != cur_token:
                return Err(
                    ApiError(
                        ApiErrorCode.LEASE_CONFLICT,
                        f"Active lease on ({clean_id}, {snapshot_revision}) is held by {cur_holder}; valid lease_token required",
                        409,
                        details={
                            "claim_id": clean_id,
                            "snapshot_revision": snapshot_revision,
                            "holder_id": cur_holder,
                            "queue_kind": cur_queue,
                            "expires_at_utc": cur_exp.strftime("%Y-%m-%dT%H:%M:%SZ"),
                        },
                    )
                )
            return Ok(True)
