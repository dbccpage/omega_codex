"""Live residual pathspec operator (SCALE-002 S3).

- Gate paper path to estate published tree (pathspec law)
- Prefer docs/scale_claim_queue.yaml for SCALE demos (research queue untouched)
- One-row claim select → improver panel (fixture OK)
- Deny-only HOLD/REJECT compatibility receipts; ACCEPT always refused
- No package body apply; panel applied always false

AuthorityEffect: None. Does not claim GlobalGreen. stage_5 not invoked.
"""

from __future__ import annotations

import json
import uuid
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path, PureWindowsPath
from typing import Any

from omega_engine_woland.domain.research.protocols import ProposalGatewayPort

from omega_engine_woland.domain.research.authorization import (
    AuthorizationError,
    AuthorizationReceipt,
    Decision,
    proposal_hash_from_text,
)
from omega_engine_woland.use_cases.research.skill_panel_driver import (
    SkillPanelDriver,
    SkillPanelError,
    SkillPanelReceipt,
)
from omega_engine_woland.use_cases.research.stage5_on_demand import (
    skip_stage5_on_demand,
)

AUTHORITY_EFFECT = "None"
SCHEMA_VERSION = "omega.oears.live_residual_receipt.v1"
SPRINT = "sprint_ort_oears_scale_002_s3"

DEFAULT_ESTATE_SEGMENTS = (
    "omega_engine/research/published",
    "omega_engine/research/unpublished",
)

RESIDUAL_NO_ACCEPT = "OEARS-SCALE-002-NO-ACCEPT-NO-APPLY"
# Historical compatibility identifier, not evidence of an available ACCEPT path.
RESIDUAL_HUMAN_ACCEPT_PROVEN = "OEARS-SCALE-002-HUMAN-ACCEPT-PATH"


class LiveResidualError(ValueError):
    """Illegal live residual pathspec operation."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _estate_segment_parts(
    estate_segments: tuple[str, ...],
) -> tuple[tuple[str, ...], ...]:
    """Validate every configured relative segment before any membership success."""
    if type(estate_segments) is not tuple or not estate_segments:
        raise LiveResidualError("invalid estate_segments: expected a nonempty tuple")
    segments = []
    for segment in estate_segments:
        if type(segment) is not str or not segment.strip() or "\0" in segment:
            raise LiveResidualError("invalid estate segment: expected a nonblank path")
        windows = PureWindowsPath(segment)
        parts = segment.replace("\\", "/").split("/")
        if windows.drive or windows.root or any(part in {".", ".."} for part in parts):
            raise LiveResidualError(
                "invalid estate segment: expected a relative path without dot components"
            )
        segments.append(tuple(part for part in parts if part))
    return tuple(segments)


def is_estate_paper_path(
    paper_path: Path | str,
    *,
    estate_segments: tuple[str, ...] = DEFAULT_ESTATE_SEGMENTS,
    repo_root: Path | str | None = None,
) -> bool:
    """Probe resolved path membership, not estate ownership or authorization.

    An explicit root is binding, including an empty string (the current working
    directory). Without a root, component-matched portable mirrors are permitted.
    """
    segments = _estate_segment_parts(estate_segments)
    try:
        paper = Path(paper_path).resolve()
        if repo_root is not None:
            root = Path(repo_root).resolve()
            candidates = []
            for parts in segments:
                candidate = root.joinpath(*parts).resolve()
                if candidate == root or not candidate.is_relative_to(root):
                    raise LiveResidualError(
                        "pathspec refuse: estate segment escapes repo_root"
                    )
                candidates.append(candidate)
            return any(paper.is_relative_to(candidate) for candidate in candidates)
    except (OSError, RuntimeError) as exc:
        raise LiveResidualError(
            "pathspec refuse: unable to resolve estate path"
        ) from exc
    paper_parts = paper.parts
    return any(
        paper_parts[start : start + len(parts)] == parts
        for parts in segments
        for start in range(len(paper_parts) - len(parts) + 1)
    )


def require_estate_paper_path(
    paper_path: Path | str,
    *,
    estate_segments: tuple[str, ...] = DEFAULT_ESTATE_SEGMENTS,
    repo_root: Path | str | None = None,
) -> Path:
    """Resolve and gate paper path to estate; raise if outside pathspec."""
    path = Path(paper_path)
    if not path.exists():
        raise LiveResidualError(f"paper_path does not exist: {path}")
    if path.is_file():
        path = path.parent
    path = path.resolve()
    if not is_estate_paper_path(
        path, estate_segments=estate_segments, repo_root=repo_root
    ):
        raise LiveResidualError(
            f"pathspec refuse: {path} is outside estate segments "
            f"{list(estate_segments)} (SCALE-002 S3 live residual law)"
        )
    return path


def proposal_hash_from_panel_receipt(panel: SkillPanelReceipt | dict[str, Any]) -> str:
    """Stable proposal hash from panel propose_receipt."""
    if isinstance(panel, SkillPanelReceipt):
        d = panel.to_dict()
    else:
        d = dict(panel)
    propose = d.get("propose_receipt") or {}
    if propose:
        payload = json.dumps(propose, sort_keys=True, default=str)
    else:
        payload = json.dumps(
            {
                "residual_id": d.get("residual_id"),
                "paper_path": d.get("paper_path"),
                "status": d.get("status"),
            },
            sort_keys=True,
        )
    return proposal_hash_from_text(payload)


def pre_tree_hash_from_panel(panel: SkillPanelReceipt | dict[str, Any]) -> str:
    """Normalize a supplied 64-hex fingerprint; never synthesize missing evidence.

    The panel's lightweight fingerprint is not a full-tree custody proof, and
    accepting its spelling does not authenticate its bytes or create authority.
    """
    if isinstance(panel, SkillPanelReceipt):
        raw = panel.tree_sha256
    else:
        raw = panel.get("tree_sha256")
    if type(raw) is str:
        digest = raw.strip().lower()
        if len(digest) == 64 and all(c in "0123456789abcdef" for c in digest):
            return digest
    raise LiveResidualError(
        "panel tree_sha256 must be a 64-character hexadecimal string"
    )


@dataclass
class LiveResidualReceipt:
    """Receipt for one live residual round with an optional deny-only decision."""

    receipt_id: str
    job_id: str
    paper_path: str
    residual_id: str
    status: str  # COMPLETED | REFUSED | REJECTED | HOLD
    estate_path_ok: bool = True
    panel_receipt: dict[str, Any] = field(default_factory=dict)
    claim_queue_receipt: dict[str, Any] = field(default_factory=dict)
    one_row_selected: bool = False
    authorization: dict[str, Any] = field(default_factory=dict)
    human_accept_proven: bool = False
    apply_allowed: bool = False
    applied: bool = False
    stage_5_invoked: bool = False
    stage_5_gate: dict[str, Any] = field(default_factory=dict)
    residual_open_ids: list[str] = field(default_factory=list)
    note: str = ""
    created_at_utc: str = ""
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise LiveResidualError("authority_effect must be None")
        if self.claims_global_green:
            raise LiveResidualError("live residual must not claim GlobalGreen")
        if self.applied:
            raise LiveResidualError(
                "live residual receipt must not set applied=True "
                "(ACCEPT/apply remains fenced by P3-07D/P3-07A)"
            )
        if self.stage_5_invoked:
            raise LiveResidualError("live residual must not invoke stage_5")
        if (
            self.status == "AUTHORIZED"
            or self.human_accept_proven
            or self.apply_allowed
        ):
            raise LiveResidualError(
                "ACCEPT/apply compatibility flags are fenced until P3-07D/P3-07A"
            )
        if not self.stage_5_gate:
            self.stage_5_gate = skip_stage5_on_demand().to_dict()
        if not self.created_at_utc:
            self.created_at_utc = _utc_now()

    def to_dict(self) -> dict[str, Any]:
        gate = dict(self.stage_5_gate)
        return {
            "schema_version": self.schema_version,
            "receipt_id": self.receipt_id,
            "job_id": self.job_id,
            "paper_path": self.paper_path,
            "residual_id": self.residual_id,
            "status": self.status,
            "estate_path_ok": self.estate_path_ok,
            "panel_receipt": dict(self.panel_receipt),
            "claim_queue_receipt": dict(self.claim_queue_receipt),
            "one_row_selected": self.one_row_selected,
            "authorization": dict(self.authorization),
            "human_accept_proven": self.human_accept_proven,
            "apply_allowed": self.apply_allowed,
            "applied": self.applied,
            "stage_5_invoked": self.stage_5_invoked,
            "stage_5": gate.get("stage_5") or gate.get("status") or "skipped_on_demand",
            "stage_5_gate": gate,
            "residual_open_ids": list(self.residual_open_ids),
            "note": self.note,
            "created_at_utc": self.created_at_utc,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "sprint": self.sprint,
        }


class LiveResidualDriver:
    """Pathspec live residual with deny-only HOLD/REJECT compatibility decisions."""

    def __init__(
        self,
        *,
        gateway: ProposalGatewayPort,
        job_id: str | None = None,
        tape_dir: Path | str | None = None,
        repo_root: Path | str | None = None,
    ) -> None:
        self.panel = SkillPanelDriver(gateway=gateway, job_id=job_id, tape_dir=tape_dir)
        self.job_id = self.panel.job_id
        self.repo_root = Path(repo_root).resolve() if repo_root is not None else None

    def run_live_residual_round(
        self,
        paper_path: Path | str,
        *,
        prefer_scale: bool = True,
        require_local_live: bool = False,
    ) -> LiveResidualReceipt:
        """Estate pathspec → one-row claim → improver panel (no apply)."""
        path = require_estate_paper_path(paper_path, repo_root=self.repo_root)
        try:
            panel = self.panel.run_improver_panel_from_claim_queue(
                path,
                require_local_live=require_local_live,
                prefer_scale=prefer_scale,
            )
        except SkillPanelError as exc:
            if "claim queue" in str(exc).lower():
                return LiveResidualReceipt(
                    receipt_id=str(uuid.uuid4()),
                    job_id=self.job_id,
                    paper_path=str(path),
                    residual_id="OEARS-SCALE-002-NO-CLAIM-QUEUE",
                    status="REFUSED",
                    estate_path_ok=True,
                    residual_open_ids=[
                        RESIDUAL_NO_ACCEPT,
                        "OEARS-SCALE-002-NO-CLAIM-QUEUE",
                    ],
                    note=f"claim queue refuse: {exc}",
                )
            raise LiveResidualError(str(exc)) from exc

        residuals = list(panel.residual_open_ids)
        if RESIDUAL_NO_ACCEPT not in residuals:
            residuals.append(RESIDUAL_NO_ACCEPT)

        gate = dict(panel.stage_5_gate or skip_stage5_on_demand().to_dict())
        return LiveResidualReceipt(
            receipt_id=str(uuid.uuid4()),
            job_id=self.job_id,
            paper_path=str(path),
            residual_id=panel.residual_id,
            status=panel.status,
            estate_path_ok=True,
            panel_receipt=panel.to_dict(),
            claim_queue_receipt=dict(panel.claim_queue_receipt or {}),
            one_row_selected=bool(panel.one_row_selected),
            stage_5_invoked=False,
            stage_5_gate=gate,
            residual_open_ids=residuals,
            note=(
                "Live residual pathspec round: panel propose only; "
                "ACCEPT/apply remains fenced by P3-07D/P3-07A; "
                f"stage_5={gate.get('status', 'skipped_on_demand')}."
            ),
        )

    def issue_human_decision(
        self,
        live: LiveResidualReceipt,
        *,
        operator_id: str,
        decision: Decision,
        note: str = "",
    ) -> LiveResidualReceipt:
        """Record deny-only compatibility decisions for a completed round."""
        if live.status != "COMPLETED":
            raise LiveResidualError(
                f"human decision only after COMPLETED panel; got {live.status!r}"
            )
        if decision == "ACCEPT":
            raise LiveResidualError(
                "authorization refused: ACCEPT is fenced until P3-07D"
            )

        prop = proposal_hash_from_panel_receipt(live.panel_receipt)
        pre = pre_tree_hash_from_panel(live.panel_receipt)
        try:
            auth = AuthorizationReceipt.issue(
                job_id=live.job_id,
                operator_id=operator_id,
                decision=decision,
                proposal_hash=prop,
                pre_tree_hash=pre,
                note=note or f"SCALE-002 S3 live residual {live.residual_id}",
            )
        except AuthorizationError as exc:
            raise LiveResidualError(f"authorization refused: {exc}") from exc

        residuals = list(live.residual_open_ids)

        status = {
            "REJECT": "REJECTED",
            "HOLD": "HOLD",
        }[decision]

        return LiveResidualReceipt(
            receipt_id=str(uuid.uuid4()),
            job_id=live.job_id,
            paper_path=live.paper_path,
            residual_id=live.residual_id,
            status=status,
            estate_path_ok=live.estate_path_ok,
            panel_receipt=dict(live.panel_receipt),
            claim_queue_receipt=dict(live.claim_queue_receipt),
            one_row_selected=live.one_row_selected,
            authorization=auth.to_dict(),
            human_accept_proven=False,
            apply_allowed=False,
            applied=False,
            stage_5_invoked=False,
            stage_5_gate=dict(live.stage_5_gate or skip_stage5_on_demand().to_dict()),
            residual_open_ids=residuals,
            note=(
                f"Human {decision} by {operator_id}; "
                "apply_allowed=False; compatibility apply remains fenced; "
                f"stage_5={(live.stage_5_gate or {}).get('status', 'skipped_on_demand')}."
            ),
        )


def refuse_apply_without_accept(live: LiveResidualReceipt | dict[str, Any]) -> None:
    """P3-01 hard law: the legacy live-residual apply signal always refuses."""
    if isinstance(live, LiveResidualReceipt):
        status = live.status
    else:
        status = str(live.get("status") or "")
    raise LiveResidualError(
        "package apply refused: external decision validation P3-07D and "
        f"canonical apply P3-07A are not delivered (status={status!r})"
    )


def run_fixture_live_residual_round(
    paper_path: Path | str,
    *,
    gateway: ProposalGatewayPort,
    job_id: str | None = None,
    tape_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
    prefer_scale: bool = True,
) -> dict[str, Any]:
    """Convenience: estate pathspec live residual → receipt dict."""
    driver = LiveResidualDriver(
        gateway=gateway, job_id=job_id, tape_dir=tape_dir, repo_root=repo_root
    )
    return driver.run_live_residual_round(
        paper_path, prefer_scale=prefer_scale
    ).to_dict()
