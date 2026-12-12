"""Read retained dissent without turning later model agreement into a verdict."""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass

from .teamwork import TeamworkRun


def finding_dispositions(run: TeamworkRun) -> dict:
    """Derive a view of existing observations; create no governance records.

    OPEN compares exact finding text with the current unresolved frontier. It
    does not identify two issues as mathematically equivalent. Each entry carries
    the finding's typed scope and evidence pointer; a plain string reads as the
    whole task (review F11). Scope is the seat's claim, not a host check. A later observed
    repair attempt carries the objection; its presence does not establish resolution.
    """
    report = {
        "schema_version": "omega.woland.finding-dispositions.v1",
        "authority_effect": "None", "entries": [],
        "scope": "Retained observations and observed attempts; no verified resolution or council authority.",
    }
    if run.schema_version not in ("omega.woland.teamwork.v2", "omega.woland.teamwork.v3", "omega.woland.teamwork.v4"):
        return {**report, "status": "LEGACY_UNMEASURED", "open_findings": []}
    continuation = run.continuation_status  # Replays action and PFP bindings before readback.
    from .teamwork.actions import replayed_actions

    actions = []
    for action, observation in zip(replayed_actions(run), run.observations):  # W-02: one replay
        if action is None:
            raise ValueError("FINDING_HISTORY_INVALID: an observation lacks a pending action")
        actions.append((action, observation))
    entries = []
    open_findings = continuation["open_findings"]
    for index, (action, observation) in enumerate(actions):
        for finding, record in zip(observation.findings, observation.typed_findings):
            attempts = [{"action_id": later.action_id, "kind": later.kind,
                "worker": result.worker, "blocked": result.blocked,
                "result_candidate_sha256": _candidate_digest(result.content),
                "result_artifacts": dict(result.artifacts)}
                for later, result in actions[index + 1:]
                if later.kind in ("build", "repair") and finding in later.findings]
            disposition = ("OPEN" if finding in open_findings else (
                "CARRIED_TO_REPAIR" if attempts else "RETAINED_HISTORY"))
            entries.append({"finding": finding, "source_action_id": action.action_id,
                "role_id": action.role_id, "worker": observation.worker,
                "candidate_sha256": _candidate_digest(action.candidate),
                "candidate_artifacts": dict(action.artifacts), "source_blocked": observation.blocked,
                "disposition": disposition, "repair_attempts": attempts,
                "scope": record.scope.model_dump(mode="json"), "evidence_ref": record.evidence_ref,
                "resolution_verified": False,
                "communication": action.communication,
                "model": observation.metadata.get("model") or "",
                "claim_sha256": hashlib.sha256(record.claim.encode("utf-8")).hexdigest()})
    return {**report, "status": "DERIVED_FROM_REPLAYED_HISTORY",
        "open_findings": open_findings, "entries": entries}


def _candidate_digest(candidate: str) -> str:
    return hashlib.sha256(candidate.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class _AdmittedCheck:
    observation_index: int
    artifacts_sha256: str
    exit_status: int
    binding: tuple[str, tuple[str, ...], str, str]


def _admitted_check_outcomes(run: TeamworkRun) -> list[_AdmittedCheck]:
    """Host checks and their acceptance bindings, oldest first.

    Only unblocked observations answering a replayed recheck action, whose check
    matches what that action bound (checker, command, task, effective source).
    """
    from .teamwork.verdict import _artifacts_sha256, check_binding_mismatch, recheck_pairs

    rows = [_AdmittedCheck(index, _artifacts_sha256(item.check.artifacts), item.check.exit_status,
            (item.check.checker_id, tuple(item.check.command),
             item.check.initial_task_id, item.check.source_id))
            for index, action, item in recheck_pairs(run)
            if not item.blocked and item.check is not None
            and check_binding_mismatch(action, item.check) is None]
    return sorted(rows, key=lambda row: row.observation_index)


SEAT_CREDIT_LABELS = ("FAIL_THEN_PASS_WITH_REPAIR", "PASS_WITH_REPAIR", "NO_CHECK_ASSOCIATION")
_PROCESS_CODE = re.compile(r"^\S+:(residual:[A-Z0-9_]+|state:[a-z_]+)$")


def _scope_key(scope) -> str:
    return json.dumps(scope, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


def _credit_label(entry: dict, index_of: dict[str, int], checks) -> str:
    from .teamwork.verdict import _artifacts_sha256

    reviewed = _artifacts_sha256(entry["candidate_artifacts"])
    label = "NO_CHECK_ASSOCIATION"
    for attempt in entry["repair_attempts"]:
        at = index_of.get(attempt["action_id"])
        if attempt["blocked"] or at is None:
            continue
        repaired = _artifacts_sha256(attempt.get("result_artifacts", {}))
        after = next((check for check in checks
                      if check.observation_index > at and check.artifacts_sha256 == repaired), None)
        if after is None or after.exit_status != 0:
            continue
        failed_before = any(check.observation_index < at and check.artifacts_sha256 == reviewed
                            and check.exit_status != 0 and check.binding == after.binding
                            for check in checks)
        if failed_before:
            return "FAIL_THEN_PASS_WITH_REPAIR"
        label = "PASS_WITH_REPAIR"
    return label


def seat_credit(run: TeamworkRun, dispositions: dict | None = None) -> dict:
    """Associate each seat's findings with the run's own admitted host rechecks.

    These labels are associations, never confirmation that a finding was real. A
    whole-task check that failed before a repair and passed after it shows the
    candidate improved; it does not show that this finding caused it (review of
    #1628, finding 3). Confirming one finding needs a host witness for that finding,
    which typed, scoped findings (review F11) would supply; until then no label
    here claims it.

    - ``FAIL_THEN_PASS_WITH_REPAIR``: an admitted recheck failed on the reviewed
      candidate before a repair that carried the finding, and the first admitted
      recheck of that repair's bytes passed under the same checker, command, task
      and acceptance source. Results across acceptance successors are not comparable.
    - ``PASS_WITH_REPAIR``: the repair's bytes passed, but the reviewed candidate was
      not seen failing first.
    - ``NO_CHECK_ASSOCIATION``: anything else.

    Admitted rechecks are unblocked, answer a replayed recheck action, and match its
    checker, command, task and effective acceptance source. Order is the run's own
    observation order. Counts are integers. AuthorityEffect: None.

    Only a model seat (``communication == "pfp"``) is credited, once per
    (seat, scope, candidate, exact claim). A host process code is excluded.
    Each entry keeps ``excluded_as`` (null, or the reason it was not counted).
    """
    dispositions = finding_dispositions(run) if dispositions is None else dispositions
    checks = _admitted_check_outcomes(run)
    index_of: dict[str, int] = {}
    for index, item in enumerate(run.observations):
        index_of.setdefault(item.action_id, index)
    seats: dict[str, dict[str, int]] = {}
    entries = []
    excluded = {"non_model_seat": 0, "process_code": 0, "duplicate_finding": 0}
    seen: set[tuple] = set()
    for entry in dispositions.get("entries", []):
        label = (_credit_label(entry, index_of, checks) if "candidate_artifacts" in entry
                 else "NO_CHECK_ASSOCIATION")
        role = entry.get("role_id") or ""
        finding = entry.get("finding")
        if entry.get("communication") != "pfp":
            reason = "non_model_seat"
        elif isinstance(finding, str) and _PROCESS_CODE.match(finding):
            reason = "process_code"
        else:
            identity = (role, _scope_key(entry.get("scope")), entry.get("candidate_sha256"),
                        entry.get("claim_sha256"))
            if identity in seen:
                reason = "duplicate_finding"
            else:
                seen.add(identity)
                reason = None
        if reason is None:
            tally = seats.setdefault(role, {"findings": 0, **dict.fromkeys(SEAT_CREDIT_LABELS, 0)})
            tally["findings"] += 1
            tally[label] += 1
        else:
            excluded[reason] += 1
        entries.append({"role_id": role, "finding": entry["finding"],
            "scope": entry["scope"],
            "source_action_id": entry["source_action_id"], "association": label,
            "excluded_as": reason})
    return {"schema_version": "omega.woland.seat-credit.v3", "authority_effect": "None",
        "decided_by": "host_check", "claims_finding_confirmed": False,
        "seats": dict(sorted(seats.items())), "entries": entries, "excluded": excluded}
