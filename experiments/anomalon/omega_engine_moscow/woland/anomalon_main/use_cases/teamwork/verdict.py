"""The teamwork verdict: the host checker decides, never a seat (Jeremy, 2026-11-12).

A run's verdict comes from one place: the last host recheck the run itself asked
for, replayed from the run's own history. Seat findings, Woland's judgment and the
narrative are proposals and cannot change it.

Which check counts (review of #1628, finding 1 and 2):

- Only an observation that answers a replayed ``recheck`` action counts. A host
  observation at any other stage that happens to carry a ``TaskCheck`` does not.
- The check must match what that action bound: checker id, command, initial task
  and acceptance source. The action binds the effective acceptance at its prefix,
  so a valid continuation successor (same checker, new source) is the one compared.
- If the last recheck is blocked, the verdict stays open, whatever an earlier
  recheck said.
- The checked acceptance must be the one in effect now. After a continuation
  installs a successor, an older check stays history until the successor is itself
  checked (``CURRENT_ACCEPTANCE_UNCHECKED``; second review of #1628).
- "The final candidate" is the run's final replayed artifact manifest, not the last
  build or repair. An admitted host-applied learn step may change files after the
  build; a recheck of those changed bytes is a check of the final candidate, and any
  change after the recheck leaves it ``CHECK_NOT_ON_FINAL_CANDIDATE``.

- ``CHECK_PASSED``: that check ran on the final candidate's exact artifacts and exited 0.
- ``CHECK_FAILED``: it ran on them and exited non-zero.
- ``OPEN_RESIDUAL``: anything else, with a named reason.

A passed check is evidence about the artifacts that the checker inspected. It is not
mathematical acceptance and not authorization. The record is derived from the whole
replayed run; on its own, detached from that run, it authenticates nothing. The
artifacts digest is a digest of the manifest of file digests the host reported, not
a byte readback; host custody is the trust assumption documented on ``TaskCheck``.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, Iterator

CHECK_PASSED = "CHECK_PASSED"
CHECK_FAILED = "CHECK_FAILED"
OPEN_RESIDUAL = "OPEN_RESIDUAL"
VERDICT_SCHEMA = "omega.woland.teamwork-verdict.v2"


def _artifacts_sha256(artifacts: dict[str, str]) -> str:
    raw = json.dumps(artifacts, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(raw.encode("ascii")).hexdigest()


def _open(reason: str, **extra: Any) -> dict[str, Any]:
    return {"schema_version": VERDICT_SCHEMA, "verdict": OPEN_RESIDUAL, "reason": reason,
            "decided_by": "host_check", "authority_effect": "None", **extra}


def recheck_pairs(run) -> Iterator[tuple[int, Any, Any]]:
    """Every (index, recheck action, observation) in the run, newest first.

    Only observations that carry a check or are blocked can answer a recheck, so
    only those are replayed.
    """
    if not any(item.check is not None or item.blocked for item in run.observations):
        return
    from .actions import replayed_actions

    actions = replayed_actions(run)  # W-02: one replay, not one per candidate observation
    for index in range(len(run.observations) - 1, -1, -1):
        item = run.observations[index]
        if item.check is None and not item.blocked:
            continue
        action = actions[index]
        if action is None or action.kind != "recheck" or action.action_id != item.action_id:
            continue
        yield index, action, item


def check_binding_mismatch(action, check) -> str | None:
    """Name the first field where a check departs from what its recheck action bound."""
    if check.checker_id != action.checker_id:
        return "CHECKER_ID"
    if tuple(check.command) != tuple(action.check_command):
        return "COMMAND"
    if check.initial_task_id != action.initial_task_id:
        return "INITIAL_TASK"
    if action.check_source_id and check.source_id != action.check_source_id:
        return "SOURCE"
    return None


def final_artifacts(run, producer) -> dict[str, str]:
    """The run's final candidate manifest, as its own actions bind it.

    A retinue run binds the merged artifacts of every observation (so a host-applied
    learn change counts); a legacy run binds the producer's artifacts.
    """
    from .actions import _merged_artifacts

    if run.retinue_plan is not None:
        return _merged_artifacts(run)
    return dict(producer.artifacts)


def current_acceptance_mismatch(run, action) -> str | None:
    """Name the field where the checked action departs from the acceptance in force now."""
    from .actions import _acceptance_fields
    from .brief import effective_acceptance

    checker_id, command, source_id, _paths = _acceptance_fields(run, effective_acceptance(run))
    if action.checker_id != checker_id:
        return "CHECKER_ID"
    if tuple(action.check_command) != tuple(command):
        return "COMMAND"
    if (action.check_source_id or "") != (source_id or ""):
        return "SOURCE"
    return None


def checker_verdict(run, producer) -> dict[str, Any]:
    """Decide the verdict from the last replayed recheck of this run.

    ``producer`` is the observation holding the final candidate (from the run's course).
    """
    if producer is None:
        return _open("NO_CANDIDATE")
    last = next(recheck_pairs(run), None)
    if last is None:
        unbound = run.acceptance_check is None and not run.checker_id.strip()
        return _open("NO_CHECKER_BOUND" if unbound else "NO_HOST_CHECK_ON_RECORD")
    _index, action, item = last
    bound = {"checker_id": action.checker_id, "command": list(action.check_command),
             "initial_task_id": action.initial_task_id, "source_id": action.check_source_id,
             "check_action_id": item.action_id, "check_stage": action.kind,
             "producer_artifacts_sha256": _artifacts_sha256(producer.artifacts),
             "final_artifacts_sha256": _artifacts_sha256(final_artifacts(run, producer))}
    stale = current_acceptance_mismatch(run, action)
    if stale is not None:
        return _open("CURRENT_ACCEPTANCE_UNCHECKED", mismatch=stale,
                     blocked=bool(item.blocked), **bound)
    if item.blocked:
        return _open("LAST_RECHECK_BLOCKED", blocked=True, **bound)
    check = item.check
    if check is None:
        return _open("NO_HOST_CHECK_ON_RECORD", **bound)
    facts = {**bound, "blocked": False, "exit_status": check.exit_status,
             "output_sha256": check.output_sha256,
             "artifacts_sha256": _artifacts_sha256(check.artifacts)}
    mismatch = check_binding_mismatch(action, check)
    if mismatch is not None:
        return _open("CHECK_BINDING_MISMATCH", mismatch=mismatch, **facts)
    if check.artifacts != final_artifacts(run, producer):
        return _open("CHECK_NOT_ON_FINAL_CANDIDATE", **facts)
    verdict = CHECK_PASSED if check.exit_status == 0 else CHECK_FAILED
    return {"schema_version": VERDICT_SCHEMA, "verdict": verdict, "reason": None,
            "decided_by": "host_check", "authority_effect": "None", **facts}
