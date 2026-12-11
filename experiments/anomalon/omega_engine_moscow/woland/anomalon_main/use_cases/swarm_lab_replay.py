"""Replay one sealed swarm-lab.run.v2 document.

AuthorityEffect: None.

v1, a forged fingerprint, a missing metrics object, and an unknown action
raise ``ValueError``. Replaying a block does not admit it. Admission is
``action is SwarmAction.commit``. This module does not import ``workflows.*``
and does not re-execute a host.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass

from omega_engine_woland.domain.canonical import canonical_json_bytes
from omega_engine_woland.use_cases.swarm_action import SwarmAction

_DROPPED = frozenset({"replay_fingerprint", "metrics", "branch_execution"})
_DROPPED_METRICS = frozenset({"elapsed_ns", "controller_and_certificate_ns"})


@dataclass(frozen=True)
class SwarmReplay:
    action: SwarmAction

    @property
    def admitted(self) -> bool:
        return self.action is SwarmAction.commit


def fingerprint(run: dict) -> str:
    if type(run) is not dict:
        raise ValueError("swarm run must be an object")
    metrics = run.get("metrics")
    if type(metrics) is not dict:
        raise ValueError("swarm run metrics must be an object")
    stable = {key: value for key, value in run.items() if key not in _DROPPED}
    stable["metrics"] = {key: value for key, value in metrics.items() if key not in _DROPPED_METRICS}
    try:
        payload = canonical_json_bytes(stable)
    except (TypeError, ValueError) as exc:
        raise ValueError("swarm run is not canonically hashable") from exc
    return hashlib.sha256(payload).hexdigest()


def replay_swarm_run(document: dict) -> SwarmReplay:
    if type(document) is not dict:
        raise ValueError("swarm run must be an object")
    if document.get("schema") != "swarm-lab.run.v2":
        raise ValueError("schema must be swarm-lab.run.v2")
    if document.get("replay_fingerprint") != fingerprint(document):
        raise ValueError("stored decision content changed")
    try:
        action = SwarmAction(document.get("action"))
    except ValueError as exc:
        raise ValueError("action must be block, defer, or commit") from exc
    return SwarmReplay(action=action)
