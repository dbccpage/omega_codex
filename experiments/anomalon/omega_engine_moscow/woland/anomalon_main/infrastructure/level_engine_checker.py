"""Reuse the PFP finite Level Engine checker at Woland's candidate port.

The accepted predicate is only the bounded endpoint/separation obligation.
Fixture calibration remains RESEARCH_FIXTURE_REPLAY, never a theorem or a
new reach certificate. This adapter makes no provider calls.
"""

from __future__ import annotations

import json
from collections.abc import Mapping
from dataclasses import asdict
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_pfp.infrastructure.level_engine import EvidenceRefusal
from omega_engine_pfp.infrastructure.level_engine.finite_consumer import (
    FiniteLevelEngineConsumer,
)
from omega_engine_woland.domain.evidence import CandidateCheckV1, CheckerVerdict, sha256_ref


class LevelEngineCandidateChecker:
    """Task-bound projection into the existing CandidateCheckV1 evidence shape.

    Supply a consumer with the host's protected pairs and explicit resource
    context. Candidate text and carrier annotations cannot replace those inputs.
    Inject with build_woland_service(candidate_checker=checker); this does not
    add a Level Engine mode to the native C011-only live bout.
    """

    checker_id = "level_engine.edge_endpoints.finite.v1"

    def __init__(self, consumer: FiniteLevelEngineConsumer, *, run_key: str, objective: str) -> None:
        if type(consumer) is not FiniteLevelEngineConsumer:
            raise TypeError("an existing FiniteLevelEngineConsumer is required")
        if any(type(value) is not str or not value.strip() for value in (run_key, objective)):
            raise ValueError("run_key and objective must be nonempty task bindings")
        self.consumer = consumer
        self.run_key = run_key
        self.objective = objective

    def check_candidate(
        self, *, run_key: str, objective: str, candidate_id: str,
        candidate_bytes: bytes, carrier_context: Mapping[str, Any] | None,
    ) -> Result[CandidateCheckV1, Refusal]:
        del carrier_context
        if type(candidate_bytes) is not bytes or type(candidate_id) is not str or not candidate_id.strip():
            return Err(Refusal("LEVEL_ENGINE_CANDIDATE_INVALID",
                "A nonempty candidate ID and exact candidate bytes are required", __name__))
        digest = sha256_ref(candidate_bytes)
        try:
            if (run_key, objective) != (self.run_key, self.objective):
                raise EvidenceRefusal("LEVEL_ENGINE_TASK_BINDING_MISMATCH", "The host task differs")
            binding = self.consumer.prepare("edge_endpoints", candidate_bytes)
            checked = self.consumer.check("edge_endpoints", candidate_bytes, binding)
        except EvidenceRefusal as exc:
            return Ok(CandidateCheckV1(
                verdict=CheckerVerdict.NOT_MEASURED, candidate_id=candidate_id,
                candidate_content_sha256=digest, checker_id=self.checker_id,
                reason=f"{exc.code}: {exc}",
            ))
        verdict = CheckerVerdict.ACCEPTED if checked.accepted else CheckerVerdict.REJECTED
        reason = checked.candidate_code
        receipt = {
            "schema_version": "omega.woland.level-engine-check.v1",
            "authority_effect": "None", "run_key": run_key,
            "objective_sha256": sha256_ref(objective.encode("utf-8")),
            "candidate_id": candidate_id, "candidate_content_sha256": digest,
            "checker_id": self.checker_id, "verdict": verdict.value,
            "binding": asdict(checked.binding), "candidate_code": reason,
            "failed_clauses": list(checked.failed_clauses),
            "fixture_terminal": checked.replay.terminal,
            "evidence_grade": checked.evidence_grade,
            "scope": "Bounded endpoint/separation predicate; not a theorem or reach certificate",
        }
        raw = json.dumps(receipt, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
        return Ok(CandidateCheckV1(
            verdict=verdict, candidate_id=candidate_id, candidate_content_sha256=digest,
            checker_id=self.checker_id, checker_receipt_sha256=sha256_ref(raw),
            checker_receipt_bytes=raw, reason=reason,
        ))
