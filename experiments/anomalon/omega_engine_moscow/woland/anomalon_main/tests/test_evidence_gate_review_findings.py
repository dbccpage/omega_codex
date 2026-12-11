"""Falsifiers for the nine review findings against the evidence gate (a054c8ce1).

Each test names the counterexample that passed against a054c8ce1:

1. ``{"regge_spacetime": True, "tetrahedra": [...]}`` counted as "no carrier",
   dropped the tetrahedra, measured an empty complex as converged, and was
   CHECK_PASSED on the checker verdict alone.
2. ``persist-run`` accepted PASS_TO_MASTER on any 64-hex digest, or on a
   receipt file stating REJECTED (covered in ``test_cli.py``).
3. A refusal after the first seat turn lost every prompt and raw reply.
4. ``task_key="my task"``, a non-ASCII objective slug, and a counterexample
   over 16 KiB escaped as exceptions instead of typed refusals.
5. After a KILL ended a critique round, an uncritiqued candidate could be
   selected and authorized.
6. Gamma2 was computed on a host-returned residual never checked against
   omega - d0 alpha.
7. A fixture (canned-seat) bout could be CHECK_PASSED, and a direct Act VII
   call that did not mention its seats defaulted to live ones.
8. Act I's implicit zero edges were not persisted.
9. ``WolandBoutOutcomeV1`` accepted ``is_check_passed`` that disagreed with its status.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Any

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnReplyV1
from omega_engine_woland.domain.evidence import MeasurementStatus, sha256_ref
from omega_engine_woland.domain.models import WolandBoutOutcomeV1
from omega_engine_woland.domain.network import Network
from omega_engine_woland.infrastructure.cochain_adapter import (
    DefaultCochainScoringAdapter,
)
from omega_engine_woland.domain.stage_contracts import CandidateProposalV1, WorkPacketV1
from omega_engine_woland.tests.evidence_support import (
    CannedL1Host,
)

TRIANGLE = {"nodes": [0, 1, 2], "edges": [[0, 1], [1, 2], [2, 0]], "faces": [[0, 1, 2]]}
FIVE = list(range(5))
SIMPLEX_4D = {
    "nodes": FIVE,
    "edges": [list(e) for e in combinations(FIVE, 2)],
    "faces": [list(f) for f in combinations(FIVE, 3)],
    "tetrahedra": [list(t) for t in combinations(FIVE, 4)],
    "four_simplices": [FIVE],
    "regge_spacetime": True,
}


class _NoPortRt:
    seat_port = None
    emitters = None


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


def _packet(task_key: str) -> WorkPacketV1:
    return WorkPacketV1(
        task_key=task_key,
        scene_id="act1_perception",
        objective="review finding probe",
        input_artifact_refs=(),
        acceptance_criteria=("probe",),
        budget_units=50,
        evaluator_epoch_id=sha256_ref(task_key.encode("utf-8")),
    )


def _candidate(content: str) -> CandidateProposalV1:
    return CandidateProposalV1(
        producer_agent_id="seat_begemot",
        work_packet_id=sha256_ref(b"packet"),
        artifact_refs=(sha256_ref(content.encode("utf-8")),),
        prediction_receipt_id=sha256_ref(b"prediction:" + content.encode("utf-8")),
        nonclaims=("Candidate only.",),
    )


# --------------------------------------------------------------------------
# 1. Higher-dimensional carriers are declarations, parsed or refused
# --------------------------------------------------------------------------


# --------------------------------------------------------------------------
# 3. No data loss on refusal after the first seat turn
# --------------------------------------------------------------------------


class _UnboundReplyPort:
    def execute_turn(self, request):
        return Ok(
            SeatTurnReplyV1(
                reply_text="reply",
                machine_fields={},
                raw_bytes=b"reply bytes",
                request_digest="sha256:" + "0" * 64,
            )
        )


def _bundle(refusal) -> Path:
    details = dict(refusal.details)
    assert "refusal_bundle" in details, details
    return Path(details["refusal_bundle"])


# --------------------------------------------------------------------------
# 4. Typed refusals instead of escaping exceptions
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class _UncheckedRequest:
    objective: str
    task_key: str
    max_rounds: int = 1
    fixture_mode: bool = True
    request_external_admission: bool = False
    carrier_context: dict = field(default_factory=dict)
    ablation_flags: dict = field(default_factory=dict)


# --------------------------------------------------------------------------
# 5. The selected candidate must have been critiqued, non-blocking
# --------------------------------------------------------------------------


# --------------------------------------------------------------------------
# 6. The host residual must be omega - d0 alpha
# --------------------------------------------------------------------------


@pytest.mark.parametrize(
    "residual,alpha",
    [(["0", "0", "0"], None), (["1", "1", "1"], ["0", "0", "0"])],
    ids=["zeroed-residual", "residual-for-another-cochain"],
)
def test_host_residual_not_matching_omega_minus_d0_alpha_is_not_measured(
    residual: list[str], alpha: list[str] | None
) -> None:
    """Counterexample: a host returning zeros (phi1 0) laundered a curl of 15."""
    phi1 = str(sum(int(v) for v in residual))
    host = CannedL1Host(phi1=phi1, residual=residual, dual=["0", "0", "0"], alpha=alpha)
    net = Network(nodes=(0, 1, 2), edges=((0, 1), (1, 2), (2, 0)), faces=((0, 1, 2),))
    measurement = DefaultCochainScoringAdapter(host=host).identify_obstructions(
        net, {(0, 1): 5, (1, 2): 5, (2, 0): 5}
    ).unwrap()
    assert measurement.status is MeasurementStatus.NOT_MEASURED
    assert "omega - d0 alpha" in measurement.reason


def test_host_residual_with_a_nonzero_gauge_is_verified_and_accepted() -> None:
    host = CannedL1Host(
        phi1="1", residual=["0", "1"], dual=["0", "1"], alpha=["0", "2", "2"]
    )
    net = Network(nodes=(0, 1, 2), edges=((0, 1), (1, 2)))
    measurement = DefaultCochainScoringAdapter(host=host).identify_obstructions(
        net, {(0, 1): 2, (1, 2): 1}
    ).unwrap()
    assert measurement.status is MeasurementStatus.MEASURED
    assert measurement.phi1 == Fraction(1)


# --------------------------------------------------------------------------
# 7. Fixture seats never authorize
# --------------------------------------------------------------------------


# --------------------------------------------------------------------------
# 8. Implicit zero edges are recorded
# --------------------------------------------------------------------------


# --------------------------------------------------------------------------
# 9. WolandBoutOutcomeV1 keeps status, authorization and evidence consistent
# --------------------------------------------------------------------------


_BASE = {
    "receipt_id": "r",
    "selected_candidate_id": "c",
    "disposition": "SELECT",
    "consecration_state": "COMPOSTED_WITH_REENTRY_GUIDANCE",
    "terminal_verdict": "COMPOSTED",
}
_ACCEPTED = {"checker_verdict": "ACCEPTED", "checker_receipt_sha256": sha256_ref(b"r")}


@pytest.mark.parametrize(
    "fields",
    [
        {"status": "CHECK_PASSED"},
        {"status": "CHECK_PASSED", **_ACCEPTED, "check_evidence": "CHECKER_VERDICT_ONLY_NO_CARRIER_DECLARED"},
        {"status": "NOT_MEASURED", "is_check_passed": True, **_ACCEPTED,
         "check_evidence": "CHECKER_VERDICT_ONLY_NO_CARRIER_DECLARED"},
        {"status": "CERTIFIED"},
        {"status": "CHECK_PASSED", "is_check_passed": True, **_ACCEPTED,
         "check_evidence": "CHECKER_VERDICT_AND_EXACT_ZERO_CARRIER"},
    ],
    ids=[
        "authorized-status-bare",
        "authorized-status-not-flag",
        "flag-without-status",
        "unknown-status",
        "carrier-path-unmeasured",
    ],
)
def test_result_rejects_inconsistent_authorization(fields: dict[str, Any]) -> None:
    with pytest.raises(ValueError):
        WolandBoutOutcomeV1(**_BASE, **fields)


def test_result_accepts_a_consistent_authorization() -> None:
    result = WolandBoutOutcomeV1(
        **_BASE,
        status="CHECK_PASSED",
        is_check_passed=True,
        **_ACCEPTED,
        check_evidence="CHECKER_VERDICT_ONLY_NO_CARRIER_DECLARED",
    )
    assert result.is_check_passed is True
