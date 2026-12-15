"""Production connector falsifiers. AuthorityEffect: None."""

from __future__ import annotations

import json
from dataclasses import asdict

import pytest

from omega_engine_woland.domain.evidence import CheckerVerdict, sha256_ref
from omega_engine_woland.domain.models import SymbolGameRequestV1, WolandBoutRequestV1
from omega_engine_woland.infrastructure.symbol_game_checker import (
    SymbolGameCandidateChecker,
)
from omega_engine_woland.runtime import build_woland_service
from omega_engine_woland.domain.stage_contracts import CandidateProposalV1

CASE = {"challenge": "c011", "nodes": ["a", "b"], "edges": [["a", "b"]], "claims": {"a->b": "1/10"}}
SOLUTION = {"status": "SOLVED", "phi1": "0", "potential": {"a": "0", "b": "1/10"}, "repair": {}, "dual": {}}


def checked(solution):
    payload = json.dumps(solution).encode()
    candidate = CandidateProposalV1(
        producer_agent_id="seat_begemot", work_packet_id=sha256_ref(b"request"),
        artifact_refs=(sha256_ref(payload),), prediction_receipt_id=sha256_ref(b"prediction"),
        nonclaims=("Finite certificate only.",),
    )
    checker = SymbolGameCandidateChecker(SymbolGameRequestV1(json.dumps(CASE)))
    check = checker.check_candidate(run_key="connector", objective="check exact c011",
        candidate_id=candidate.candidate_id, candidate_bytes=payload, carrier_context=None).unwrap()
    return candidate, check


def test_versioned_requests_and_composition_binding(tmp_path):
    request = WolandBoutRequestV1(objective="check", task_key="versioned")
    assert asdict(request)["schema_version"] == "omega.woland.bout-request.v1"
    sg = SymbolGameRequestV1(json.dumps(CASE))
    service = build_woland_service(tmp_path, symbol_game_request=sg)
    assert service.native_execution.symbol_game_request == sg
    with pytest.raises(ValueError, match="float tokens"):
        SymbolGameRequestV1(json.dumps({**CASE, "claims": {"a->b": 0.1}}))
    with pytest.raises(ValueError, match="c011"):
        SymbolGameRequestV1('{"challenge":"c012"}')


@pytest.mark.parametrize("raw", [
    '{"status":"UNKNOWN",' + json.dumps(SOLUTION)[1:],
    json.dumps(SOLUTION).replace('"b": "1/10"', '"b": "99", "b": "1/10"'),
])
def test_duplicate_candidate_keys_cannot_be_certified(raw):
    checker = SymbolGameCandidateChecker(SymbolGameRequestV1(json.dumps(CASE)))
    checked = checker.check_candidate(run_key="duplicate", objective="Check exact bytes",
        candidate_id="candidate-1", candidate_bytes=raw.encode(), carrier_context=None).unwrap()
    assert checked.verdict is CheckerVerdict.REJECTED
    assert "duplicate JSON key" in checked.reason
    assert checked.candidate_content_sha256 == sha256_ref(raw.encode())


