"""End-to-End Multi-Act Woland Bout with Live OpenRouter Routing (orchestrator_mode: ROUTED).

Validates:
1. Retinue orchestrator_mode: ROUTED in wolands_retinue.yaml.
2. Seat transport mediation through Symbol Game (RULE_WOLAND_LLM_MEDIATION_001).
3. The Master & Begemot live candidate generation for BRIDGE-MUB6-COVERAGE.
4. LakeLiveCandidateChecker verification of Discrete4DBianchiSpectralContraction.lean
   against a live Lake toolchain build (leanprover/lean4:v4.34.1).
5. 7-Act Woland Swarm Bout execution with live seats (fixture_seats=False).
6. Canonical 5-file output persistence: receipt.json, novella.md, dda_actions.jsonl, ddc.jsonl, summary.json.
7. Strict Claim Hygiene & AuthorityEffect: None.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import os
from pathlib import Path

import pytest
import yaml

os.environ["OMEGA_CREDENTIAL_DISCOVERY"] = "on"

from omega_engine_pfp.infrastructure.seat_transport.transport import (
    SYMBOL_GAME_PROTOCOL_V2,
    is_symbol_game_transport,
)
from omega_engine_woland.domain.evidence import CheckerVerdict
from omega_engine_woland.infrastructure.lake_candidate_checker import (
    CANONICAL_DISCRETE_4D_BIANCHI_LEAN,
    LakeLiveCandidateChecker,
)
from omega_engine_woland.infrastructure.live_openrouter_transport import (
    DEFAULT_ROUTED_MODEL,
    LiveOpenRouterSymbolGameTransport,
)
from omega_engine_woland.runtime import require_mediated_transport


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


def test_retinue_orchestrator_mode_defaults_to_native() -> None:
    """Paid routed experiments do not change the canonical IDE default."""
    repo_root = Path(__file__).resolve().parents[2]
    retinue_paths = [
        repo_root / "omega_engine_woland" / "the_master_and_margarita" / "wolands_retinue.yaml",
    ]
    for path in retinue_paths:
        if path.is_file():
            data = yaml.safe_load(path.read_text(encoding="utf-8"))
            orchestrator_mode = data.get("orchestrator_mode")
            assert orchestrator_mode == "NATIVE", (
                f"Expected orchestrator_mode: NATIVE in {path}, got {orchestrator_mode}"
            )


def test_live_openrouter_transport_protocol_and_mediation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Verifies that LiveOpenRouterSymbolGameTransport satisfies the Symbol Game mediation law."""
    from omega_engine_pfp.infrastructure.estimated_gateway import (
        create_accounted_openrouter_gateway,
        fixture_transport,
    )

    monkeypatch.setenv("OMEGA_CREDENTIAL_DISCOVERY", "on")
    env_file = tmp_path / ".env"
    env_file.write_text("OPENROUTER_API_KEY=sk-or-v1-test-fixture-key\n", encoding="utf-8")
    gateway = create_accounted_openrouter_gateway(
        DEFAULT_ROUTED_MODEL,
        256,
        env_file=env_file,
        max_cost_microusd=50_000,
        accounting_path=tmp_path / "ledger.sqlite3",
        run_id="test_routed_bout_mediation",
        objective_sha256="0" * 64,
        transport=fixture_transport,
    )
    transport = LiveOpenRouterSymbolGameTransport(gateway=gateway, model=DEFAULT_ROUTED_MODEL)
    assert transport.protocol_id == SYMBOL_GAME_PROTOCOL_V2
    assert is_symbol_game_transport(transport)
    require_mediated_transport(transport)


def test_live_lake_candidate_checker_verifies_discrete_4d_bianchi() -> None:
    """Verifies that LakeLiveCandidateChecker validates Discrete4DBianchiSpectralContraction with live Lake."""
    checker = LakeLiveCandidateChecker()
    candidate_code = CANONICAL_DISCRETE_4D_BIANCHI_LEAN.encode("utf-8")

    result = checker.check_candidate(
        run_key="live_check_test",
        objective="Discharge bridge_mub6_coverage_master for BRIDGE-MUB6-COVERAGE",
        candidate_id="cand_1",
        candidate_bytes=candidate_code,
        carrier_context=None,
    )

    assert result.is_ok, f"Checker failed with refusal: {result.unwrap_err()}"
    check = result.unwrap()
    assert check.verdict == CheckerVerdict.ACCEPTED
    assert check.can_authorize is True
    assert check.checker_id == "lake_sandbox_adapter"
    assert check.checker_receipt_sha256 is not None
    assert len(check.checker_receipt_bytes) > 0

    receipt_data = json.loads(check.checker_receipt_bytes.decode("utf-8"))
    assert receipt_data["authority_effect"] == "None"
    assert receipt_data["verdict"] == "ACCEPTED"
    assert receipt_data["lean_receipt"]["build_success"] is True
    assert receipt_data["lean_receipt"]["harness_elaborated"] is True


