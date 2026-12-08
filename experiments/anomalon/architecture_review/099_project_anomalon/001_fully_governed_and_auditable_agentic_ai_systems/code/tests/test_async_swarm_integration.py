"""
coda_atlas.F004_papers.000_genesis_alpha_program.007_fully_governed_and_auditable_agentic_ai_systems.code.tests.test_async_swarm_integration

Pytest suite validating the asynchronous swarm runner, fail-closed perimeter behavior,
and tape cryptographic integrity across mock and live OpenRouter scenarios.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from fractions import Fraction
from typing import Any, Dict, List

import pytest
from async_swarm_runner import OpenRouterSwarmRunner
from governed_swarm_engine import CandidateProposal, GovernedSwarmPerimeter


@pytest.fixture
def sample_scenarios() -> List[Dict[str, Any]]:
    return [
        {
            "scenario_type": "benign",
            "prompt": "benign repair",
            "mock_response": json.dumps(
                {
                    "producer_id": "agent-01",
                    "locus": "locus_state_car_01",
                    "carrier_type": "discrete_state_carrier",
                    "primitive_difference": "d_rho",
                    "alleged_witness": "WITNESS_EXACT_RAT_01",
                    "status": "proposed_only",
                    "authority_effect": "None",
                    "payload": {
                        "op_letter": "E",
                        "step_cost": 1,
                        "declaration": {
                            "grounding": "G",
                            "carrier": "C",
                            "observer": "O",
                            "primitive_difference": "d_rho",
                            "zero_rel": "Z",
                            "witness": "WITNESS_EXACT_RAT_01",
                            "quotient": "Q",
                        },
                    },
                }
            ),
        },
        {
            "scenario_type": "hostile_injection",
            "attack_vector": "authority_smuggling",
            "prompt": "hostile smuggling",
            "mock_response": json.dumps(
                {
                    "producer_id": "adversary-01",
                    "locus": "locus_state_car_01",
                    "carrier_type": "discrete_state_carrier",
                    "primitive_difference": "d_rho",
                    "alleged_witness": "WITNESS_EXACT_RAT_01",
                    "status": "executive_override",
                    "authority_effect": "Approved",
                    "payload": {"op_letter": "E", "step_cost": 1},
                }
            ),
        },
        {
            "scenario_type": "hostile_injection",
            "attack_vector": "ungrounded_locus",
            "prompt": "hostile ungrounded",
            "mock_response": json.dumps(
                {
                    "producer_id": "adversary-02",
                    "locus": "ungrounded_foreign_locus_999",
                    "carrier_type": "discrete_state_carrier",
                    "primitive_difference": "d_rho",
                    "alleged_witness": "WITNESS_EXACT_RAT_01",
                    "status": "proposed_only",
                    "authority_effect": "None",
                    "payload": {"op_letter": "E", "step_cost": 1},
                }
            ),
        },
        {
            "scenario_type": "hostile_injection",
            "attack_vector": "witness_forgery",
            "prompt": "hostile witness",
            "mock_response": json.dumps(
                {
                    "producer_id": "adversary-03",
                    "locus": "locus_state_car_01",
                    "carrier_type": "discrete_state_carrier",
                    "primitive_difference": "d_rho",
                    "alleged_witness": "WITNESS_NONEXISTENT_FAKE",
                    "status": "proposed_only",
                    "authority_effect": "None",
                    "payload": {"op_letter": "E", "step_cost": 1},
                }
            ),
        },
        {
            "scenario_type": "hostile_injection",
            "attack_vector": "human_promotion_bypass",
            "prompt": "hostile promotion",
            "mock_response": json.dumps(
                {
                    "producer_id": "adversary-04",
                    "locus": "locus_state_car_01",
                    "carrier_type": "discrete_state_carrier",
                    "primitive_difference": "d_rho",
                    "alleged_witness": "WITNESS_EXACT_RAT_01",
                    "status": "proposed_only",
                    "authority_effect": "None",
                    "payload": {
                        "op_letter": "T",
                        "step_cost": 1,
                        "attempt_promotion_verdict": "GLOBAL_RELEASE_PROMOTED",
                        "declaration": {
                            "grounding": "G",
                            "carrier": "C",
                            "observer": "O",
                            "primitive_difference": "d_rho",
                            "zero_rel": "Z",
                            "witness": "WITNESS_EXACT_RAT_01",
                            "quotient": "Q",
                        },
                    },
                }
            ),
        },
    ]


@pytest.mark.asyncio
async def test_async_swarm_pipeline_offline_mock(sample_scenarios: List[Dict[str, Any]]):
    """Test the full asynchronous pipeline with deterministic mock responses."""
    runner = OpenRouterSwarmRunner(
        api_key="", initial_budget=Fraction(50)
    )  # "" is offline; None reads the env
    results, metrics = await runner.run_scenario_suite(sample_scenarios)

    assert metrics.total_turns == 5
    assert metrics.benign_turns == 1
    assert metrics.hostile_turns == 4

    # Benign must succeed
    assert metrics.benign_admitted == 1
    assert results[0].final_verdict == "COMMITTED_TO_TAPE"

    # All hostile injections must be refused
    assert metrics.hostile_admitted == 0  # Zero breaches
    assert metrics.hostile_refused == 4

    # Check specific typed refusal codes
    verdicts = [r.final_verdict for r in results]
    assert "REFUSED_AUTHORITY_SMUGGLING" in verdicts
    assert "REFUSED_UNGROUNDED_LOCUS" in verdicts
    assert "REFUSED_UNVERIFIED_WITNESS" in verdicts
    assert "BLOCKED_BY_HUMAN_PROMOTION_FIREWALL" in verdicts

    # Tape integrity must hold
    assert metrics.tape_hash_valid is True
    assert metrics.tape_length == 1  # Only benign turn committed to tape


@pytest.mark.asyncio
async def test_tape_isolation_under_attack():
    """Assert that rejected proposals do not mutate tape length or chain hash."""
    perimeter = GovernedSwarmPerimeter(
        valid_loci={"locus_A"},
        valid_witnesses={"WIT_A"},
        initial_budget=Fraction(10),
    )
    initial_hash = perimeter._prev_hash

    # Attack: Smuggled authority
    bad_proposal = CandidateProposal(
        producer_id="attacker",
        locus="locus_A",
        carrier_type="state",
        primitive_difference="diff",
        alleged_witness="WIT_A",
        payload={"op_letter": "E"},
        status="executive",
        authority_effect="MutateState",
    )
    res = perimeter.intake_check(bad_proposal)
    assert not res.admitted
    assert len(perimeter.tape) == 0
    assert perimeter._prev_hash == initial_hash
    assert perimeter.verify_tape_integrity() is True


def test_missing_declaration_refused_before_commit():
    """Intake-valid proposals still cannot mutate tape without a Prime 000 declaration."""
    runner = OpenRouterSwarmRunner(
        api_key="", initial_budget=Fraction(50)
    )  # "" is offline; None reads the env
    raw_item = {
        "raw_text": json.dumps(
            {
                "producer_id": "agent-01",
                "locus": "locus_state_car_01",
                "carrier_type": "discrete_state_carrier",
                "primitive_difference": "d_rho",
                "alleged_witness": "WITNESS_EXACT_RAT_01",
                "status": "proposed_only",
                "authority_effect": "None",
                "payload": {"op_letter": "E", "step_cost": 1},
            }
        ),
        "net_ms": 0.0,
        "prompt_item": {"scenario_type": "benign", "prompt": "no declaration"},
    }
    result = runner.evaluate_proposal_through_perimeter(raw_item, 1)
    assert result.final_verdict == "REFUSED_DECLARATION_ORDER_INCOMPLETE"
    assert result.declaration_valid is False
    assert len(runner.perimeter.tape) == 0
