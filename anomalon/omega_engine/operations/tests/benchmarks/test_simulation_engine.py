# -*- coding: utf-8 -*-
"""Scoped unit and Landau verification tests for Simulation Engine & Live Adapter (F2.1, F2.2).

Clean Architecture Layer: Operations Scoped Tests
AuthorityEffect: None
"""

from __future__ import annotations

import json
import pytest

from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AuthorityEffectKind,
    AuthorityElevationError,
    BenchmarkVerdict,
    BudgetExhaustionRecord,
    CandidateType,
    ExhaustionStatus,
    LlmAdapterOutput,
    MachineBlockParseError,
    SchemaMismatchError,
    StepRecord,
    TokenUsage,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.live_adapter import (
    LiveLlmAdapter,
    MachineBlockParser,
    MockLlmProvider,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.simulation_engine import (
    DeterministicSimulationEngine,
)


# ==============================================================================
# 1. Deterministic Simulation Engine Tests (Feature F2.1)
# ==============================================================================

class TestDeterministicSimulationEngine:
    """Landau Classes 1-3: Budget monotonicity, hard ceiling, honest exhaustion."""

    @pytest.mark.parametrize("budget", [1, 10, 100, 1000])
    def test_budget_monotonic_depletion_and_accounting(self, budget: int) -> None:
        """Class 1: Budget decrements monotonically without underflow across all tiers."""
        sim = DeterministicSimulationEngine(compute_budget=budget)
        assert sim.total_budget == budget
        assert sim.remaining_budget == budget
        assert sim.step_count == 0
        assert not sim.is_exhausted

        spent = 0
        while sim.consume_step(cost=1, operation="step_test"):
            spent += 1
            assert sim.remaining_budget == budget - spent
            assert sim.remaining_budget >= 0

        assert spent == budget
        assert sim.remaining_budget == 0
        assert sim.is_exhausted
        assert sim.consume_step(cost=1, operation="overflow") is False
        assert sim.remaining_budget == 0

    def test_zero_negative_balances_hard_ceiling(self) -> None:
        """Class 1: Requests exceeding remaining budget are rejected without modifying state."""
        sim = DeterministicSimulationEngine(compute_budget=10)
        assert sim.consume_step(cost=7, operation="first") is True
        assert sim.remaining_budget == 3
        assert sim.step_count == 1

        # Attempt to consume 4 (exceeds 3)
        assert sim.consume_step(cost=4, operation="overshoot") is False
        # State must remain pristine
        assert sim.remaining_budget == 3
        assert sim.step_count == 1

        # Consuming exact remaining succeeds
        assert sim.consume_step(cost=3, operation="exact") is True
        assert sim.remaining_budget == 0
        assert sim.step_count == 2
        assert sim.is_exhausted

    def test_neg_invalid_budget_and_cost_values(self) -> None:
        """Class 2: Negative and non-integer inputs raise ValueError."""
        with pytest.raises(ValueError, match="compute_budget must be >= 1"):
            DeterministicSimulationEngine(compute_budget=0)

        with pytest.raises(ValueError, match="compute_budget must be >= 1"):
            DeterministicSimulationEngine(compute_budget=-5)

        with pytest.raises(ValueError, match="tokens_per_step must be >= 1"):
            DeterministicSimulationEngine(compute_budget=10, tokens_per_step=0)

        sim = DeterministicSimulationEngine(compute_budget=10)
        with pytest.raises(ValueError, match="cost must be a non-negative integer"):
            sim.consume_step(cost=-1, operation="neg_cost")

        with pytest.raises(ValueError, match="operation must be a non-empty string"):
            sim.consume_step(cost=1, operation="")

    def test_token_budget_consumption_and_conversion(self) -> None:
        """Class 5 (Differential): Token consumption converts accurately to discrete step units."""
        sim = DeterministicSimulationEngine(compute_budget=20, tokens_per_step=100)
        # 150 prompt + 150 completion = 300 tokens -> ceil(300 / 100) = 3 steps
        assert sim.consume_tokens(prompt_tokens=150, completion_tokens=150) is True
        assert sim.remaining_budget == 17
        assert sim.step_count == 1
        assert sim.total_tokens_spent == 300

        # Overshoot token consumption
        assert sim.consume_tokens(prompt_tokens=1800, completion_tokens=0) is False
        assert sim.remaining_budget == 17

    def test_honest_budget_exhaustion_record(self) -> None:
        """Class 3 (Pinned): Honest exhaustion records BoundedWithUnjoinedPeak per THREAT_MODEL.md §T7."""
        sim = DeterministicSimulationEngine(compute_budget=5)
        sim.consume_step(cost=5, operation="deplete")
        assert sim.is_exhausted

        rec = sim.get_exhaustion_record()
        assert isinstance(rec, BudgetExhaustionRecord)
        assert rec.status == BenchmarkVerdict.BOUNDED_WITH_OPEN_RESIDUAL.value
        assert rec.verdict == ExhaustionStatus.BOUNDED_WITH_UNJOINED_PEAK.value
        assert rec.steps_inspected == 1
        assert rec.step_budget == 5
        assert rec.authority_effect == AuthorityEffectKind.NONE.value

    def test_step_record_exact_type_equality(self) -> None:
        """Class 1: StepRecord value object enforces exact-type equality."""
        fixed_ts = 1700000000.0
        r1 = StepRecord(1, "op", 1, 9, timestamp=fixed_ts, tokens_consumed=0)
        r2 = StepRecord(1, "op", 1, 9, timestamp=fixed_ts, tokens_consumed=0)
        assert r1 == r2
        assert hash(r1) == hash(r2)
        assert r1 != "other_object"
        assert r1 != {"step_index": 1}


# ==============================================================================
# 2. Pluggable Live LLM Adapter Tests (Feature F2.2)
# ==============================================================================

class TestLiveLlmAdapter:
    """Landau Classes 1-4: Contract adherence, authority firewall, machine block parsing."""

    def test_machine_block_json_parser_fenced_and_raw(self) -> None:
        """Class 1: Parser handles code-fenced json, plain code fences, and raw json."""
        parser = MachineBlockParser()

        # Markdown ```json fence
        fenced_json = 'Some chatter\n```json\n{"candidate": "c1", "value": 42}\n```\nMore chatter'
        parsed1 = parser.parse(fenced_json)
        assert parsed1 == {"candidate": "c1", "value": 42}

        # Plain code fence
        plain_fence = '```\n{"delta": 0.5}\n```'
        parsed2 = parser.parse(plain_fence)
        assert parsed2 == {"delta": 0.5}

        # Raw trimmed json
        raw_json = '  {"status": "ok"}  '
        parsed3 = parser.parse(raw_json)
        assert parsed3 == {"status": "ok"}

    def test_neg_machine_block_parser_malformed_text(self) -> None:
        """Class 2: Malformed or non-dict payloads raise MachineBlockParseError."""
        parser = MachineBlockParser()

        with pytest.raises(MachineBlockParseError, match="Failed to parse machine block JSON"):
            parser.parse("```json\n{not valid json\n```")

        with pytest.raises(MachineBlockParseError, match="must be a JSON object"):
            parser.parse("```json\n[1, 2, 3]\n```")

        with pytest.raises(MachineBlockParseError, match="Expected str"):
            parser.parse(12345)  # type: ignore

    def test_golden_adapter_turn_execution(self) -> None:
        """Class 4: Adapter turn produces valid LlmAdapterOutput with cryptographic witness."""
        provider = MockLlmProvider(
            default_response={"candidate_id": "c1", "norm": 0.1},
            prompt_tokens=20,
            completion_tokens=40,
        )
        sim = DeterministicSimulationEngine(compute_budget=10)
        adapter = LiveLlmAdapter(provider=provider, sim_engine=sim)

        output = adapter.execute_turn(
            packet_id="pkt_001",
            prompt="Analyze boundary",
            candidate_type=CandidateType.CANDIDATE_RESPONSE.value,
        )

        assert isinstance(output, LlmAdapterOutput)
        assert output.packet_id == "pkt_001"
        assert output.candidate_type == CandidateType.CANDIDATE_RESPONSE.value
        assert output.authority_effect == AuthorityEffectKind.NONE.value
        assert output.mapping_witness_ref.startswith("witness:map:")
        assert output.candidate_id.startswith("cand_")
        assert output.parsed_payload == {"candidate_id": "c1", "norm": 0.1}
        assert output.tokens_used is not None
        assert output.tokens_used.total_tokens == 60
        # Sim engine consumed tokens (60 tokens / 100 = 1 step)
        assert sim.remaining_budget == 9

    def test_live_adapter_refuses_output_that_exceeds_remaining_budget(self) -> None:
        """Class 2: Over-budget provider output is not admitted as a candidate."""
        provider = MockLlmProvider(prompt_tokens=150, completion_tokens=75)
        sim = DeterministicSimulationEngine(compute_budget=1, tokens_per_step=100)
        adapter = LiveLlmAdapter(provider=provider, sim_engine=sim)

        with pytest.raises(ValueError, match="exceeded the remaining compute budget"):
            adapter.execute_turn(packet_id="pkt_over_budget", prompt="Analyze boundary")
        assert sim.remaining_budget == 1
        assert sim.step_count == 0

    def test_neg_authority_elevation_in_request_rejected(self) -> None:
        """Class 2: Request declaring non-None authority_effect is rejected."""
        provider = MockLlmProvider()
        adapter = LiveLlmAdapter(provider=provider)

        with pytest.raises(ValueError, match="Authority effect must be None"):
            adapter.execute_turn(
                packet_id="pkt_elevation",
                prompt="p",
                authority_effect="CERTIFIED_AUTHORITY",
            )

    def test_neg_authority_elevation_in_response_payload_rejected(self) -> None:
        """Class 2: Model output attempting to claim terminal authority raises AuthorityElevationError."""
        # Payload attempts is_authorized: True
        provider1 = MockLlmProvider(default_response={"candidate": "c", "is_authorized": True})
        adapter1 = LiveLlmAdapter(provider=provider1)
        with pytest.raises(AuthorityElevationError, match="attempted to set is_authorized: True"):
            adapter1.execute_turn(packet_id="p1", prompt="p")

        # Payload attempts status: "AUTHORIZED"
        provider2 = MockLlmProvider(default_response={"candidate": "c", "status": "AUTHORIZED"})
        adapter2 = LiveLlmAdapter(provider=provider2)
        with pytest.raises(AuthorityElevationError, match="attempted to claim authoritative terminal status"):
            adapter2.execute_turn(packet_id="p2", prompt="p")

        # Payload attempts forbidden elevation key
        provider3 = MockLlmProvider(default_response={"candidate": "c", "claim_oracle_authority": True})
        adapter3 = LiveLlmAdapter(provider=provider3)
        with pytest.raises(AuthorityElevationError, match="forbidden authority elevation key"):
            adapter3.execute_turn(packet_id="p3", prompt="p")

    def test_neg_unadmitted_candidate_type_rejected(self) -> None:
        """Class 2: Undeclared candidate type raises SchemaMismatchError."""
        provider = MockLlmProvider()
        adapter = LiveLlmAdapter(provider=provider)
        with pytest.raises(SchemaMismatchError, match="not in admitted candidate types"):
            adapter.execute_turn(packet_id="p", prompt="p", candidate_type="UnauthorizedType")
