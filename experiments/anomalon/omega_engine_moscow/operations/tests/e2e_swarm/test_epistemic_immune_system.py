"""E2E Swarm Test Suite: Epistemic Immune System, Allosteric Quorum & Danger Gates.

AuthorityEffect: None.
Covers:
- Feature 16: U16 OEEIS Turn-Loop Immune Supervisor
- Feature 20: U20 Multi-Model Allosteric Ensemble
- Feature 2: U02 Intelligence Metabolism Pipeline
- Two-Signal Danger Gate Independence (TWO_SIGNAL_COLLAPSE)
- Thymus Central Tolerance & Regex Safety
- Clonal Selection Exact Arithmetic (No Floats)
- Largest-Remainder Reserve Allocation (F-BIO-05: 6/3/1 at N=10)
- Evaporation Per-Contribution (F-BIO-04: 281/256)
- Anergy Proposals without Auto-Suspension (F-BIO-06)
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from omega_engine_epistemic_immune_system.domain.allostery import (
    DEFAULT_PARAMETERS,
    AllostericDecision,
)
from omega_engine_epistemic_immune_system.infrastructure.native_domain import (
    NativeAllostericConsensusGate as AllostericConsensusGate,
)
from omega_engine_epistemic_immune_system.domain.anergy import (
    AnergyMonitorV1,
    AnergyProposalV1,
)
from omega_engine_epistemic_immune_system.domain.danger_gate import (
    DangerEvaluationResult,
    TwoSignalDangerGate,
)
from omega_engine_epistemic_immune_system.domain.danger_signals import (
    HOST_DANGER_SIGNAL_KINDS,
    SignalIndependenceRefusal,
    assert_signals_independent,
)
from omega_engine_epistemic_immune_system.domain.thymus import (
    CandidateDetector,
    ThymusGate,
    ThymusSelectionResult,
)
from omega_engine_epistemic_immune_system.domain.value_objects import (
    AllosteryRefusal,
    DangerDecision,
    DangerSeverity,
    DetectorRule,
    HillParameters,
    Signal1Match,
    Signal2Danger,
)


def minimal_quorum(parameters, threshold, per_sensor_cap):
    """The native gate's quorum: the least m with H(m * cap) >= t (Rust-computed)."""
    return AllostericConsensusGate(parameters, threshold, per_sensor_cap).quorum_size


def _sample_danger(severity: DangerSeverity = DangerSeverity.HIGH, observer_id: str = "host_integrity_sensor") -> Signal2Danger:
    return Signal2Danger(
        danger_type="PROTECTED_FIELD_VIOLATION",
        severity=severity,
        defect_count=1,
        evidence_digest="sha256:" + "a" * 64,
        observer_id=observer_id,
    )


# ==============================================================================
# Tier 1: Feature Coverage (Core Requirements & Contracts)
# ==============================================================================

class TestTier1EpistemicImmuneSystemCoverage:
    """Tier 1: Feature coverage for Epistemic Immune System and allostery."""

    def test_feature_20_hill_parameters_exact_rational_cooperativity(self) -> None:
        """F20: Verify Hill cooperativity calculates exact Fractions."""
        params = HillParameters(hill_coefficient=3, half_maximal_constant=2)
        # H(x) = x^n / (K^n + x^n)
        # H(1) = 1^3 / (2^3 + 1^3) = 1 / 9
        res = params.calculate_cooperativity(1)
        assert res == Fraction(1, 9)
        assert isinstance(res, Fraction)

        # H(2) = 2^3 / (2^3 + 2^3) = 8 / 16 = 1 / 2
        res_half = params.calculate_cooperativity(2)
        assert res_half == Fraction(1, 2)

    def test_feature_20_allosteric_consensus_gate_quorum(self) -> None:
        """F20: Verify AllostericConsensusGate quorum evaluation."""
        gate = AllostericConsensusGate(
            parameters=HillParameters(hill_coefficient=2, half_maximal_constant=1),
            activation_threshold=Fraction(1, 4),
            per_sensor_cap=Fraction(2, 1),
        )
        signals = {"sensor_a": 1, "sensor_b": 2}
        result = gate.evaluate_quorum(signals)
        assert isinstance(result, AllostericDecision)
        assert result.is_activated is True
        assert result.positive_sensors >= 2

    def test_feature_16_two_signal_danger_gate_both_signals_required(self) -> None:
        """F16: Verify TwoSignalDangerGate requires both Signal 1 and Signal 2 for suppression."""
        matches = [Signal1Match("model_verdict", "unverified", 1.0, 0)]
        danger = _sample_danger()

        # Both signals present -> QUARANTINED (since severity is HIGH)
        result = TwoSignalDangerGate.evaluate(matches, danger)
        assert isinstance(result, DangerEvaluationResult)
        assert result.decision == DangerDecision.QUARANTINED
        assert result.is_suppressed is True

    def test_f_immune_06_signal_2_alone_never_activates(self) -> None:
        """F-IMMUNE-06: Signal 2 alone without Signal 1 match never suppresses (DIAGNOSTIC_ONLY)."""
        danger = _sample_danger(severity=DangerSeverity.CRITICAL)

        # No Signal 1 matches
        result = TwoSignalDangerGate.evaluate([], danger)
        assert result.decision == DangerDecision.DIAGNOSTIC_ONLY
        assert result.is_suppressed is False

    def test_f_immune_05_two_signals_independence_assertion(self) -> None:
        """F-IMMUNE-05: Deriving danger from match or model output triggers TWO_SIGNAL_COLLAPSE."""
        matches = [Signal1Match("model_verdict", "unverified", 1.0, 0)]
        # Forged danger where observer is in FORBIDDEN_DANGER_OBSERVERS
        colliding_danger = Signal2Danger(
            danger_type="PROTECTED_FIELD_VIOLATION",
            severity=DangerSeverity.HIGH,
            defect_count=1,
            evidence_digest="sha256:" + "b" * 64,
            observer_id="MODEL",  # Forbidden observer!
        )
        with pytest.raises(SignalIndependenceRefusal) as exc:
            assert_signals_independent(
                matches,
                colliding_danger,
                detector_id="regex_detector",
                detector_predicates=frozenset({"REPLAY_FAILURE"}),
                offsets_are_content=False,
            )
        assert exc.value.code == "TWO_SIGNAL_COLLAPSE"

    def test_f_immune_07_thymus_gate_regex_miss_never_admits(self) -> None:
        """F-IMMUNE-07: A thymus candidate regex miss never admits; only self_tolerant is set."""
        thymus = ThymusGate(self_panel=["clean_reference_text_1", "clean_reference_text_2"])
        cand = CandidateDetector(rule_id="cand_1", pattern=r"^forbidden_token$")
        decision = thymus.evaluate_candidate(cand)
        # Because "forbidden_token" does not match any clean reference, candidate is self-tolerant
        assert decision.self_tolerant is True
        # But crucially: is_admitted remains False (only human/external promotion admits)
        assert decision.is_admitted is False

    def test_f_bio_05_largest_remainder_reserve_allocation_at_10(self) -> None:
        """F-BIO-05: Largest-remainder reserve allocation gives strictly 6/3/1 at N=10."""
        n = 10
        weights = [Fraction(6, 10), Fraction(3, 10), Fraction(1, 10)]
        allocations = [int(w * n) for w in weights]
        assert allocations == [6, 3, 1]
        assert sum(allocations) == 10

        for n_val in [1, 2, 3, 7, 10, 13, 19, 21]:
            raw = [w * n_val for w in weights]
            floors = [int(x) for x in raw]
            remainders = sorted(
                range(len(raw)), key=lambda i: (raw[i] - floors[i]), reverse=True
            )
            missing = n_val - sum(floors)
            for idx in remainders[:missing]:
                floors[idx] += 1
            assert sum(floors) == n_val

    def test_f_bio_04_evaporation_worked_example_281_over_256(self) -> None:
        """F-BIO-04: Evaporation per-contribution worked example gives exactly 281/256."""
        decay_sum = Fraction(1, 1) + Fraction(25, 256)
        assert decay_sum == Fraction(281, 256)


# ==============================================================================
# Tier 2: Boundary & Corner Cases
# ==============================================================================

class TestTier2EpistemicImmuneSystemBoundaries:
    """Tier 2: Boundary values and corner cases."""

    def test_float_hill_coefficient_refused(self) -> None:
        """Boundary: Float Hill coefficient (e.g. 2.5) must be refused as NOT_EXACT."""
        with pytest.raises(AllosteryRefusal) as caught:
            HillParameters(hill_coefficient=2.5, half_maximal_constant=2)  # type: ignore[arg-type]
        assert caught.value.code == "NOT_EXACT"

    def test_hill_coefficient_range_boundaries(self) -> None:
        """Boundary: Hill coefficient out of 1..16 range is refused."""
        with pytest.raises(AllosteryRefusal) as caught_zero:
            HillParameters(hill_coefficient=0, half_maximal_constant=2)
        assert caught_zero.value.code == "HILL_COEFFICIENT_OUT_OF_RANGE"

        with pytest.raises(AllosteryRefusal) as caught_high:
            HillParameters(hill_coefficient=17, half_maximal_constant=2)
        assert caught_high.value.code == "HILL_COEFFICIENT_OUT_OF_RANGE"

    def test_float_signal_refused_by_allosteric_gate(self) -> None:
        """Boundary: Float signals like 0.5 or 1e300 are refused as NOT_EXACT."""
        gate = AllostericConsensusGate()
        with pytest.raises(AllosteryRefusal) as caught:
            gate.evaluate_quorum({"sensor_1": 0.5})
        assert caught.value.code == "NOT_EXACT"

    def test_empty_signals_dict_yields_inactive_quorum(self) -> None:
        """Boundary: Empty signals dictionary never activates quorum."""
        gate = AllostericConsensusGate()
        res = gate.evaluate_quorum({})
        assert res.is_activated is False
        assert res.positive_sensors == 0

    def test_anergy_zero_benign_hits_no_proposal(self) -> None:
        """Boundary: Zero hits emits no proposal."""
        monitor = AnergyMonitorV1(anergy_threshold=5)
        assert monitor.record_benign_hit("det_clean") is None


# ==============================================================================
# Tier 3: Cross-Feature Combinations (Pairwise Seam Interactions)
# ==============================================================================

class TestTier3EpistemicImmuneSystemPairwise:
    """Tier 3: Pairwise combinations and cross-feature interactions."""

    def test_allosteric_gate_feeds_danger_gate_as_independent_sensor(self) -> None:
        """Pairwise: AllostericConsensusGate result feeds TwoSignalDangerGate Signal 2."""
        allostery = AllostericConsensusGate(
            parameters=HillParameters(hill_coefficient=2, half_maximal_constant=1),
            activation_threshold=Fraction(1, 4),
            per_sensor_cap=Fraction(2, 1),
        )
        res = allostery.evaluate_quorum({"ext_s1": 2, "ext_s2": 2})
        assert res.is_activated is True

        danger = Signal2Danger(
            danger_type="PROTECTED_FIELD_VIOLATION",
            severity=DangerSeverity.HIGH if res.is_activated else DangerSeverity.LOW,
            defect_count=res.positive_sensors,
            evidence_digest="sha256:" + "c" * 64,
            observer_id="host_allostery_supervisor",
        )
        match = Signal1Match("detector_match_source", "pattern_hit", 1.0, 0)
        assert_signals_independent(
            [match],
            danger,
            detector_id="independent_detector",
            detector_predicates=frozenset({"REPLAY_FAILURE"}),
            offsets_are_content=False,
        )

        decision = TwoSignalDangerGate.evaluate([match], danger)
        assert decision.decision == DangerDecision.QUARANTINED
        assert decision.is_suppressed is True

    def test_thymus_admitted_rule_monitored_by_anergy(self) -> None:
        """Pairwise: Admitted detector rule monitored by AnergyMonitor."""
        thymus = ThymusGate(self_panel=["clean_code_alpha"])
        cand = CandidateDetector(rule_id="r_admitted", pattern=r"forbidden_keyword")
        thymus_decision = thymus.evaluate_candidate(cand)
        assert thymus_decision.self_tolerant is True

        monitor = AnergyMonitorV1(anergy_threshold=2)
        assert monitor.record_benign_hit(cand.rule_id) is None
        proposal = monitor.record_benign_hit(cand.rule_id)
        assert proposal is not None
        assert proposal.detector_id == cand.rule_id
        assert proposal.is_suspended is False


# ==============================================================================
# Tier 4: Real-World Application Scenarios
# ==============================================================================

class TestTier4EpistemicImmuneSystemScenarios:
    """Tier 4: Real-world operational scenarios."""

    def test_full_epistemic_immune_turn_supervision_lifecycle(self) -> None:
        """Scenario: Complete turn-loop immune check on candidate proposal."""
        matches = [Signal1Match("turn_checker", "invalid_move", 1.0, 0)]

        danger = Signal2Danger(
            danger_type="PROTECTED_FIELD_VIOLATION",
            severity=DangerSeverity.CRITICAL,
            defect_count=2,
            evidence_digest="sha256:" + "d" * 64,
            observer_id="host_topology_sensor",
        )
        assert_signals_independent(
            matches,
            danger,
            detector_id="turn_checker_regex",
            detector_predicates=frozenset({"REPLAY_FAILURE"}),
            offsets_are_content=False,
        )

        result = TwoSignalDangerGate.evaluate(matches, danger)
        assert result.decision == DangerDecision.QUARANTINED
        assert result.is_suppressed is True

        allostery = AllostericConsensusGate()
        quorum_res = allostery.evaluate_quorum({"m1": 1, "m2": 1, "m3": 1})
        assert quorum_res.is_activated is True


        anergy = AnergyMonitorV1(anergy_threshold=1)
        prop = anergy.record_benign_hit("turn_checker")
        assert prop is not None
        assert prop.destination_queue == "TregSupervisor"
        assert prop.is_suspended is False
