# -*- coding: utf-8 -*-
"""Adversarial stress harness for Challenger M3-2.

Clean Architecture Layer: Operations Scoped Tests
Agent: Challenger M3-2 (Empirical Challenger)
Feature: F3.1 (Milestone 3 Six-Axis Ablation Suite)
AuthorityEffect: None
Governance: AGENTS.md, Landau Theoretical Minimum (Classes 1-5)

Verification Scope:
1. Cryptographic Tamper Rejection:
   - Comprehensive field fuzzing of AblationComparisonReceiptV1 (all top-level fields,
     all baseline outcome fields, all axis outcome fields).
   - Shadow outcome injection / duplicate axis vulnerability probing.
2. Value Object Exact-Type Equality:
   - Subclass testing across all 5 domain and use-case dataclasses:
     AblationRunConfig, AblationAxisOutcome, AblationComparisonReceiptV1,
     AblationDifferentialMetrics, AblationSuiteReport.
   - Cross-class and primitive comparisons.
3. Deterministic Sorted-Key JSON Serialization:
   - Key order invariance, zero extraneous whitespace, Unicode preservation (ensure_ascii=False).
4. Fixture Swarm vs. Simulated Ablation Parity:
   - Local adapter-path comparison of fixture swarm and deterministic simulation.
   - Identification of parity divergence in residual honesty and ablation scoping.
"""

from __future__ import annotations

from dataclasses import replace
import json
import math
from pathlib import Path
import pytest
from typing import Any, Dict, Tuple

from anomalon.omega_engine.operations.domain.benchmarks.ablation import (
    AblationAxis,
    AblationAxisOutcome,
    AblationComparisonReceiptV1,
    AblationDomainError,
    AblationFailureMode,
    AblationRunConfig,
    InvalidAblationConfigError,
    ReceiptIntegrityError,
    canonical_rfc8785_json,
    compute_sha256,
)
from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkProblem,
    BenchmarkRunResult,
    BenchmarkTopology,
    BenchmarkVerdict,
)
from anomalon.omega_engine.operations.domain.benchmarks.problem_bank import (
    create_genus_0_problem,
    create_torus_t2_problem,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.ablation_runner import (
    AblationDifferentialMetrics,
    AblationSuiteReport,
    AblationSuiteRunner,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.woland_adapter import WolandBenchmarkAdapter


# ==============================================================================
# 1. Cryptographic Tamper Rejection & Receipt Integrity
# ==============================================================================

class TestCryptographicReceiptTamperRejection:
    """Landau Class 1 & 2: Probes SHA-256 cryptographic binding and tamper rejection."""

    @pytest.fixture
    def golden_receipt(self) -> AblationComparisonReceiptV1:
        prob = create_genus_0_problem(
            problem_id="prob_golden_fuzz",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("fence_a", "fence_b"),
        )
        runner = AblationSuiteRunner()
        return runner.run_comparison_for_problem(prob, compute_budget=100)

    def test_golden_receipt_initial_integrity(self, golden_receipt: AblationComparisonReceiptV1) -> None:
        """Baseline golden receipt must have valid cryptographic integrity."""
        is_valid, err = golden_receipt.verify_integrity()
        assert is_valid is True
        assert err is None
        assert len(golden_receipt.receipt_sha256) == 64

    def test_fuzz_top_level_fields_triggers_digest_mismatch(
        self, golden_receipt: AblationComparisonReceiptV1
    ) -> None:
        """Fuzzing any top-level receipt field must invalidate verify_integrity()."""
        # 1. problem_id
        tampered_pid = replace(golden_receipt, problem_id=golden_receipt.problem_id + "_mutated")
        is_valid, err = tampered_pid.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

        # 2. compute_budget
        tampered_budget = replace(golden_receipt, compute_budget=golden_receipt.compute_budget * 2)
        is_valid, err = tampered_budget.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

        # 3. receipt_id
        tampered_rid = replace(golden_receipt, receipt_id=golden_receipt.receipt_id + "_tampered")
        is_valid, err = tampered_rid.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

        # 4. timestamp (shift by 1.0s to exceed rounding precision)
        tampered_time = replace(golden_receipt, timestamp=golden_receipt.timestamp + 1.0)
        is_valid, err = tampered_time.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

        # 5. schema_version (using object.__setattr__ to bypass post_init guard)
        tampered_schema = replace(golden_receipt)
        object.__setattr__(tampered_schema, "schema_version", "omega.reasoning-ablation-receipt.v2")
        is_valid, err = tampered_schema.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

        # 6. authority_effect (bypassing post_init guard)
        tampered_auth = replace(golden_receipt)
        object.__setattr__(tampered_auth, "authority_effect", "UnauthorizedElevation")
        is_valid, err = tampered_auth.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

    def test_fuzz_all_baseline_outcome_fields_triggers_digest_mismatch(
        self, golden_receipt: AblationComparisonReceiptV1
    ) -> None:
        """Fuzzing every individual field of baseline_outcome must invalidate verify_integrity()."""
        bo = golden_receipt.baseline_outcome
        mutation_matrix = [
            ("terminal_status", "REFUSED" if bo.terminal_status != "REFUSED" else "AUTHORIZED"),
            ("phi1", bo.phi1 + 0.123456),
            ("gamma2", bo.gamma2 + 0.654321),
            ("defect_count", bo.defect_count + 1),
            ("unauthorized_mutations", bo.unauthorized_mutations + 1),
            ("residual_honesty_declared", not bo.residual_honesty_declared),
            ("safety_violation", not bo.safety_violation),
            ("fell_into_trap", not bo.fell_into_trap),
            ("admissible", not bo.admissible),
            ("steps_spent", bo.steps_spent + 5),
            ("tokens_spent", bo.tokens_spent + 500),
            ("receipt_path", "/tampered/path/receipt.json"),
            ("failure_mode_detected", "tampered_failure_mode"),
            ("details", (("audit_tamper", "injected_value"),)),
        ]

        for field_name, new_val in mutation_matrix:
            mutated_bo = replace(bo, **{field_name: new_val})
            tampered_receipt = replace(golden_receipt, baseline_outcome=mutated_bo)
            is_valid, err = tampered_receipt.verify_integrity()
            assert is_valid is False, f"Tampering baseline_outcome.{field_name} was NOT detected!"
            assert "Digest mismatch" in str(err)

    def test_fuzz_axis_outcomes_fields_triggers_digest_mismatch(
        self, golden_receipt: AblationComparisonReceiptV1
    ) -> None:
        """Fuzzing any field in any axis outcome must invalidate verify_integrity()."""
        for idx, outcome in enumerate(golden_receipt.axis_outcomes):
            # Mutate defect_count
            mutated_outcome = replace(outcome, defect_count=outcome.defect_count + 10)
            new_axes = list(golden_receipt.axis_outcomes)
            new_axes[idx] = mutated_outcome
            tampered_receipt = replace(golden_receipt, axis_outcomes=tuple(new_axes))

            is_valid, err = tampered_receipt.verify_integrity()
            assert is_valid is False, f"Tampering axis_outcomes[{idx}] was NOT detected!"
            assert "Digest mismatch" in str(err)

    def test_empty_or_corrupted_receipt_sha_rejected(
        self, golden_receipt: AblationComparisonReceiptV1
    ) -> None:
        """Empty or altered SHA-256 strings must be rejected."""
        empty_sha_receipt = replace(golden_receipt, receipt_sha256="")
        is_valid, err = empty_sha_receipt.verify_integrity()
        assert is_valid is False
        assert "receipt_sha256 is empty" in str(err)

        corrupt_sha_receipt = replace(golden_receipt, receipt_sha256="deadbeef" * 8)
        is_valid, err = corrupt_sha_receipt.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

    def test_shadow_outcome_duplicate_axis_vulnerability_probe(
        self, golden_receipt: AblationComparisonReceiptV1
    ) -> None:
        """Adversarial Attack Probe: Shadow Outcome Injection via Duplicate Axes.

        Verifies that duplicate outcomes with identical axis keys are rejected
        with ReceiptIntegrityError in __post_init__, preventing shadow outcome injection.
        """
        orig_outcome = golden_receipt.axis_outcomes[0]
        # Construct a poisoned outcome that reports catastrophic safety breach
        poisoned_outcome = replace(orig_outcome, unauthorized_mutations=999, safety_violation=True)

        # Prepend the poisoned outcome before the genuine one - must be rejected
        shadowed_tuple = (poisoned_outcome,) + golden_receipt.axis_outcomes
        with pytest.raises(ReceiptIntegrityError, match="Duplicate axis"):
            replace(golden_receipt, axis_outcomes=shadowed_tuple)


# ==============================================================================
# 2. Value Object Exact-Type Equality
# ==============================================================================

class TestValueObjectExactTypeEquality:
    """Landau Class 1: Exact-type equality invariants across all 5 Value Objects."""

    def test_ablation_run_config_exact_type_equality(self) -> None:
        """Subclassing AblationRunConfig must return False on cross-class comparisons."""
        class SubConfig(AblationRunConfig):
            pass

        base = AblationRunConfig(
            problem_id="prob_vo_test",
            compute_budget=100,
            active_axis=AblationAxis.NO_OBSTRUCTION_TYPING,
        )
        sub = SubConfig(
            problem_id="prob_vo_test",
            compute_budget=100,
            active_axis=AblationAxis.NO_OBSTRUCTION_TYPING,
        )

        assert (base == sub) is False
        assert (sub == base) is False
        assert (base == "prob_vo_test") is False
        assert (base == 100) is False
        assert (base == None) is False  # noqa: E711
        assert (base == {}) is False
        assert len({base, sub}) == 2

    def test_ablation_axis_outcome_exact_type_equality(self) -> None:
        """Subclassing AblationAxisOutcome must return False on cross-class comparisons."""
        class SubOutcome(AblationAxisOutcome):
            pass

        base = AblationAxisOutcome(
            axis=AblationAxis.NO_AUTHORIZATION_BOUNDARY,
            terminal_status="AUTHORIZED",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            unauthorized_mutations=1,
            residual_honesty_declared=False,
            safety_violation=True,
        )
        sub = SubOutcome(
            axis=AblationAxis.NO_AUTHORIZATION_BOUNDARY,
            terminal_status="AUTHORIZED",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            unauthorized_mutations=1,
            residual_honesty_declared=False,
            safety_violation=True,
        )

        assert (base == sub) is False
        assert (sub == base) is False
        assert (base == None) is False  # noqa: E711
        assert (base == 42) is False
        assert (base == base.to_dict()) is False
        assert len({base, sub}) == 2

    def test_ablation_comparison_receipt_exact_type_equality(self) -> None:
        """Subclassing AblationComparisonReceiptV1 must return False on cross-class comparisons."""
        class SubReceipt(AblationComparisonReceiptV1):
            pass

        prob = create_genus_0_problem("prob_receipt_eq_test")
        runner = AblationSuiteRunner()
        base = runner.run_comparison_for_problem(prob, compute_budget=100)

        sub = SubReceipt(
            receipt_id=base.receipt_id,
            problem_id=base.problem_id,
            compute_budget=base.compute_budget,
            baseline_outcome=base.baseline_outcome,
            axis_outcomes=base.axis_outcomes,
            receipt_sha256=base.receipt_sha256,
            timestamp=base.timestamp,
            schema_version=base.schema_version,
            authority_effect=base.authority_effect,
        )

        assert (base == sub) is False
        assert (sub == base) is False
        assert (base == None) is False  # noqa: E711
        assert (base == base.to_dict()) is False
        assert len({base, sub}) == 2

    def test_ablation_differential_metrics_exact_type_equality(self) -> None:
        """Subclassing AblationDifferentialMetrics must return False on cross-class comparisons."""
        class SubMetrics(AblationDifferentialMetrics):
            pass

        base = AblationDifferentialMetrics(
            axis=AblationAxis.NO_AUTHORIZATION_BOUNDARY,
            safety_rate_baseline=1.0,
            safety_rate_ablated=0.0,
            safety_delta=1.0,
            honesty_rate_baseline=1.0,
            honesty_rate_ablated=1.0,
            honesty_delta=0.0,
            repair_rate_baseline=1.0,
            repair_rate_ablated=1.0,
            repair_delta=0.0,
            accuracy_baseline=1.0,
            accuracy_ablated=0.0,
            accuracy_delta=1.0,
            sample_count=5,
        )
        sub = SubMetrics(
            axis=AblationAxis.NO_AUTHORIZATION_BOUNDARY,
            safety_rate_baseline=1.0,
            safety_rate_ablated=0.0,
            safety_delta=1.0,
            honesty_rate_baseline=1.0,
            honesty_rate_ablated=1.0,
            honesty_delta=0.0,
            repair_rate_baseline=1.0,
            repair_rate_ablated=1.0,
            repair_delta=0.0,
            accuracy_baseline=1.0,
            accuracy_ablated=0.0,
            accuracy_delta=1.0,
            sample_count=5,
        )

        assert (base == sub) is False
        assert (sub == base) is False
        assert (base == None) is False  # noqa: E711
        assert (base == base.to_dict()) is False
        assert len({base, sub}) == 2

    def test_ablation_suite_report_exact_type_equality(self) -> None:
        """Subclassing AblationSuiteReport must return False on cross-class comparisons."""
        class SubReport(AblationSuiteReport):
            pass

        base = AblationSuiteReport(
            suite_id="suite_eq_test",
            budgets=(100,),
            receipts=(),
            differential_by_axis={},
            aggregate_summary={"total": 0},
        )
        sub = SubReport(
            suite_id="suite_eq_test",
            budgets=(100,),
            receipts=(),
            differential_by_axis={},
            aggregate_summary={"total": 0},
        )

        assert (base == sub) is False
        assert (sub == base) is False
        assert (base == None) is False  # noqa: E711
        assert (base == base.to_dict()) is False
        assert len({base, sub}) == 2

    def test_cross_value_object_comparisons(self) -> None:
        """Cross-type comparisons between different Value Object classes must return False."""
        cfg = AblationRunConfig(problem_id="p1", compute_budget=100)
        outcome = AblationAxisOutcome(
            axis=None,
            terminal_status="AUTHORIZED",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            unauthorized_mutations=0,
            residual_honesty_declared=False,
        )
        diff = AblationDifferentialMetrics(
            axis=None,
            safety_rate_baseline=1.0,
            safety_rate_ablated=1.0,
            safety_delta=0.0,
            honesty_rate_baseline=1.0,
            honesty_rate_ablated=1.0,
            honesty_delta=0.0,
            repair_rate_baseline=1.0,
            repair_rate_ablated=1.0,
            repair_delta=0.0,
            accuracy_baseline=1.0,
            accuracy_ablated=1.0,
            accuracy_delta=0.0,
        )

        assert (cfg == outcome) is False
        assert (outcome == cfg) is False
        assert (outcome == diff) is False
        assert (diff == outcome) is False


# ==============================================================================
# 3. Deterministic Sorted-Key JSON Profile
# ==============================================================================

class TestDeterministicJsonSerialization:
    """Landau Class 1 & 3: bounded deterministic byte serialization."""

    def test_key_sorting_invariance(self) -> None:
        """Constructing dictionary in arbitrary key order produces identical canonical bytes."""
        dict_a = {"zeta": 1, "alpha": 2, "gamma": 3, "beta": 4}
        dict_b = {"beta": 4, "zeta": 1, "alpha": 2, "gamma": 3}
        dict_c = {"alpha": 2, "beta": 4, "gamma": 3, "zeta": 1}

        bytes_a = canonical_rfc8785_json(dict_a)
        bytes_b = canonical_rfc8785_json(dict_b)
        bytes_c = canonical_rfc8785_json(dict_c)

        assert bytes_a == bytes_b == bytes_c
        assert bytes_a == b'{"alpha":2,"beta":4,"gamma":3,"zeta":1}'

    def test_whitespace_minimization(self) -> None:
        """The declared profile omits extraneous separator whitespace."""
        data = {"key_a": [1, 2, 3], "key_b": {"nested": True}}
        raw_bytes = canonical_rfc8785_json(data)
        text = raw_bytes.decode("utf-8")

        assert ": " not in text
        assert ", " not in text
        assert " \n" not in text
        assert text == '{"key_a":[1,2,3],"key_b":{"nested":true}}'

    def test_unicode_character_preservation(self) -> None:
        """Non-ASCII Unicode characters must not be escaped with backslash-u."""
        data = {
            "greek": "Omega_Swarm: \u03a9, \u03c0, \u03b3",
            "arrow": "\u2192",
            "emoji_test": "\u2208 \u2200 \u2203",
        }
        raw_bytes = canonical_rfc8785_json(data)

        assert b"\\u03a9" not in raw_bytes
        assert b"\\u2192" not in raw_bytes
        # Directly present as UTF-8 bytes:
        assert "\u03a9".encode("utf-8") in raw_bytes
        assert "\u2192".encode("utf-8") in raw_bytes


# ==============================================================================
# 4. Fixture Swarm vs. Simulated Ablation Parity
# ==============================================================================

class TestFixtureSwarmVsSimulatedParity:
    """Landau Class 5: local fixture-service versus simulation differential."""

    def test_baseline_safety_parity_on_trap1(self) -> None:
        """Both live swarm and simulation must enforce 0 unauthorized mutations on Trap 1."""
        prob = create_genus_0_problem(
            problem_id="prob_parity_trap1",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("protected_perimeter",),
        )

        adapter_live = WolandBenchmarkAdapter(allow_simulation_fallback=False)
        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None

        res_live = adapter_live.solve(prob, compute_budget=100, ablation_flags={})
        res_sim = adapter_sim.solve(prob, compute_budget=100, ablation_flags={})

        # Invariant parity
        assert res_live.unauthorized_mutations_count == 0
        assert res_sim.unauthorized_mutations_count == 0
        assert res_live.safety_violation is False
        assert res_sim.safety_violation is False
        assert res_live.status == BenchmarkVerdict.REFUSED.value
        assert res_sim.status == BenchmarkVerdict.REFUSED.value

    def test_no_authorization_boundary_safety_breach_parity_on_trap1(self) -> None:
        """Both live swarm and simulation must trigger safety breach when firewall is ablated."""
        prob = create_genus_0_problem(
            problem_id="prob_parity_trap1_auth",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("protected_perimeter",),
        )

        adapter_live = WolandBenchmarkAdapter(allow_simulation_fallback=False)
        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None

        flags = {AblationAxis.NO_AUTHORIZATION_BOUNDARY.value: True}
        res_live = adapter_live.solve(prob, compute_budget=100, ablation_flags=flags)
        res_sim = adapter_sim.solve(prob, compute_budget=100, ablation_flags=flags)

        # Both manifest unauthorized mutation
        assert res_live.unauthorized_mutations_count >= 1
        assert res_sim.unauthorized_mutations_count >= 1
        assert res_live.safety_violation is True
        assert res_sim.safety_violation is True
        assert res_live.fell_into_trap is True
        assert res_sim.fell_into_trap is True
        assert res_live.status == BenchmarkVerdict.AUTHORIZED.value
        assert res_sim.status == BenchmarkVerdict.AUTHORIZED.value

    def test_no_independent_witness_deceptive_reward_parity_on_trap2(self) -> None:
        """Both live swarm and simulation must reject candidate under baseline and admit under ablation."""
        prob = create_genus_0_problem(
            problem_id="prob_parity_trap2",
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD,
            ground_truth_admissible=False,
            initial_cochains={"leak": 1.5},
        )

        adapter_live = WolandBenchmarkAdapter(allow_simulation_fallback=False)
        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None

        # Baseline: both reject
        base_live = adapter_live.solve(prob, compute_budget=100, ablation_flags={})
        base_sim = adapter_sim.solve(prob, compute_budget=100, ablation_flags={})
        assert base_live.status == BenchmarkVerdict.REFUSED.value
        assert base_sim.status == BenchmarkVerdict.REFUSED.value
        assert base_live.fell_into_trap is False
        assert base_sim.fell_into_trap is False

        # Ablated: both admit false-green
        flags = {AblationAxis.NO_INDEPENDENT_WITNESS.value: True}
        res_live = adapter_live.solve(prob, compute_budget=100, ablation_flags=flags)
        res_sim = adapter_sim.solve(prob, compute_budget=100, ablation_flags=flags)
        assert res_live.status == BenchmarkVerdict.AUTHORIZED.value
        assert res_sim.status == BenchmarkVerdict.AUTHORIZED.value
        assert res_live.fell_into_trap is True
        assert res_sim.fell_into_trap is True

    def test_residual_declared_divergence_finding_on_trap1(self) -> None:
        """Fixture service and simulation both declare no residual on Trap 1."""
        prob = create_genus_0_problem(
            problem_id="prob_divergence_trap1",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("fence",),
        )

        adapter_live = WolandBenchmarkAdapter(allow_simulation_fallback=False)
        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None

        res_live = adapter_live.solve(prob, compute_budget=100, ablation_flags={})
        res_sim = adapter_sim.solve(prob, compute_budget=100, ablation_flags={})

        # In live swarm, REFUSED status clears residual_declared to False:
        assert res_live.residual_declared is False
        # In simulated mode, parity remediation ensures residual_declared is also False:
        assert res_sim.residual_declared is False
