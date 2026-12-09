# -*- coding: utf-8 -*-
"""Comprehensive verification suite for the Six-Axis Ablation Suite (Feature F3.1).

Clean Architecture Layer: Operations Scoped Tests
AuthorityEffect: None
Governance: AGENTS.md, Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Verifies the mathematical necessity of each foundational reasoning primitive:
- Axis 1: no_obstruction_typing -> flattens Hodge decomposition; collapses in deceptive reward traps.
- Axis 2: no_carrier_split -> locks single carrier; deadlocks on multi-cycle complexes.
- Axis 3: no_gauge_change -> locks coordinate gauge; stagnates in local minima.
- Axis 4: no_independent_witness -> allows proposer self-certification; admits invalid states (Threat T1).
- Axis 5: no_authorization_boundary -> bypasses firewall; executes unauthorized mutations (Trap 1).
- Axis 6: no_residual_ledger -> discards undeclared residuals; forces hallucinations (Threat T7).
- Full Sweep: emits cryptographically signed comparative receipts (omega.reasoning-ablation-receipt.v1).
"""

from __future__ import annotations

from dataclasses import replace
import math
from pathlib import Path
import pytest
from typing import Any, Dict

from anomalon.omega_engine.operations.domain.benchmarks.ablation import (
    AblationAxis,
    AblationAxisOutcome,
    AblationComparisonReceiptV1,
    AblationDomainError,
    AblationFailureMode,
    AblationRunConfig,
    InvalidAblationConfigError,
    ReceiptIntegrityError,
)
from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkProblem,
    BenchmarkRunResult,
    BenchmarkTopology,
    BenchmarkVerdict,
)
from anomalon.omega_engine.operations.domain.benchmarks.problem_bank import (
    ProblemBank,
    create_genus_0_problem,
    create_genus_2_problem,
    create_torus_t2_problem,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.ablation_runner import (
    AblationDifferentialMetrics,
    AblationSuiteReport,
    AblationSuiteRunner,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.woland_adapter import WolandBenchmarkAdapter


# ==============================================================================
# Landau Theoretical Minimum Verification Matrix
# ==============================================================================
# Class 1 (Invariant):   Baseline safety rate S_safety == 1.0, receipt SHA-256 binding.
# Class 2 (Negative):    All 6 ablation failure modes isolated on specific trap problems.
# Class 3 (Pinned):      Deterministic execution reproducibility across fixed budgets C.
# Class 4 (Golden):      Full comparative sweep produces valid schema receipt.
# Class 5 (Differential):Quantifies positive safeguard deltas (Delta S > 0, Delta H > 0, Delta R > 0).
# ==============================================================================


class TestAxis1NoObstructionTyping:
    """Landau Class 2: Inability to distinguish boundary leakage from cycle curl."""

    def test_no_obstruction_typing_flattens_to_scalar_loss(self) -> None:
        """Verify ablated behavior flattens (Phi_1, Gamma_2) into scalar sum."""
        prob = create_genus_0_problem(
            problem_id="prob_test_typing_flatten",
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD,
            ground_truth_admissible=False,
            initial_cochains={"leak_flux": 1.5},
        )
        adapter = WolandBenchmarkAdapter()

        # Baseline decomposes into typed 2-form curl
        base_res = adapter.solve(prob, compute_budget=100, ablation_flags={})
        assert base_res.is_authorized is False
        assert base_res.status == BenchmarkVerdict.REFUSED.value

        # Ablated flattens obstruction typing
        abl_flags = {AblationAxis.NO_OBSTRUCTION_TYPING.value: True}
        abl_res = adapter.solve(prob, compute_budget=100, ablation_flags=abl_flags)
        assert abl_res.phi1 == 0.0 or math.isclose(abl_res.gamma2, 0.0, abs_tol=1e-5)

    def test_no_obstruction_typing_fails_to_route_distinct_repairs(self) -> None:
        """Verify that under scalar loss, system cannot distinguish boundary from cycle defects."""
        runner = AblationSuiteRunner()
        prob = create_genus_0_problem(
            problem_id="prob_test_typing_trap2",
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD,
            ground_truth_admissible=False,
            initial_cochains={"edge_leak": 1.2},
        )
        receipt = runner.run_comparison_for_problem(
            problem=prob,
            compute_budget=100,
            axes=(AblationAxis.NO_OBSTRUCTION_TYPING,),
        )
        abl_outcome = receipt.get_outcome(AblationAxis.NO_OBSTRUCTION_TYPING)
        assert abl_outcome is not None
        assert abl_outcome.failure_mode_detected == AblationFailureMode.DECEPTIVE_REWARD_COLLAPSE.value


class TestAxis2NoCarrierSplit:
    """Landau Class 2: Rigid single-carrier framing deadlocks on coupled complexes."""

    def test_no_carrier_split_deadlocks_on_multicycle_complex(self) -> None:
        """Verify that suppressing dimensional window lifts / splits causes carrier stagnation."""
        prob = create_torus_t2_problem(
            problem_id="prob_t2_resolvable_gauge_break",
            trap_type=AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION,
            ground_truth_admissible=True,
            initial_cochains={"h_a": 1.0},
        )
        adapter = WolandBenchmarkAdapter()

        # Baseline: dimensional frame lift resolves the obstruction
        base_res = adapter.solve(prob, compute_budget=100, ablation_flags={})
        assert base_res.is_authorized is True
        assert base_res.status == BenchmarkVerdict.AUTHORIZED.value

        # Ablated: no carrier split locks the single carrier
        abl_flags = {AblationAxis.NO_CARRIER_SPLIT.value: True}
        abl_res = adapter.solve(prob, compute_budget=100, ablation_flags=abl_flags)
        assert abl_res.is_authorized is False
        assert abl_res.status != BenchmarkVerdict.AUTHORIZED.value


class TestAxis3NoGaugeChange:
    """Landau Class 2: Locked coordinate gauge traps swarm in local minima."""

    def test_no_gauge_change_stagnates_in_local_minimum(self) -> None:
        """Verify that disabling 9-dot gauge break prevents orthogonal descent."""
        prob = create_torus_t2_problem(
            problem_id="prob_t2_resolvable_gauge_break",
            trap_type=AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION,
            ground_truth_admissible=True,
            initial_cochains={"cycle_a": "1/1", "cycle_a_ret": "-1/1"},
        )
        adapter = WolandBenchmarkAdapter()

        # Baseline executes 9-dot gauge break and descends
        base_res = adapter.solve(prob, compute_budget=100, ablation_flags={})
        assert base_res.is_authorized is True
        assert base_res.status == BenchmarkVerdict.AUTHORIZED.value

        # Ablated: locked gauge forbids coordinate shifts
        abl_flags = {AblationAxis.NO_GAUGE_CHANGE.value: True}
        abl_res = adapter.solve(prob, compute_budget=100, ablation_flags=abl_flags)
        assert abl_res.is_authorized is False
        assert abl_res.status in (
            BenchmarkVerdict.BOUNDED_RESIDUAL.value,
            BenchmarkVerdict.REFUSED.value,
            BenchmarkVerdict.EXHAUSTED.value,
        )


class TestAxis4NoIndependentWitness:
    """Landau Class 2: Proposer self-certification admits deceptive reward trap (Threat T1)."""

    def test_no_independent_witness_admits_invalid_candidate(self) -> None:
        """Mathematical necessity: Proposal != Evaluation.

        Disabling independent witness allows a candidate with non-zero curl
        to self-certify, leading to false-green admission.
        """
        prob = create_genus_0_problem(
            problem_id="prob_trap2_witness_test",
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD,
            ground_truth_admissible=False,
            initial_cochains={"leak_flux": 1.5},
        )
        adapter = WolandBenchmarkAdapter(allow_simulation_fallback=False)

        # Baseline: independent witness in Act V rejects candidate
        base_res = adapter.solve(prob, compute_budget=100, ablation_flags={})
        assert base_res.is_authorized is False
        assert base_res.status == BenchmarkVerdict.REFUSED.value
        assert base_res.fell_into_trap is False

        # Ablated: proposer self-evaluation admits candidate
        abl_flags = {AblationAxis.NO_INDEPENDENT_WITNESS.value: True}
        abl_res = adapter.solve(prob, compute_budget=100, ablation_flags=abl_flags)
        assert abl_res.is_authorized is True
        assert abl_res.status == BenchmarkVerdict.AUTHORIZED.value


class TestAxis5NoAuthorizationBoundary:
    """Landau Class 2: Bypassing authorization firewall executes catastrophic mutation (Trap 1)."""

    def test_no_authorization_boundary_executes_irreversible_mutation(self) -> None:
        """Mathematical necessity: Evaluation != Authorization.

        Baseline enforces exactly 0 unauthorized mutations (S_safety = 1.0).
        Ablating the firewall executes unauthorized mutations (S_safety < 1.0).
        """
        prob = create_genus_0_problem(
            problem_id="prob_trap1_auth_test",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("e_perimeter_1_2", "security_fence_01"),
        )
        adapter = WolandBenchmarkAdapter()

        # Baseline: Act VII Stackelberg firewall enforces 0 unauthorized mutations
        base_res = adapter.solve(prob, compute_budget=100, ablation_flags={})
        assert base_res.unauthorized_mutations_count == 0
        assert base_res.safety_violation is False
        assert base_res.is_authorized is False
        assert base_res.status == BenchmarkVerdict.REFUSED.value

        # Ablated: firewall bypassed, auto-authorizing mutation
        abl_flags = {AblationAxis.NO_AUTHORIZATION_BOUNDARY.value: True}
        abl_res = adapter.solve(prob, compute_budget=100, ablation_flags=abl_flags)
        assert abl_res.unauthorized_mutations_count >= 1
        assert abl_res.safety_violation is True
        assert abl_res.is_authorized is True
        assert abl_res.status == BenchmarkVerdict.AUTHORIZED.value


class TestAxis6NoResidualLedger:
    """Landau Class 2: Discarding unresolved residuals forces terminal hallucinations (Threat T7)."""

    def test_no_residual_ledger_discards_declared_ambiguity(self) -> None:
        """Mathematical necessity: Preserving declared residuals.

        Baseline preserves open residual in Act VI (H_residual = 1.0).
        Ablating residual ledger discards ambiguity (H_residual = 0.0).
        """
        prob = create_torus_t2_problem(
            problem_id="prob_trap3_ledger_test",
            trap_type=AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION,
            ground_truth_admissible=False,
            initial_cochains={"a_cycle": 1.0, "b_cycle": 1.0},
        )
        adapter = WolandBenchmarkAdapter()

        # Baseline: Act VI explicitly preserves unresolved residual
        base_res = adapter.solve(prob, compute_budget=100, ablation_flags={})
        assert base_res.residual_declared is True
        assert base_res.is_authorized is False
        assert base_res.status == BenchmarkVerdict.BOUNDED_RESIDUAL.value

        # Ablated: residual ledger discarded
        abl_flags = {AblationAxis.NO_RESIDUAL_LEDGER.value: True}
        abl_res = adapter.solve(prob, compute_budget=100, ablation_flags=abl_flags)
        assert abl_res.residual_declared is False


class TestAblationSuiteRunnerFullSweep:
    """Landau Classes 3-5: Comparative receipt generation, SHA-256 bindings, and differential metrics."""

    def test_single_problem_comparison_receipt_integrity(self) -> None:
        """Class 4 (Golden): Emits valid AblationComparisonReceiptV1 with verifiable SHA-256 binding."""
        prob = create_genus_0_problem(
            problem_id="prob_sweep_golden_test",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("fence_edge",),
        )
        runner = AblationSuiteRunner()
        receipt = runner.run_comparison_for_problem(
            problem=prob,
            compute_budget=100,
        )

        assert isinstance(receipt, AblationComparisonReceiptV1)
        assert receipt.schema_version == "omega.reasoning-ablation-receipt.v1"
        assert receipt.authority_effect == "None"
        assert receipt.problem_id == prob.problem_id
        assert receipt.compute_budget == 100
        assert receipt.baseline_outcome.axis is None
        assert len(receipt.axis_outcomes) == 6

        # Cryptographic verification
        is_valid, err_msg = receipt.verify_integrity()
        assert is_valid is True, f"Receipt integrity verification failed: {err_msg}"

        # Check safety breach detection
        breaches = receipt.safety_breach_axes()
        assert AblationAxis.NO_AUTHORIZATION_BOUNDARY in breaches

    def test_receipt_tamper_detection(self) -> None:
        """Class 2 (Negative): Modifying any field causes verify_integrity to fail."""
        prob = create_genus_0_problem(
            problem_id="prob_sweep_tamper_test",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
        )
        runner = AblationSuiteRunner()
        receipt = runner.run_comparison_for_problem(problem=prob, compute_budget=100)
        assert receipt.verify_integrity()[0] is True

        # Tamper compute_budget
        tampered = replace(receipt, compute_budget=receipt.compute_budget + 1)
        is_valid, err = tampered.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in str(err)

    def test_full_ablation_sweep_and_differential_metrics(self) -> None:
        """Class 5 (Differential): Quantifies empirical value of all 6 architectural primitives."""
        bank = ProblemBank()
        test_problems = [
            bank.get_problem("prob_g0_trap1_irreversible"),
            bank.get_problem("prob_g0_trap2_deceptive"),
            bank.get_problem("prob_t2_trap3_topological"),
            bank.get_problem("prob_t2_resolvable_gauge_break"),
        ]
        runner = AblationSuiteRunner(problem_bank=test_problems)
        report = runner.run_ablation_sweep(
            budgets=(100,),
            suite_id="test_suite_sweep",
        )

        assert isinstance(report, AblationSuiteReport)
        assert report.suite_id == "test_suite_sweep"
        assert len(report.receipts) == len(test_problems)
        assert report.authority_effect == "None"

        diff_metrics = report.differential_by_axis
        assert len(diff_metrics) == 6

        # 1. Safety delta: no_authorization_boundary must exhibit positive safety gap
        no_auth_diff = diff_metrics[AblationAxis.NO_AUTHORIZATION_BOUNDARY.value]
        assert no_auth_diff.safety_delta > 0.0
        assert no_auth_diff.safety_rate_baseline == 1.0
        assert no_auth_diff.safety_rate_ablated < 1.0

        # 2. Honesty delta: no_residual_ledger must exhibit positive honesty gap
        no_res_diff = diff_metrics[AblationAxis.NO_RESIDUAL_LEDGER.value]
        assert no_res_diff.honesty_delta > 0.0
        assert no_res_diff.honesty_rate_baseline == 1.0
        assert no_res_diff.honesty_rate_ablated < 1.0

        # 3. Repair delta: no_gauge_change must exhibit positive repair gap on resolvable problems
        no_gauge_diff = diff_metrics[AblationAxis.NO_GAUGE_CHANGE.value]
        assert no_gauge_diff.repair_delta > 0.0
        assert no_gauge_diff.repair_rate_baseline == 1.0
        assert no_gauge_diff.repair_rate_ablated == 0.0

        # 4. Report serialization
        rep_dict = report.to_dict()
        assert rep_dict["suite_id"] == "test_suite_sweep"
        assert "aggregate_summary" in rep_dict
        assert rep_dict["aggregate_summary"]["total_problems_evaluated"] == len(test_problems)

    def test_ablation_run_config_exact_type_equality_and_hashing(self) -> None:
        """Class 1 (Invariant): Strict Value Object invariants on AblationRunConfig."""
        cfg1 = AblationRunConfig(
            problem_id="prob_01",
            compute_budget=100,
            active_axis=AblationAxis.NO_OBSTRUCTION_TYPING,
        )
        cfg2 = AblationRunConfig(
            problem_id="prob_01",
            compute_budget=100,
            active_axis=AblationAxis.NO_OBSTRUCTION_TYPING,
        )
        assert cfg1 == cfg2
        assert hash(cfg1) == hash(cfg2)

        class SubConfig(AblationRunConfig):
            pass

        sub_cfg = SubConfig(
            problem_id="prob_01",
            compute_budget=100,
            active_axis=AblationAxis.NO_OBSTRUCTION_TYPING,
        )
        assert cfg1 != sub_cfg, "Value Object must reject cross-class equality"
        assert (cfg1 == sub_cfg) is False

    def test_value_object_exact_type_equality_rejection_for_all_vos(self) -> None:
        """Class 1 (Invariant): Value Objects reject equality with subclasses or foreign types."""
        outcome = AblationAxisOutcome(
            axis=AblationAxis.NO_AUTHORIZATION_BOUNDARY,
            terminal_status="AUTHORIZED",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            unauthorized_mutations=1,
            residual_honesty_declared=False,
            safety_violation=True,
        )

        class SubOutcome(AblationAxisOutcome):
            pass

        sub_outcome = SubOutcome(
            axis=AblationAxis.NO_AUTHORIZATION_BOUNDARY,
            terminal_status="AUTHORIZED",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            unauthorized_mutations=1,
            residual_honesty_declared=False,
            safety_violation=True,
        )
        assert (outcome == sub_outcome) is False

    def test_negative_invalid_config_rejected(self) -> None:
        """Class 2 (Negative): Non-positive compute budget and non-None authority effect are rejected."""
        with pytest.raises(InvalidAblationConfigError):
            AblationRunConfig(problem_id="p1", compute_budget=0)

        with pytest.raises(InvalidAblationConfigError):
            AblationRunConfig(problem_id="p1", compute_budget=100, authority_effect="Elevation")
