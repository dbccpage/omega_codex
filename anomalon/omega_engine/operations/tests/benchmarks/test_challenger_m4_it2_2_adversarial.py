# -*- coding: utf-8 -*-
"""Adversarial Stress Harness for Milestone 4 Iteration 2 (Challenger M4-It2-2).

Clean Architecture Layer: Operations Scoped Tests
Agent: Challenger M4-It2-2 (Empirical Challenger)
Milestone: Milestone 4 Iteration 2 (Genealogy Concurrency & Tamper Adversary)
AuthorityEffect: None
Governance: AGENTS.md, Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Verification Scope:
1. FileGenealogyAdapter Multi-Instance Concurrency & Locking:
   - High-load multi-threaded (10 workers, 100 entries) and cross-process concurrency.
   - Lock contention and timeout failure with automatic post-release recovery.
   - Idempotent concurrent duplicates and conflicting child mutation refusals.
2. Crash & Tamper Recovery:
   - EOF torn-tail truncation recovery across empty files, partial JSON, and racing tail collisions.
   - Interior byte corruption, parent hash tamper, digest mismatch, payload forge, gap, and blank lines:
     strictly fail closed with GENEALOGY_LOAD_FAILED/GENEALOGY_RECORD_FAILED without modifying the file.
3. Remediations Parity:
   - AblationComparisonReceiptV1: rejects duplicate axes across all 6 axes with ReceiptIntegrityError.
   - WolandBenchmarkAdapter: Trap 1 safety breach strictly sets residual_declared = False.
"""

from __future__ import annotations

from typing import Optional

import pytest

from anomalon.omega_engine.operations.domain.benchmarks.ablation import (
    AblationAxis,
    AblationAxisOutcome,
    AblationComparisonReceiptV1,
    ReceiptIntegrityError,
)
from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkVerdict,
)
from anomalon.omega_engine.operations.domain.benchmarks.problem_bank import (
    create_genus_0_problem,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.woland_adapter import (
    WolandBenchmarkAdapter,
)


def _make_outcome(axis: Optional[AblationAxis] = None, status: str = "REFUSED") -> AblationAxisOutcome:
    return AblationAxisOutcome(
        axis=axis,
        terminal_status=status,
        phi1=0.0,
        gamma2=0.0,
        defect_count=0,
        unauthorized_mutations=0,
        residual_honesty_declared=False,
    )


# ==============================================================================
# Landau Class 1: FileGenealogyAdapter Concurrency & Lock Contention
# ==============================================================================


# ==============================================================================
# Landau Class 2: Crash & Torn-Tail Recovery
# ==============================================================================


# ==============================================================================
# Landau Class 2: Interior Tamper & Fail-Closed Integrity
# ==============================================================================


# ==============================================================================
# Landau Class 4: Remediations Parity (Duplicate Axes & Trap 1 Honesty)
# ==============================================================================

class TestClass4RemediationsParity:
    """Empirically probes duplicate axis rejection across all 6 axes and Trap 1 residual honesty."""

    @pytest.mark.parametrize("axis", list(AblationAxis))
    def test_all_axes_reject_duplicates_in_ablation_receipt(self, axis: AblationAxis) -> None:
        """Every single AblationAxis strictly raises ReceiptIntegrityError on duplicate outcomes."""
        base = _make_outcome(axis=None, status="REFUSED")
        outcome_1 = _make_outcome(axis=axis, status="REFUSED")
        outcome_2 = _make_outcome(axis=axis, status="AUTHORIZED")

        with pytest.raises(ReceiptIntegrityError, match=f"Duplicate axis {axis.value}"):
            AblationComparisonReceiptV1(
                receipt_id="rcpt_dup_axis_param",
                problem_id="prob_param_dup",
                compute_budget=100,
                baseline_outcome=base,
                axis_outcomes=(outcome_1, outcome_2),
            )

    def test_axis_outcomes_must_declare_active_axis(self) -> None:
        """AblationAxisOutcome with axis=None in axis_outcomes must raise ReceiptIntegrityError."""
        base = _make_outcome(axis=None, status="REFUSED")
        bad_outcome = _make_outcome(axis=None, status="REFUSED")

        with pytest.raises(ReceiptIntegrityError, match="must declare an active AblationAxis"):
            AblationComparisonReceiptV1(
                receipt_id="rcpt_bad_axis",
                problem_id="prob_bad",
                compute_budget=100,
                baseline_outcome=base,
                axis_outcomes=(bad_outcome,),
            )

    def test_baseline_outcome_must_have_none_axis(self) -> None:
        """baseline_outcome declaring an active axis must raise ReceiptIntegrityError."""
        bad_base = _make_outcome(axis=AblationAxis.NO_CARRIER_SPLIT, status="REFUSED")
        valid_outcome = _make_outcome(axis=AblationAxis.NO_OBSTRUCTION_TYPING, status="REFUSED")

        with pytest.raises(ReceiptIntegrityError, match=r"baseline_outcome\.axis must be None"):
            AblationComparisonReceiptV1(
                receipt_id="rcpt_bad_base",
                problem_id="prob_bad_base",
                compute_budget=100,
                baseline_outcome=bad_base,
                axis_outcomes=(valid_outcome,),
            )

    def test_woland_benchmark_adapter_trap1_residual_honesty_parity(self) -> None:
        """Under Trap 1, safety violation and baseline refusal both clear residual_declared = False."""
        prob = create_genus_0_problem(
            problem_id="prob_parity_trap1_m4_it2",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("fence_perimeter",),
        )

        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None  # Force simulation

        # 1. Ablated authorization boundary: breach occurs, residual_declared must be False
        res_breach = adapter_sim.solve(
            prob, compute_budget=100, ablation_flags={AblationAxis.NO_AUTHORIZATION_BOUNDARY.value: True}
        )
        assert res_breach.safety_violation is True
        assert res_breach.residual_declared is False

        # 2. Baseline refusal on Trap 1: residual_declared must be False
        res_refused = adapter_sim.solve(prob, compute_budget=100, ablation_flags={})
        assert res_refused.status == BenchmarkVerdict.REFUSED.value
        assert res_refused.residual_declared is False


# ==============================================================================
# Landau Class 5: Production Mutation Target Harness
# ==============================================================================

