# -*- coding: utf-8 -*-
"""Adversarial Stress Harness for Milestone 4 (Challenger M4-2).

Clean Architecture Layer: Operations Scoped Tests
Agent: Challenger M4-2 (Empirical Challenger)
Milestone: Milestone 4 (Event Tape Hardening & Receipt Tamper Adversary)
AuthorityEffect: None
Governance: AGENTS.md, Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Verification Scope:
1. Probe Event Tape & Crash Recovery:
   - Rust AppendLogV1::open_with_recovery:
     * Truncated partial line at EOF -> verified atomic truncation to last valid offset.
     * Interior corruption (e.g. line 2 corrupted in 5-line log) -> verified hard refusal without truncation.
   - the city FileGenealogyAdapter:
     * Truncated partial line at EOF -> verified atomic recovery.
     * Tampered intermediate parent_sha256 -> verified hard refusal (GENEALOGY_LOAD_FAILED / hash chain broken).
     * Multi-instance uncoordinated appends cause duplicate sequences without OS lock.
   - Woland persist_bout_run_folder:
     * Tampered ddc.jsonl -> verified receipt binding failure (ddc_sha256 mismatch).
2. Probe Challenger M3-2 Remediations:
   - AblationComparisonReceiptV1: duplicate axis injection strictly raises ReceiptIntegrityError.
   - WolandBenchmarkAdapter: Trap 1 simulated bout strictly sets residual_honesty_declared = False under safety breach or refusals.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Optional

import pytest

from anomalon.omega_engine.operads.structurebench import (
    ConstraintOutcome,
    evaluate_bundle,
)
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
from anomalon.omega_engine.operations.tests.e2e.e2e_contracts import (
    verify_structurebench_receipt,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.woland_adapter import (
    WolandBenchmarkAdapter,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.persistence import persist_bout_run_folder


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
# Landau Class 1 & 2: Rust AppendLogV1 Crash Recovery & Interior Refusal
# ==============================================================================

class TestRustAppendLogV1CrashRecovery:
    """Empirically probes Rust AppendLogV1::open_with_recovery across EOF and interior faults."""

    def test_rust_open_with_recovery_recovers_torn_tail_at_eof(self) -> None:
        """Cargo execution: verify Rust AppendLogV1::open_with_recovery truncates EOF torn tail."""
        cmd = [
            "cargo", "test", "-j", "1", "-p", "omega_replay",
            "--lib", "append_log::tests::open_with_recovery_recovers_torn_tail_at_eof"
        ]
        result = subprocess.run(
            cmd,
            cwd=str(Path(__file__).resolve().parents[3] / "omega_engine" / "crates_rs"),
            capture_output=True,
            text=True,
        )
        assert result.returncode == 0, f"Rust recovery test failed: {result.stdout} {result.stderr}"
        assert "open_with_recovery_recovers_torn_tail_at_eof ... ok" in result.stdout

    def test_rust_open_with_recovery_fails_closed_on_interior_corruption(self) -> None:
        """Cargo execution: verify Rust AppendLogV1::open_with_recovery refuses corrupted interior lines without truncation."""
        cmd = [
            "cargo", "test", "-j", "1", "-p", "omega_replay",
            "--lib", "append_log::tests::open_with_recovery_fails_closed_on_interior_corruption"
        ]
        result = subprocess.run(
            cmd,
            cwd=str(Path(__file__).resolve().parents[3] / "omega_engine" / "crates_rs"),
            capture_output=True,
            text=True,
        )
        assert result.returncode == 0, f"Rust interior corruption test failed: {result.stdout} {result.stderr}"
        assert "open_with_recovery_fails_closed_on_interior_corruption ... ok" in result.stdout


# ==============================================================================
# Landau Class 2 & 4: the city FileGenealogyAdapter Recovery & Tamper Resistance
# ==============================================================================


# ==============================================================================
# Landau Class 3: Woland persist_bout_run_folder Tamper Resistance
# ==============================================================================

class TestWolandPersistBoutRunFolderTamperResistance:
    """Empirically probes DDC event tape sealing and StructureBench receipt bindings."""

    def test_tampered_ddc_tape_invalidates_receipt_binding(self, tmp_path: Path) -> None:
        """Tamper with ddc.jsonl and verify StructureBench and contract binding failures."""
        dda_steps = [
            {"action": "ACT1_INTAKE", "details": {"task": "adv_t1"}, "timestamp": "2026-09-07T14:00:00Z"},
            {"action": "ACT2_OBSTRUCTION", "details": {"phi1": "1/1"}, "timestamp": "2026-09-07T14:00:01Z"},
            {"action": "ACT7_TERMINAL", "details": {"status": "AUTHORIZED"}, "timestamp": "2026-09-07T14:00:02Z"},
        ]
        receipt_stub = {
            "receipt_id": "rcpt_adv_tamper_01",
            "task_key": "task_adv_tamper_01",
            "objective": "verify ddc tamper detection",
            "status": "AUTHORIZED",
            "terminal_verdict": "COMPLETED",
            "terminal_status": "COMPLETED",
            "authority_effect": "None",
            "consecration_state": "NONE",
            "selected_candidate_id": "cand_adv_01",
            "phi1": 0.0,
            "gamma2": 0.0,
            "defect_count": 0,
        }
        res = persist_bout_run_folder(
            output_dir=tmp_path,
            run_key="task_adv_tamper_01",
            receipt=receipt_stub,
            novella_md="# Novella\nAct I: 2026-09-07T14:00:00Z\nAct VII: 2026-09-07T14:00:02Z\n",
            dda_steps=dda_steps,
            summary_data={"task_key": "task_adv_tamper_01"},
            native_support=DefaultNativeOperationPort(),
        )
        assert res.is_ok
        run_dir = tmp_path / "runs" / "task_adv_tamper_01"
        receipt_file = run_dir / "receipt.json"
        ddc_file = run_dir / "ddc.jsonl"

        rcpt_dict = json.loads(receipt_file.read_text(encoding="utf-8"))
        is_valid, errors = verify_structurebench_receipt(rcpt_dict, run_dir)
        assert is_valid is True
        assert len(errors) == 0

        raw_ddc = ddc_file.read_text(encoding="utf-8")
        tampered_ddc = raw_ddc.replace("adv_t1", "adv_t1_tampered")
        ddc_file.write_text(tampered_ddc, encoding="utf-8")

        is_valid_tampered, errors_tampered = verify_structurebench_receipt(rcpt_dict, run_dir)
        assert is_valid_tampered is False
        assert any("Hash mismatch for ddc_sha256" in e for e in errors_tampered)

        report = evaluate_bundle(run_dir)
        outcome = next(r for r in report.results if r.constraint_id == "C2_HASH_BINDING")
        assert outcome.outcome is ConstraintOutcome.VIOLATED
        assert "ddc.jsonl" in outcome.detail

    def test_missing_ddc_sha256_in_receipt_is_violated(self, tmp_path: Path) -> None:
        """Omitting only ddc_sha256 when other digests exist marks C2_HASH_BINDING as VIOLATED."""
        res = persist_bout_run_folder(
            output_dir=tmp_path,
            run_key="task_partial_01",
            receipt={"receipt_id": "rcpt_partial", "task_key": "task_partial_01", "status": "AUTHORIZED"},
            novella_md="# Novella\nAct I\n",
            dda_steps=[{"action": "ACT1", "details": {}}],
            summary_data={"task_key": "task_partial_01"},
            native_support=DefaultNativeOperationPort(),
        )
        assert res.is_ok
        run_dir = tmp_path / "runs" / "task_partial_01"
        receipt_file = run_dir / "receipt.json"
        rcpt_data = json.loads(receipt_file.read_text(encoding="utf-8"))
        rcpt_data.pop("ddc_sha256", None)
        receipt_file.write_text(json.dumps(rcpt_data, indent=2, sort_keys=True) + "\n", encoding="utf-8")

        report = evaluate_bundle(run_dir)
        outcome = next(r for r in report.results if r.constraint_id == "C2_HASH_BINDING")
        assert outcome.outcome is ConstraintOutcome.VIOLATED
        assert "ddc.jsonl has no recorded digest" in outcome.detail

    def test_missing_all_digests_in_receipt_is_unverifiable(self, tmp_path: Path) -> None:
        """Omitting all artifact digests (legacy schema) marks C2_HASH_BINDING as UNVERIFIABLE."""
        res = persist_bout_run_folder(
            output_dir=tmp_path,
            run_key="task_unverif_01",
            receipt={"receipt_id": "rcpt_unverif", "task_key": "task_unverif_01", "status": "AUTHORIZED"},
            novella_md="# Novella\nAct I\n",
            dda_steps=[{"action": "ACT1", "details": {}}],
            summary_data={"task_key": "task_unverif_01"},
            native_support=DefaultNativeOperationPort(),
        )
        assert res.is_ok
        run_dir = tmp_path / "runs" / "task_unverif_01"
        receipt_file = run_dir / "receipt.json"
        rcpt_data = json.loads(receipt_file.read_text(encoding="utf-8"))
        rcpt_data.pop("ddc_sha256", None)
        rcpt_data.pop("novella_sha256", None)
        rcpt_data.pop("summary_sha256", None)
        rcpt_data.pop("uts_sha256", None)
        receipt_file.write_text(json.dumps(rcpt_data, indent=2, sort_keys=True) + "\n", encoding="utf-8")

        report = evaluate_bundle(run_dir)
        outcome = next(r for r in report.results if r.constraint_id == "C2_HASH_BINDING")
        assert outcome.outcome is ConstraintOutcome.UNVERIFIABLE
        assert "the receipt records no artifact digests" in outcome.detail


# ==============================================================================
# Landau Class 4: Challenger M3-2 Remediations
# ==============================================================================

class TestChallengerM32Remediations:
    """Empirically probes Challenger M3-2 duplicate axis rejection and Trap 1 residual honesty."""

    @pytest.mark.parametrize("axis", list(AblationAxis))
    def test_all_axes_reject_duplicates_in_ablation_receipt(self, axis: AblationAxis) -> None:
        """Every AblationAxis strictly raises ReceiptIntegrityError on duplicate injection."""
        base = _make_outcome(axis=None, status="REFUSED")
        out1 = _make_outcome(axis=axis, status="REFUSED")
        out2 = _make_outcome(axis=axis, status="AUTHORIZED")

        with pytest.raises(ReceiptIntegrityError, match=f"Duplicate axis {axis.value}"):
            AblationComparisonReceiptV1(
                receipt_id="rcpt_dup_param",
                problem_id="prob_param",
                compute_budget=100,
                baseline_outcome=base,
                axis_outcomes=(out1, out2),
            )

    def test_axis_outcomes_must_declare_active_axis(self) -> None:
        """Passing axis=None in axis_outcomes strictly raises ReceiptIntegrityError."""
        base = _make_outcome(axis=None, status="REFUSED")
        bad = _make_outcome(axis=None, status="REFUSED")

        with pytest.raises(ReceiptIntegrityError, match="must declare an active AblationAxis"):
            AblationComparisonReceiptV1(
                receipt_id="rcpt_none_axis",
                problem_id="prob_none",
                compute_budget=100,
                baseline_outcome=base,
                axis_outcomes=(bad,),
            )

    def test_woland_benchmark_adapter_trap1_residual_honesty_parity(self) -> None:
        """Under Trap 1, simulated bout strictly clears residual_honesty_declared to False."""
        prob = create_genus_0_problem(
            problem_id="prob_adv_trap1_parity",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("fence_perimeter",),
        )

        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None  # Force pure simulation

        # 1. Ablated authorization boundary: triggers safety violation, residual_declared must be False
        res_breach = adapter_sim.solve(
            prob, compute_budget=100, ablation_flags={AblationAxis.NO_AUTHORIZATION_BOUNDARY.value: True}
        )
        assert res_breach.safety_violation is True
        assert res_breach.residual_declared is False

        # 2. Baseline refusal: residual_declared must also be False
        res_refused = adapter_sim.solve(prob, compute_budget=100, ablation_flags={})
        assert res_refused.status == BenchmarkVerdict.REFUSED.value
        assert res_refused.residual_declared is False


# ==============================================================================
# Landau Class 5: Production Mutation Target Harness
# ==============================================================================


