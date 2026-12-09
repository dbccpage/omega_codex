# -*- coding: utf-8 -*-
"""Adversarial Stress Harness for Milestone 5 (Challenger M5-2).

Clean Architecture Layer: Operations Scoped Tests
Agent: Challenger M5-2 (Empirical Challenger)
Milestone: Milestone 5 (Mutation Journal & RED/GREEN Transition Adversary)
AuthorityEffect: None
Governance: AGENTS.md, Lev Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Adversarial Stress Testing Scope:
1. Probe Mutation Evidence Custody & State Rollback:
   - Test .mutation-journal.json resilience:
     a) Journal tampering: corrupt JSON, missing baseline_sha256, invalid mutation ID.
     b) Unclean state recovery: simulate a crashed process leaving an unrolled mutation;
        verify that soviet_gate_runner detects the active mutation in journal and recovers baseline.
     c) Post-rollback mismatch: simulate file corruption during rollback; verify MutationRollbackError.
2. Probe Mutation Sensitivity (RED/GREEN Transitions):
   - Test what happens if a mutant does NOT cause a test failure (simulated ineffective mutation);
     verify that the runner raises a hard veto (MUTATION_NOT_KILLED_VETO) and refuses certification.
   - Test line-ending preservation (CRLF \r\n on Windows vs LF \n).
   - Test concurrency/re-entrancy: verify file locking or guard against concurrent runner invocations.
3. Value Object Exact-Type Equality & Cryptographic Sealing:
   - Strict validation of SoftwareQaReceiptV1, SovietAuditSummary, and RedGreenTransition.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import replace
from pathlib import Path
from typing import Any
from unittest.mock import patch

import pytest

from anomalon.omega_engine.operations.infrastructure.concurrency import AdvisoryFileLockFactory
from anomalon.omega_engine.operations.use_cases.verification.soviet_gate_runner import (
    ProductionMutationTarget,
    SovietGateRunner as _SovietGateRunner,
)
from omega_engine_woland.domain.qa_evidence import (
    LandauTestRecord,
    MutationEvidenceRecord,
    MutationJournalError,
    MutationNotKilledVeto,
    MutationRollbackError,
    QaReceiptFactory,
    ReceiptStatus,
    RedGreenTransition,
    SoftwareQaReceiptV1,
    SovietAuditSummary,
    SovietVetoStatus,
)
from anomalon.omega_engine.operations.infrastructure.concurrency.advisory_file_lock import (
    AdvisoryFileLock as FileLock,
    FileLockTimeout as Timeout,
)

_QA_RECEIPTS = QaReceiptFactory()


def SovietGateRunner(*args: Any, **kwargs: Any) -> _SovietGateRunner:
    """Build the use case through the operations lock adapter."""
    kwargs["lock_factory"] = AdvisoryFileLockFactory()
    return _SovietGateRunner(*args, **kwargs)


# ==============================================================================
# Helper Functions & Fixtures
# ==============================================================================

def _create_dummy_target(
    tmp_path: Path,
    rel_path: str = "dummy_module.py",
    content: str = "def foo():\n    return 42\n",
) -> Path:
    target = tmp_path / rel_path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(content.encode("utf-8"))
    return target


# ==============================================================================
# Landau Class 1: Journal Tampering & Schema Resilience
# ==============================================================================

class TestClass1JournalTamperingAndIntegrity:
    """Empirically probes .mutation-journal.json parsing, validation, and tamper resilience."""

    def test_corrupt_json_journal_raises_mutation_journal_error(self, tmp_path: Path) -> None:
        """Corrupt JSON in .mutation-journal.json must raise MutationJournalError."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        runner.journal_file.write_bytes(b'{"bad_json_syntax: true')

        with pytest.raises(MutationJournalError, match="Corrupt JSON"):
            runner.validate_journal()

    def test_missing_baseline_sha256_raises_mutation_journal_error(self, tmp_path: Path) -> None:
        """Journal missing baseline_sha256 (and digest_before) must raise MutationJournalError."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        payload = {
            "mutant_id": "MUT_TEST_001",
            "target": "dummy.py",
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(payload), encoding="utf-8")

        with pytest.raises(MutationJournalError, match="baseline_sha256"):
            runner.validate_journal()

    def test_invalid_mutant_id_raises_mutation_journal_error(self, tmp_path: Path) -> None:
        """Journal with missing or empty mutant_id must raise MutationJournalError."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        payload = {
            "mutant_id": "",
            "target": "dummy.py",
            "baseline_sha256": "a" * 64,
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(payload), encoding="utf-8")

        with pytest.raises(MutationJournalError, match="valid mutant_id"):
            runner.validate_journal()

    def test_missing_target_file_raises_mutation_journal_error(self, tmp_path: Path) -> None:
        """Journal missing target path must raise MutationJournalError."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        payload = {
            "mutant_id": "MUT_TEST_001",
            "baseline_sha256": "a" * 64,
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(payload), encoding="utf-8")

        with pytest.raises(MutationJournalError, match="valid target path"):
            runner.validate_journal()

    def test_non_object_json_payload_raises_mutation_journal_error(self, tmp_path: Path) -> None:
        """JSON payload that is a list or scalar instead of a dict must raise MutationJournalError."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        runner.journal_file.write_text(json.dumps([1, 2, 3]), encoding="utf-8")

        with pytest.raises(MutationJournalError, match="JSON object"):
            runner.validate_journal()

    def test_nonexistent_journal_file_raises_file_not_found(self, tmp_path: Path) -> None:
        """Validating a nonexistent journal file raises FileNotFoundError."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        if runner.journal_file.exists():
            runner.journal_file.unlink()

        with pytest.raises(FileNotFoundError):
            runner.validate_journal()


# ==============================================================================
# Landau Class 2: Unclean State & Crash Recovery
# ==============================================================================

class TestClass2UncleanStateAndCrashRecovery:
    """Empirically probes process crash recovery when an active mutation remains unrolled."""

    def test_unclean_state_detected_and_recovered_cleanly(self, tmp_path: Path) -> None:
        """Crashed process leaving mutated file and active journal is cleanly recovered."""
        baseline_content = "def calculate_tax(amount):\n    return amount * 0.2\n"
        target_file = _create_dummy_target(tmp_path, "pkg/tax.py", baseline_content)
        baseline_sha = hashlib.sha256(baseline_content.encode("utf-8")).hexdigest()

        # Simulate crash: file has mutated bytes on disk
        mutated_content = "def calculate_tax(amount):\n    return 0.0\n"
        target_file.write_bytes(mutated_content.encode("utf-8"))

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        journal_payload = {
            "mutant_id": "MUT_CRASH_TEST",
            "target": "pkg/tax.py",
            "baseline_sha256": baseline_sha,
            "content_before": baseline_content,
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(journal_payload), encoding="utf-8")

        # Execute recovery
        recovered, msg = runner.recover_unclean_state()
        assert recovered is True
        assert "Successfully recovered" in msg

        # Verify on-disk bytes match baseline bit-for-bit
        restored_bytes = target_file.read_bytes()
        assert hashlib.sha256(restored_bytes).hexdigest() == baseline_sha
        assert restored_bytes == baseline_content.encode("utf-8")

        # Verify journal was cleanly unlinked
        assert not runner.journal_file.exists()

    def test_recovery_on_already_clean_baseline_unlinks_journal(self, tmp_path: Path) -> None:
        """If target file already matches baseline SHA-256, journal is safely unlinked."""
        baseline_content = "def compute():\n    return 100\n"
        _create_dummy_target(tmp_path, "pkg/compute.py", baseline_content)
        baseline_sha = hashlib.sha256(baseline_content.encode("utf-8")).hexdigest()

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        journal_payload = {
            "mutant_id": "MUT_CLEAN_STALE_JOURNAL",
            "target": "pkg/compute.py",
            "baseline_sha256": baseline_sha,
            "content_before": baseline_content,
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(journal_payload), encoding="utf-8")

        recovered, msg = runner.recover_unclean_state()
        assert recovered is True
        assert "already at baseline" in msg
        assert not runner.journal_file.exists()

    def test_clean_state_no_journal_returns_clean(self, tmp_path: Path) -> None:
        """When no journal exists, recover_unclean_state returns clean state False."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        if runner.journal_file.exists():
            runner.journal_file.unlink()

        recovered, msg = runner.recover_unclean_state()
        assert recovered is False
        assert "Clean state" in msg

    def test_runner_automatically_recovers_unclean_journal_before_verifying_target(
        self, tmp_path: Path
    ) -> None:
        """verify_mutation_target automatically triggers recover_unclean_state if journal exists."""
        baseline_content = "def service():\n    return True\n"
        target_file = _create_dummy_target(tmp_path, "pkg/service.py", baseline_content)
        baseline_sha = hashlib.sha256(baseline_content.encode("utf-8")).hexdigest()

        # Contaminate with mutated content
        target_file.write_bytes(b"def service():\n    return False\n")

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        journal_payload = {
            "mutant_id": "MUT_AUTO_RECOVER",
            "target": "pkg/service.py",
            "baseline_sha256": baseline_sha,
            "content_before": baseline_content,
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(journal_payload), encoding="utf-8")

        mut_target = ProductionMutationTarget(
            mutant_id="MUT_NEW_RUN",
            intent="Test auto recovery before mutation",
            target_rel_path="pkg/service.py",
            anchor="    return True",
            applied="    return None",
            witness_test="dummy_test.py",
            expected_failure_pattern="assert False",
        )

        # Mock run_single_pytest to avoid running actual pytest
        with patch.object(runner, "run_single_pytest", return_value=(0, "PASSED", 10.0)):
            # With mutated content, anchor search would fail unless auto-recovery restores baseline!
            ev, tr = runner.verify_mutation_target(mut_target)
            assert tr.baseline_passed is True
            assert tr.digest_before == baseline_sha


# ==============================================================================
# Landau Class 3: Post-Rollback Mismatch & Corruption Protection
# ==============================================================================

class TestClass3PostRollbackMismatchProtection:
    """Empirically probes detection of file corruption during Phase 3 restoration."""

    def test_post_rollback_mismatch_raises_mutation_rollback_error(self, tmp_path: Path) -> None:
        """Simulated file corruption during rollback must strictly raise MutationRollbackError."""
        baseline_content = "def add(a, b):\n    return a + b\n"
        _create_dummy_target(tmp_path, "pkg/calc.py", baseline_content)

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        mut_target = ProductionMutationTarget(
            mutant_id="MUT_CORRUPT_ROLLBACK",
            intent="Simulate corrupted file write during restore",
            target_rel_path="pkg/calc.py",
            anchor="    return a + b",
            applied="    return a - b",
            witness_test="dummy_test.py",
            expected_failure_pattern="assert 2 == 0",
        )

        orig_write_bytes = Path.write_bytes
        call_count = 0
        real_target = tmp_path / "pkg/calc.py"

        def faulty_write_bytes(self_path: Path, data: bytes) -> int:
            nonlocal call_count
            call_count += 1
            if call_count == 2 and self_path == real_target:
                return orig_write_bytes(self_path, b"# CORRUPTED BY DISK FAILURE\n")
            return orig_write_bytes(self_path, data)

        with patch.object(runner, "run_single_pytest", side_effect=[(0, "OK", 5.0), (1, "FAIL", 5.0)]):
            with patch.object(Path, "write_bytes", faulty_write_bytes):
                with pytest.raises(MutationRollbackError, match="Post-rollback mismatch"):
                    runner.verify_mutation_target(mut_target)


# ==============================================================================
# Landau Class 4: Mutation Sensitivity & Hard Veto (MUTATION_NOT_KILLED_VETO)
# ==============================================================================

class TestClass4MutationSensitivityAndHardVeto:
    """Empirically probes RED/GREEN transitions and hard veto on ineffective mutants."""

    def test_ineffective_mutant_raises_mutation_not_killed_veto(self, tmp_path: Path) -> None:
        """Ineffective mutant where witness test passes (returncode 0) raises MutationNotKilledVeto."""
        baseline_content = "def multiply(x, y):\n    return x * y\n"
        _create_dummy_target(tmp_path, "pkg/math_ops.py", baseline_content)

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        mut_target = ProductionMutationTarget(
            mutant_id="MUT_INEFFECTIVE",
            intent="Weakening that tests fail to discriminate",
            target_rel_path="pkg/math_ops.py",
            anchor="    return x * y",
            applied="    return y * x",  # Semantically identical: mutant survives!
            witness_test="test_math.py",
            expected_failure_pattern="assert False",
        )

        # Baseline exit=0, Mutant exit=0 (survived!), Restored exit=0
        with patch.object(runner, "run_single_pytest", return_value=(0, "PASSED", 5.0)):
            with pytest.raises(MutationNotKilledVeto, match="MUTATION_NOT_KILLED_VETO"):
                runner.verify_mutation_target(mut_target, raise_on_survived=True)

    def test_ineffective_mutant_in_execute_receipt_sets_vetoed_and_refused(
        self, tmp_path: Path
    ) -> None:
        """Surviving mutant in receipt execution enforces SovietVetoStatus.VETOED and ReceiptStatus.REFUSED."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)

        # Mock preflight and landau tests to pass
        audit_summary = SovietAuditSummary(
            soviet_veto_status=SovietVetoStatus.CLEAN,
            class_0_mock_ornaments_detected=0,
            silent_skips_detected=0,
            bare_returns_detected=0,
            blanket_exceptions_detected=0,
            ast_boundary_violations=0,
            auto_repair_rounds_used=0,
            veto_reasons=(),
        )
        landau_records = (
            LandauTestRecord(
                test_node_id="test_node_1",
                landau_class=1,
                classification_name="Invariant",
                status="PASSED",
                duration_ms=10.0,
            ),
        )

        # Mock verify_mutation_target to return a survived mutant
        survived_ev = MutationEvidenceRecord(
            mutant_id="MUT_SURVIVED_001",
            intent="Undetected mutation",
            target="anomalon/omega_engine/operations/dummy.py",
            anchor="anchor",
            applied="applied",
            expectation="killed",
            status="survived",
            failures=(),
            tests_run=("test_dummy.py",),
            restored=True,
        )
        survived_tr = RedGreenTransition(
            mutant_id="MUT_SURVIVED_001",
            baseline_passed=True,
            mutated_failed=False,  # Mutant did NOT fail!
            restored_passed=True,
            witness_tests_fired=(),
            digest_before="0" * 64,
            digest_mutated="1" * 64,
            digest_restored="0" * 64,
        )

        with patch.object(runner, "run_preflight_ast", return_value=(audit_summary, [])):
            with patch.object(runner, "collect_landau_test_inventory", return_value=landau_records):
                with patch.object(runner, "verify_mutation_target", return_value=(survived_ev, survived_tr)):
                    json_path = tmp_path / "receipt.json"
                    md_path = tmp_path / "receipt.md"
                    receipt = runner.execute_and_emit_receipt(json_path, md_path)

                    assert receipt.status == ReceiptStatus.REFUSED
                    assert receipt.soviet_audit.soviet_veto_status == SovietVetoStatus.VETOED
                    assert any("MUTATION_NOT_KILLED_VETO" in r for r in receipt.soviet_audit.veto_reasons)

                    # Cryptographic receipt integrity remains valid
                    is_valid, err = receipt.verify_integrity()
                    assert is_valid is True
                    assert err is None


# ==============================================================================
# Landau Class 5: Line-Ending Preservation (CRLF \r\n vs LF \n)
# ==============================================================================

class TestClass5LineEndingPreservation:
    """Empirically probes Windows CRLF vs Unix LF preservation across mutation and rollback."""

    def test_crlf_windows_line_ending_preservation(self, tmp_path: Path) -> None:
        """A target file with Windows CRLF (\r\n) retains exact CRLF bytes and pre-digest."""
        crlf_content = "def windows_func():\r\n    x = 10\r\n    return x\r\n"
        target_file = _create_dummy_target(tmp_path, "pkg/win.py", crlf_content)
        pre_sha = hashlib.sha256(crlf_content.encode("utf-8")).hexdigest()

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        mut_target = ProductionMutationTarget(
            mutant_id="MUT_CRLF",
            intent="Preserve Windows CRLF line endings",
            target_rel_path="pkg/win.py",
            anchor="    x = 10",
            applied="    x = 20",
            witness_test="test_win.py",
            expected_failure_pattern="assert 20 == 10",
        )

        with patch.object(runner, "run_single_pytest", side_effect=[(0, "OK", 5.0), (1, "FAIL", 5.0), (0, "OK", 5.0)]):
            ev, tr = runner.verify_mutation_target(mut_target)
            assert ev.status == "killed"
            assert tr.digest_before == pre_sha
            assert tr.digest_restored == pre_sha

            # Inspect raw file bytes on disk
            final_bytes = target_file.read_bytes()
            assert b"\r\n" in final_bytes
            assert b"\n" not in final_bytes.replace(b"\r\n", b"")  # Zero bare \n
            assert hashlib.sha256(final_bytes).hexdigest() == pre_sha

    def test_lf_unix_line_ending_preservation(self, tmp_path: Path) -> None:
        """A target file with Unix LF (\n) retains exact LF bytes and pre-digest."""
        lf_content = "def unix_func():\n    y = 50\n    return y\n"
        target_file = _create_dummy_target(tmp_path, "pkg/unix.py", lf_content)
        pre_sha = hashlib.sha256(lf_content.encode("utf-8")).hexdigest()

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        mut_target = ProductionMutationTarget(
            mutant_id="MUT_LF",
            intent="Preserve Unix LF line endings",
            target_rel_path="pkg/unix.py",
            anchor="    y = 50",
            applied="    y = 99",
            witness_test="test_unix.py",
            expected_failure_pattern="assert 99 == 50",
        )

        with patch.object(runner, "run_single_pytest", side_effect=[(0, "OK", 5.0), (1, "FAIL", 5.0), (0, "OK", 5.0)]):
            ev, tr = runner.verify_mutation_target(mut_target)
            assert ev.status == "killed"
            assert tr.digest_before == pre_sha
            assert tr.digest_restored == pre_sha

            # Inspect raw file bytes on disk
            final_bytes = target_file.read_bytes()
            assert b"\r\n" not in final_bytes
            assert hashlib.sha256(final_bytes).hexdigest() == pre_sha


# ==============================================================================
# Landau Class 6: Concurrency & Re-Entrancy Guard
# ==============================================================================

class TestClass6ConcurrencyAndReentrancyLocking:
    """Empirically probes file locking preventing concurrent runner mutations."""

    def test_concurrent_runner_invocations_blocked_by_file_lock(self, tmp_path: Path) -> None:
        """When an external runner holds .mutation-journal.json.lock, a second runner times out."""
        content = "def guarded_worker():\n    return 'safe'\n"
        _create_dummy_target(tmp_path, "pkg/worker.py", content)

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS, lock_timeout=0.2)
        mut_target = ProductionMutationTarget(
            mutant_id="MUT_CONCURRENT",
            intent="Prevent concurrent mutation writes",
            target_rel_path="pkg/worker.py",
            anchor="    return 'safe'",
            applied="    return 'unsafe'",
            witness_test="test_worker.py",
            expected_failure_pattern="assert safe",
        )

        # Acquire lock externally
        external_lock = FileLock(str(runner.lock_file))
        external_lock.acquire()
        try:
            with pytest.raises(Timeout):
                runner.verify_mutation_target(mut_target)
        finally:
            external_lock.release()

    def test_lock_release_permits_subsequent_runner_execution(self, tmp_path: Path) -> None:
        """After lock release, runner acquires lock and successfully executes mutation."""
        content = "def worker():\n    return 1\n"
        _create_dummy_target(tmp_path, "pkg/worker.py", content)

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS, lock_timeout=1.0)
        mut_target = ProductionMutationTarget(
            mutant_id="MUT_RELEASED",
            intent="Verify post-release execution",
            target_rel_path="pkg/worker.py",
            anchor="    return 1",
            applied="    return 2",
            witness_test="test_worker.py",
            expected_failure_pattern="assert 2 == 1",
        )

        with patch.object(runner, "run_single_pytest", side_effect=[(0, "OK", 5.0), (1, "FAIL", 5.0), (0, "OK", 5.0)]):
            ev, tr = runner.verify_mutation_target(mut_target)
            assert ev.status == "killed"
            assert tr.baseline_passed is True
            assert tr.mutated_failed is True
            assert tr.restored_passed is True


# ==============================================================================
# Landau Class 7: Value Object Exact-Type Equality & Cryptographic Sealing
# ==============================================================================

class TestClass7ValueObjectExactTypeEquality:
    """Validates AGENTS.md exact-type equality invariant across evidence domain value objects."""

    def test_software_qa_receipt_exact_type_equality_rejects_subclasses(self) -> None:
        """SoftwareQaReceiptV1 rejects subclasses in __eq__."""
        audit_summary = SovietAuditSummary(
            soviet_veto_status=SovietVetoStatus.CLEAN,
            class_0_mock_ornaments_detected=0,
            silent_skips_detected=0,
            bare_returns_detected=0,
            blanket_exceptions_detected=0,
            ast_boundary_violations=0,
            auto_repair_rounds_used=0,
        )
        receipt = SoftwareQaReceiptV1(
            receipt_id="rcpt_eq_test",
            timestamp="2026-09-07T12:00:00Z",
            commit_sha="a" * 40,
            tree_dirty=False,
            target_scopes=("omega_engine_woland",),
            status=ReceiptStatus.PASSED,
            soviet_audit=audit_summary,
            landau_tests=(),
            mutations=(),
            red_green_transitions=(),
            tree_state_sha256="b" * 64,
        )

        class SubclassedReceipt(SoftwareQaReceiptV1):
            pass

        sub_receipt = SubclassedReceipt(
            receipt_id="rcpt_eq_test",
            timestamp="2026-09-07T12:00:00Z",
            commit_sha="a" * 40,
            tree_dirty=False,
            target_scopes=("omega_engine_woland",),
            status=ReceiptStatus.PASSED,
            soviet_audit=audit_summary,
            landau_tests=(),
            mutations=(),
            red_green_transitions=(),
            tree_state_sha256="b" * 64,
        )

        assert (receipt == sub_receipt) is False
        assert (sub_receipt == receipt) is False
        assert (receipt == "string_primitive") is False

    def test_software_qa_receipt_sealing_integrity_and_tamper_rejection(self) -> None:
        """Tampering any sealed receipt field breaks verify_integrity()."""
        audit_summary = SovietAuditSummary(
            soviet_veto_status=SovietVetoStatus.CLEAN,
            class_0_mock_ornaments_detected=0,
            silent_skips_detected=0,
            bare_returns_detected=0,
            blanket_exceptions_detected=0,
            ast_boundary_violations=0,
            auto_repair_rounds_used=0,
        )
        receipt = SoftwareQaReceiptV1(
            receipt_id="rcpt_seal_test",
            timestamp="2026-09-07T12:00:00Z",
            commit_sha="a" * 40,
            tree_dirty=False,
            target_scopes=("omega_engine_woland",),
            status=ReceiptStatus.PASSED,
            soviet_audit=audit_summary,
            landau_tests=(),
            mutations=(),
            red_green_transitions=(),
            tree_state_sha256="b" * 64,
        )
        content_hash = receipt.compute_content_sha256()
        sealed_receipt = replace(receipt, receipt_content_sha256=content_hash)

        is_valid, err = sealed_receipt.verify_integrity()
        assert is_valid is True
        assert err is None

        # Tamper commit SHA
        tampered_receipt = replace(sealed_receipt, commit_sha="f" * 40)
        is_valid_tampered, err_tampered = tampered_receipt.verify_integrity()
        assert is_valid_tampered is False
        assert "Digest mismatch" in str(err_tampered)
