# -*- coding: utf-8 -*-
"""Adversarial Stress Harness for Milestone 5 Iteration 2 (Challenger M5-It2-2).

Clean Architecture Layer: Operations Scoped Tests
Agent: Challenger M5-It2-2 (Empirical Challenger)
Milestone: Milestone 5 Iteration 2 (Soviet Gate Concurrency & Rollback Adversary)
AuthorityEffect: None
Governance: AGENTS.md, Lev Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Adversarial Stress Testing Scope:
1. Concurrency & High-Load Locking:
   - Multi-process mutual exclusion on .mutation-journal.json.lock
   - High-load lock contention, timeouts, and sequential queueing
   - Rapid lock/unlock stress cycles (100 iterations)
2. Crash Recovery & Journal Fuzzing Under Stress:
   - Rapid crash-and-recovery iterations (50 cycles) with bit-for-bit SHA-256 verification
   - Fuzzed torn/corrupted journal payloads (truncated JSON, invalid schemas, unicode noise)
   - Post-rollback corruption detection (MutationRollbackError)
   - Multi-platform line ending preservation under repeated rollbacks (CRLF vs LF)
3. AST Inspector & Catalog Invariants:
   - Full AST veto detection (Class 0, silent skips, bare returns, blanket exceptions, domain leaks)
   - Production mutation catalog validation across all 4 targets
"""

from __future__ import annotations

import hashlib
import json
import multiprocessing as mp
import os
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Tuple

import pytest

from anomalon.omega_engine.operations.infrastructure.concurrency import AdvisoryFileLockFactory
from anomalon.omega_engine.operations.use_cases.verification.soviet_gate_runner import (
    VERIFIED_MUTATION_CATALOG,
    ProductionMutationTarget,
    inspect_targets,
    SovietGateRunner as _SovietGateRunner,
)
from omega_engine_woland.domain.qa_evidence import (
    MutationJournalError,
    MutationNotKilledVeto,
    MutationRollbackError,
    QaReceiptFactory,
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
# Helper Functions for Concurrency & Crash Testing
# ==============================================================================

def _worker_lock_contention(lock_path_str: str, hold_duration: float, result_queue: Any) -> None:
    """Worker function executed in separate process to test lock mutual exclusion."""
    lock = FileLock(lock_path_str, timeout=5.0)
    try:
        with lock:
            result_queue.put(("ACQUIRED", os.getpid(), time.perf_counter()))
            time.sleep(hold_duration)
            result_queue.put(("RELEASED", os.getpid(), time.perf_counter()))
    except Timeout:
        result_queue.put(("TIMEOUT", os.getpid(), time.perf_counter()))
    except Exception as e:
        result_queue.put(("ERROR", os.getpid(), str(e)))


def _worker_try_lock(lock_path_str: str, timeout_sec: float) -> Tuple[bool, str]:
    """Worker function to test lock acquisition with explicit timeout."""
    lock = FileLock(lock_path_str, timeout=timeout_sec)
    try:
        with lock:
            return (True, "ACQUIRED")
    except Timeout:
        return (False, "TIMEOUT")


# ==============================================================================
# Landau Class 1: High-Load Concurrency & Lock Stress Testing
# ==============================================================================

class TestClass1HighLoadConcurrencyAndLocking:
    """Empirical concurrency stress tests for Soviet Gate Runner file locking."""

    def test_multiprocess_lock_mutual_exclusion(self, tmp_path: Path) -> None:
        """Verify that two separate OS processes cannot simultaneously hold the mutation lock."""
        lock_path = tmp_path / ".mutation-journal.json.lock"
        ctx = mp.get_context("spawn")
        queue = ctx.Queue()

        p1 = ctx.Process(target=_worker_lock_contention, args=(str(lock_path), 0.3, queue))
        p2 = ctx.Process(target=_worker_lock_contention, args=(str(lock_path), 0.3, queue))

        p1.start()
        time.sleep(0.05)  # Ensure p1 acquires first
        p2.start()

        p1.join(timeout=10.0)
        p2.join(timeout=10.0)

        events: list[tuple[str, int, float]] = []
        while not queue.empty():
            events.append(queue.get_nowait())

        # Filter acquired and released events
        acquired_events = [e for e in events if e[0] == "ACQUIRED"]
        released_events = [e for e in events if e[0] == "RELEASED"]

        assert len(acquired_events) == 2, f"Expected 2 acquired events, got {events}"
        assert len(released_events) == 2, f"Expected 2 released events, got {events}"

        # Verify strict non-overlapping intervals (mutual exclusion)
        e1_rel = released_events[0]
        e2_acq = acquired_events[1]

        assert e2_acq[2] >= e1_rel[2] - 0.01, (
            f"Overlap detected! Process 2 acquired at {e2_acq[2]} before Process 1 released at {e1_rel[2]}"
        )

    def test_high_load_contention_timeout_and_queueing(self, tmp_path: Path) -> None:
        """Under heavy contention, processes with short timeout raise Timeout without corrupting lock."""
        lock_path = tmp_path / ".mutation-journal.json.lock"
        main_lock = FileLock(str(lock_path), timeout=1.0)

        with main_lock:
            with ThreadPoolExecutor(max_workers=5) as executor:
                futures = [executor.submit(_worker_try_lock, str(lock_path), 0.1) for _ in range(5)]
                results = [f.result() for f in futures]

            for success, status in results:
                assert success is False
                assert status == "TIMEOUT"

        success, status = _worker_try_lock(str(lock_path), 2.0)
        assert success is True
        assert status == "ACQUIRED"

    def test_rapid_concurrency_lock_unlock_stress_cycle(self, tmp_path: Path) -> None:
        """Execute 100 rapid lock-work-release cycles across 4 threads with zero lock leaks."""
        lock_path = tmp_path / ".stress.lock"
        counter = [0]
        lock = FileLock(str(lock_path), timeout=10.0)

        def increment_worker(n_iterations: int) -> None:
            for _ in range(n_iterations):
                with lock:
                    cur = counter[0]
                    time.sleep(0.0005)
                    counter[0] = cur + 1

        with ThreadPoolExecutor(max_workers=4) as executor:
            futures = [executor.submit(increment_worker, 25) for _ in range(4)]
            for f in futures:
                f.result()

        assert counter[0] == 100, f"Expected 100 synchronized increments, got {counter[0]}"


# ==============================================================================
# Landau Class 2: Crash Recovery Stress & Journal Fuzzing Under High Load
# ==============================================================================

class TestClass2CrashRecoveryStressAndFuzzing:
    """Empirical crash recovery stress and fuzzed journal resilience testing."""

    def test_rapid_crash_and_recovery_50_cycles(self, tmp_path: Path) -> None:
        """50 consecutive simulated crash-and-recover cycles restore baseline bit-for-bit."""
        base_code = "def target_func(x):\n    return x * 99999\n"
        target = tmp_path / "pkg" / "mod.py"
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(base_code.encode("utf-8"))
        baseline_sha = hashlib.sha256(base_code.encode("utf-8")).hexdigest()

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)

        for i in range(50):
            # 1. Corrupt file to simulate unrolled mutation
            mutated_code = f"def target_func(x):\n    return x * {i}\n"
            target.write_bytes(mutated_code.encode("utf-8"))

            # 2. Write active journal
            payload = {
                "mutant_id": f"MUT_STRESS_{i:03d}",
                "target": "pkg/mod.py",
                "baseline_sha256": baseline_sha,
                "content_before": base_code,
                "timestamp": "2026-09-07T12:00:00Z",
            }
            runner.journal_file.write_text(json.dumps(payload), encoding="utf-8")

            # 3. Recover
            recovered, msg = runner.recover_unclean_state()
            assert recovered is True
            assert "Successfully recovered" in msg

            # 4. Verify bit-for-bit restoration
            current_bytes = target.read_bytes()
            assert hashlib.sha256(current_bytes).hexdigest() == baseline_sha
            assert current_bytes == base_code.encode("utf-8")
            assert not runner.journal_file.exists()

    def test_fuzzed_torn_journal_payloads_raise_mutation_journal_error(self, tmp_path: Path) -> None:
        """30 fuzzed, truncated, torn, or malformed journal payloads strictly raise MutationJournalError."""
        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)

        fuzzed_payloads = [
            b"",  # Empty file
            b"{",  # Truncated opening brace
            b"{\"mutant_id\": \"M1\"",  # Torn mid-stream
            b"{\"mutant_id\": 12345}",  # Non-string mutant_id
            b"{\"mutant_id\": null, \"baseline_sha256\": \"" + (b"a" * 64) + b"\", \"target\": \"x.py\"}",
            b"{\"mutant_id\": \"M1\", \"baseline_sha256\": \"too_short\", \"target\": \"x.py\"}",
            b"{\"mutant_id\": \"M1\", \"baseline_sha256\": \"" + (b"z" * 64) + b"\", \"target\": \"\"}",
            b"{\"mutant_id\": \"M1\", \"baseline_sha256\": null, \"target\": \"x.py\"}",
            b"[1, 2, 3, 4]",  # List payload
            b"\"just a string\"",  # String payload
            b"12345.67",  # Numeric payload
            b"{\"mutant_id\": \"M\", \"target\": \"t.py\"}",  # Missing baseline_sha256
            b"{\"baseline_sha256\": \"" + (b"b" * 64) + b"\", \"target\": \"t.py\"}",  # Missing mutant_id
            b"{\"mutant_id\": \"M\", \"baseline_sha256\": \"" + (b"c" * 64) + b"\"}",  # Missing target
            b"\x00\x01\x02\xff\xfe",  # Binary garbage
            b"{\"mutant_id\": \"M\", \"baseline_sha256\": 123456789, \"target\": \"t.py\"}",
        ]

        valid_json = json.dumps({
            "mutant_id": "MUT_VALID",
            "target": "pkg/test.py",
            "baseline_sha256": "e" * 64,
            "content_before": "def foo(): pass",
        }).encode("utf-8")

        for cut in range(1, 15):
            fuzzed_payloads.append(valid_json[:cut])

        for idx, payload in enumerate(fuzzed_payloads):
            runner.journal_file.write_bytes(payload)
            with pytest.raises(MutationJournalError):
                runner.validate_journal()

    def test_external_tamper_during_rollback_triggers_mutation_rollback_error(self, tmp_path: Path) -> None:
        """If an external write corrupts the target during recovery, MutationRollbackError is raised."""
        target = tmp_path / "pkg" / "tampered.py"
        target.parent.mkdir(parents=True, exist_ok=True)
        baseline_code = "def clean(): return 1\n"
        baseline_sha = hashlib.sha256(baseline_code.encode("utf-8")).hexdigest()

        # Target currently has mutated content on disk (so it attempts recovery)
        target.write_bytes(b"def mutated(): return 0\n")

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)
        # In the journal, content_before specifies something that does NOT match baseline_sha256
        journal_payload = {
            "mutant_id": "MUT_CORRUPT_ROLLBACK",
            "target": "pkg/tampered.py",
            "baseline_sha256": baseline_sha,
            "content_before": "def corrupted(): return 999\n",  # Mismatched content
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(journal_payload), encoding="utf-8")

        with pytest.raises(MutationRollbackError, match="Recovery digest mismatch"):
            runner.recover_unclean_state()

    def test_crlf_and_lf_line_ending_preservation_under_repeated_rollback(self, tmp_path: Path) -> None:
        """Windows CRLF and Unix LF files retain exact digests after mutation and recovery."""
        crlf_code = "line 1\r\nline 2\r\nline 3\r\n"
        crlf_target = tmp_path / "crlf_file.py"
        crlf_target.write_bytes(crlf_code.encode("utf-8"))
        crlf_sha = hashlib.sha256(crlf_code.encode("utf-8")).hexdigest()

        lf_code = "line 1\nline 2\nline 3\n"
        lf_target = tmp_path / "lf_file.py"
        lf_target.write_bytes(lf_code.encode("utf-8"))
        lf_sha = hashlib.sha256(lf_code.encode("utf-8")).hexdigest()

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)

        # 1. Mutate CRLF
        crlf_target.write_bytes(b"mutated\r\n")
        payload_crlf = {
            "mutant_id": "MUT_CRLF",
            "target": "crlf_file.py",
            "baseline_sha256": crlf_sha,
            "content_before": crlf_code,
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(payload_crlf), encoding="utf-8")
        runner.recover_unclean_state()

        assert crlf_target.read_bytes() == crlf_code.encode("utf-8")
        assert hashlib.sha256(crlf_target.read_bytes()).hexdigest() == crlf_sha

        # 2. Mutate LF
        lf_target.write_bytes(b"mutated\n")
        payload_lf = {
            "mutant_id": "MUT_LF",
            "target": "lf_file.py",
            "baseline_sha256": lf_sha,
            "content_before": lf_code,
            "timestamp": "2026-09-07T12:00:00Z",
        }
        runner.journal_file.write_text(json.dumps(payload_lf), encoding="utf-8")
        runner.recover_unclean_state()

        assert lf_target.read_bytes() == lf_code.encode("utf-8")
        assert hashlib.sha256(lf_target.read_bytes()).hexdigest() == lf_sha


# ==============================================================================
# Landau Class 3: Production Mutation Catalog & AST Inspector Invariants
# ==============================================================================

class TestClass3SovietGateRunnerInvariants:
    """Empirical verification of the Soviet AST Inspector and production catalog."""

    def test_all_production_mutation_targets_anchors_unique_and_present(self) -> None:
        """Every mutant in VERIFIED_MUTATION_CATALOG must have exactly 1 anchor occurrence in repo."""
        repo_root = Path.cwd()
        assert len(VERIFIED_MUTATION_CATALOG) == 4, (
            f"Expected 4 verified production mutation targets, found {len(VERIFIED_MUTATION_CATALOG)}"
        )

        for target in VERIFIED_MUTATION_CATALOG:
            target_path = repo_root / target.target_rel_path
            assert target_path.is_file(), f"Catalog target file does not exist: {target_path}"

            raw = target_path.read_bytes()
            assert not raw.startswith(b"\xef\xbb\xbf"), f"Target file has BOM: {target.target_rel_path}"

            text = raw.decode("utf-8")
            newline = "\r\n" if "\r\n" in text else "\n"
            norm_anchor = target.anchor.replace("\r\n", "\n").replace("\n", newline)

            occurrences = text.count(norm_anchor)
            assert occurrences == 1, (
                f"Mutant {target.mutant_id} anchor must occur exactly once in {target.target_rel_path}, found {occurrences}"
            )

    def test_preflight_ast_detects_all_five_soviet_violation_types(self, tmp_path: Path) -> None:
        """Inspect target synthetic files containing all 5 Soviet Inspector violation types."""
        f_class0 = tmp_path / "test_class0.py"
        f_class0.write_text("def test_taut():\n    assert True\n", encoding="utf-8")

        f_skip_dec = tmp_path / "test_skip_dec.py"
        f_skip_dec.write_text("import pytest\n@pytest.mark.skip(reason='no')\ndef test_s(): pass\n", encoding="utf-8")

        f_bare_ret = tmp_path / "test_bare_ret.py"
        f_bare_ret.write_text("def test_bare():\n    return\n", encoding="utf-8")

        f_blanket = tmp_path / "test_blanket.py"
        f_blanket.write_text("def test_swallow():\n    try:\n        1/0\n    except:\n        pass\n", encoding="utf-8")

        domain_dir = tmp_path / "domain"
        domain_dir.mkdir(parents=True, exist_ok=True)
        f_leak = domain_dir / "leaky_service.py"
        f_leak.write_text("import fastapi\n", encoding="utf-8")

        targets = [f_class0, f_skip_dec, f_bare_ret, f_blanket, f_leak]
        summary, violations = inspect_targets(targets, receipts=_QA_RECEIPTS)

        assert summary.soviet_veto_status == SovietVetoStatus.VETOED
        assert summary.class_0_mock_ornaments_detected == 1
        assert summary.silent_skips_detected == 1
        assert summary.bare_returns_detected == 1
        assert summary.blanket_exceptions_detected == 1
        assert summary.ast_boundary_violations == 1
        assert len(summary.veto_reasons) == 5

    def test_ineffective_mutant_strictly_raises_mutation_not_killed_veto(self, tmp_path: Path) -> None:
        """When raise_on_survived=True, an ineffective mutation raises MutationNotKilledVeto."""
        target = tmp_path / "pkg" / "mod.py"
        target.parent.mkdir(parents=True, exist_ok=True)
        base_code = "def add(a, b): return a + b\n"
        target.write_bytes(base_code.encode("utf-8"))

        runner = SovietGateRunner(repo_root=tmp_path, receipts=_QA_RECEIPTS)

        ineffective_target = ProductionMutationTarget(
            mutant_id="MUT_INEFFECTIVE_TEST",
            intent="Ineffective comment change",
            target_rel_path="pkg/mod.py",
            anchor="def add(a, b): return a + b",
            applied="# no-op\ndef add(a, b): return a + b",
            witness_test="dummy_test.py",
            expected_failure_pattern="assert False",
        )

        orig_run_single = runner.run_single_pytest
        try:
            runner.run_single_pytest = lambda spec: (0, "PASSED", 1.0)
            with pytest.raises(MutationNotKilledVeto, match="MUTATION_NOT_KILLED_VETO"):
                runner.verify_mutation_target(ineffective_target, raise_on_survived=True)
        finally:
            runner.run_single_pytest = orig_run_single
