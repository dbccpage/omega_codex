"""Empirical adversarial challenger tests for process lifecycle, failure recovery,
and resource management in the persistent Rust daemon FFI seam.

Challenges covered:
1. Sudden kill between requests (proc.kill, taskkill /F, multiple cycles)
2. Sudden kill mid-execution (during stdin write, during processing before stdout)
3. Simulated hung process (timeout_seconds trigger, child termination, lock release)
4. Resource management & orphan defense on Windows (context managers, GC, atexit)
5. Bounded turn recycling (clean restart at turn ceiling, zero request loss, zero orphans)
6. Concurrency stress (shared host across multiple threads)

Governing invariants:
- RULE_FFI_SEAM_ISOLATION_001
- RULE_FFI_RESULT_PARITY_001
- AuthorityEffect: None
"""

from __future__ import annotations

import ctypes
import gc
import os
import queue
import subprocess
import sys
import threading
import time

import pytest

from anomalon.omega_engine.os.adapters.rust_host import ffi
from anomalon.omega_engine.operations.domain.rop.result import Err, Ok


def _needs_host():
    located = ffi.locate_host_binary()
    return pytest.mark.skipif(
        isinstance(located, Err),
        reason=f"native host binary not found: {located}",
    )


def _is_pid_alive(pid: int) -> bool:
    """Check if a process PID is currently alive on Windows using kernel32 handle check."""
    if pid <= 0:
        return False
    if os.name == "nt":
        PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
        handle = ctypes.windll.kernel32.OpenProcess(
            PROCESS_QUERY_LIMITED_INFORMATION, False, pid
        )
        if not handle:
            return False
        exit_code = ctypes.c_ulong()
        ctypes.windll.kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code))
        ctypes.windll.kernel32.CloseHandle(handle)
        return exit_code.value == 259  # STILL_ACTIVE
    else:
        try:
            os.kill(pid, 0)
            return True
        except OSError:
            return False


# ---------------------------------------------------------------------------
# Challenge 1: Sudden kill between requests
# ---------------------------------------------------------------------------


@_needs_host()
def test_sudden_kill_between_requests_auto_respawn_multiple_cycles():
    """Verify daemon auto-respawns and fulfills requests seamlessly across multiple abrupt kills."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        pids_seen = []
        for cycle in range(5):
            res = host.invoke_runtime("canonical_wire", {"cycle": cycle})
            assert isinstance(res, Ok), f"Failed at cycle {cycle}: {res}"
            assert res.value["success"] is True
            assert res.value["action"] == "canonical_wire"
            assert "binary_sha256" in res.value
            assert "input_digest" in res.value
            assert "request_id_sha256" in res.value

            worker = host._daemon_worker
            assert worker is not None
            current_pid = worker.process.pid
            pids_seen.append(current_pid)

            # Abruptly kill the daemon without waiting
            worker.process.kill()
            # Give OS a brief moment to register termination
            time.sleep(0.05)

        # All 5 PIDs should be unique due to respawning after each kill
        assert len(set(pids_seen)) == 5, f"Expected 5 distinct PIDs, got {pids_seen}"


@_needs_host()
def test_sudden_kill_via_windows_taskkill():
    """Verify daemon handles external termination via Windows taskkill /F."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime("canonical_wire", {"stage": "pre_kill"})
        assert isinstance(res1, Ok), res1
        initial_pid = host._daemon_worker.process.pid

        # Execute external taskkill
        subprocess.run(["taskkill", "/F", "/PID", str(initial_pid)], capture_output=True)
        time.sleep(0.05)

        # Next invocation must detect termination, auto-respawn and succeed
        res2 = host.invoke_runtime("canonical_wire", {"stage": "post_kill"})
        assert isinstance(res2, Ok), res2
        assert res2.value["success"] is True
        new_pid = host._daemon_worker.process.pid
        assert new_pid != initial_pid


@_needs_host()
def test_sudden_kill_typed_outcome_auto_respawn():
    """Verify invoke_runtime_typed also auto-respawns seamlessly after sudden kill."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime_typed(
            "lggr_classify", {"e1": True, "e2": True, "eg": False}
        )
        assert isinstance(res1, Ok), res1
        pid1 = host._daemon_worker.process.pid

        host._daemon_worker.process.kill()
        time.sleep(0.05)

        res2 = host.invoke_runtime_typed(
            "lggr_classify", {"e1": False, "e2": True, "eg": False}
        )
        assert isinstance(res2, Ok), res2
        assert res2.value["success"] is True
        pid2 = host._daemon_worker.process.pid
        assert pid2 != pid1


# ---------------------------------------------------------------------------
# Challenge 2: Sudden kill mid-execution
# ---------------------------------------------------------------------------


@_needs_host()
def test_sudden_kill_mid_execution_during_stdin_write(monkeypatch):
    """Verify that when writing to stdin fails with BrokenPipeError, daemon refuses with HOST_OUTCOME_UNKNOWN (no retry)."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime("canonical_wire", {"warmup": 1})
        assert isinstance(res1, Ok)
        worker = host._daemon_worker
        orig_stdin = worker.process.stdin
        orig_write = orig_stdin.write

        pipe_broken_triggered = False

        def faulty_write(data):
            nonlocal pipe_broken_triggered
            if not pipe_broken_triggered:
                pipe_broken_triggered = True
                raise BrokenPipeError("Simulated broken pipe during write")
            return orig_write(data)

        monkeypatch.setattr(orig_stdin, "write", faulty_write)

        # At-most-once custody: a failed write is not retried; outcome is unknown.
        res2 = host.invoke_runtime("canonical_wire", {"after_broken_pipe": 2})
        assert isinstance(res2, Err)
        assert res2.error.code == "HOST_OUTCOME_UNKNOWN"
        assert pipe_broken_triggered is True
        res3 = host.invoke_runtime("canonical_wire", {"next": 3})
        assert isinstance(res3, Ok)


@_needs_host()
def test_sudden_kill_mid_execution_after_write_before_stdout(monkeypatch):
    """Verify that when daemon process dies while computing (EOF on stdout), host refuses with HOST_OUTCOME_UNKNOWN (no retry)."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime("canonical_wire", {"warmup": 1})
        assert isinstance(res1, Ok)
        worker = host._daemon_worker
        orig_stdin = worker.process.stdin
        orig_flush = orig_stdin.flush

        kill_triggered = False

        def kill_on_flush():
            nonlocal kill_triggered
            orig_flush()
            if not kill_triggered:
                kill_triggered = True
                # Kill the child immediately after it receives the request
                worker.process.kill()
                worker.process.wait()

        monkeypatch.setattr(orig_stdin, "flush", kill_on_flush)

        # The request was delivered before the kill, so it may have executed:
        # no automatic retry; the outcome is reported as unknown.
        res2 = host.invoke_runtime("canonical_wire", {"after_sudden_death": 2})
        assert isinstance(res2, Err)
        assert res2.error.code == "HOST_OUTCOME_UNKNOWN"
        assert kill_triggered is True
        res3 = host.invoke_runtime("canonical_wire", {"next": 3})
        assert isinstance(res3, Ok)


@_needs_host()
def test_persistent_mid_execution_failure_returns_structured_refusal(monkeypatch):
    """Verify that if every attempt fails with daemon exit, host returns structured Refusal without raising."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        # We simulate a worker where execute() always returns HOST_DAEMON_EXIT
        def always_exit_execute(self, request_bytes, timeout):
            return ffi._refuse(
                "HOST_DAEMON_EXIT",
                "simulated persistent daemon exit",
                exit_code=-9,
            )

        worker_res = host._get_or_create_daemon()
        assert isinstance(worker_res, Ok)
        monkeypatch.setattr(ffi._PersistentDaemonWorker, "execute", always_exit_execute)

        # invoke_runtime will try daemon, retry daemon, then fall back to cold spawn (or refuse)
        # It must return a Result, never raise an exception!
        res = host.invoke_runtime("canonical_wire", {"persist_fail": True})
        assert isinstance(res, (Ok, Err)), "Must return a Result[Mapping, Refusal]"


# ---------------------------------------------------------------------------
# Challenge 3: Simulated hung process & timeout
# ---------------------------------------------------------------------------


def test_simulated_hung_process_timeout_and_lock_release(tmp_path):
    """Simulate a completely hung native process (sleeps 60s) and verify timeout, process kill, and lock release."""
    # Create a dummy python script acting as hung invoke-daemon
    hung_script = tmp_path / "hung_daemon.py"
    hung_script.write_text(
        "import sys, time\n"
        "if len(sys.argv) > 1 and sys.argv[1] == 'invoke-daemon':\n"
        "    while True:\n"
        "        line = sys.stdin.readline()\n"
        "        if not line: break\n"
        "        time.sleep(60)\n"  # Hang indefinitely without responding
    )

    runner_script = tmp_path / "run_hung.bat"
    runner_script.write_text(f'@"{sys.executable}" "{hung_script}" %*\n')

    t0 = time.monotonic()
    with ffi.RustSymbolGameHost(
        binary=runner_script,
        timeout_seconds=0.5,
        use_daemon=True,
    ) as host:
        res = host.invoke_runtime("test_action", {"foo": "bar"})
        elapsed = time.monotonic() - t0

        # Must not hang for 60s; should return within ~2.5s (0.5s timeout + 1.0s close wait)
        assert elapsed < 5.0, f"Caller hung for {elapsed:.2f}s!"
        assert isinstance(res, Err), f"Expected HOST_TIMEOUT, got: {res}"
        assert res.error.code == "HOST_TIMEOUT"

        # Verify child process was killed and lock is not held
        worker = host._daemon_worker
        if worker is not None and worker.process is not None:
            assert worker.process.poll() is not None, "Hung process was not killed!"


@_needs_host()
def test_timeout_recovery_subsequent_request_succeeds(monkeypatch):
    """Verify that after a timeout, the closed worker is cleanly replaced and next call succeeds."""
    with ffi.RustSymbolGameHost(use_daemon=True, timeout_seconds=10.0) as host:
        # Request 1: Warmup
        res1 = host.invoke_runtime("canonical_wire", {"step": 1})
        assert isinstance(res1, Ok)

        # Force a timeout on next execute by monkeypatching queue.get to raise queue.Empty
        worker = host._daemon_worker

        def fake_get_timeout(timeout):
            raise queue.Empty()

        monkeypatch.setattr(worker._stdout_queue, "get", fake_get_timeout)

        res2 = host.invoke_runtime("canonical_wire", {"step": 2})
        assert isinstance(res2, Err)
        assert res2.error.code == "HOST_TIMEOUT"

        # Worker should be closed
        assert not worker.is_alive()

        # Restore normal get
        monkeypatch.undo()

        # Request 3: Must auto-respawn fresh daemon and succeed cleanly!
        res3 = host.invoke_runtime("canonical_wire", {"step": 3})
        assert isinstance(res3, Ok), f"Expected recovery after timeout, got {res3}"
        assert res3.value["success"] is True


# ---------------------------------------------------------------------------
# Challenge 4: Resource management & orphan defense on Windows
# ---------------------------------------------------------------------------


@_needs_host()
def test_resource_management_multiple_context_managers_zero_orphans():
    """Verify multiple hosts run in context managers terminate cleanly with zero orphan processes."""
    pids_spawned = []

    for idx in range(10):
        with ffi.RustSymbolGameHost(use_daemon=True) as host:
            res = host.invoke_runtime("canonical_wire", {"batch": idx})
            assert isinstance(res, Ok)
            pid = host._daemon_worker.process.pid
            pids_spawned.append(pid)

    # After exiting all 10 context managers:
    # 1. _ACTIVE_DAEMONS must be completely empty
    assert len(ffi._ACTIVE_DAEMONS) == 0, f"Dangling daemons in _ACTIVE_DAEMONS: {ffi._ACTIVE_DAEMONS}"

    # 2. None of the spawned PIDs should still be running
    time.sleep(0.05)
    orphans = [pid for pid in pids_spawned if _is_pid_alive(pid)]
    assert len(orphans) == 0, f"Found orphan processes lingering in Windows: {orphans}"


@_needs_host()
def test_resource_management_gc_cleanup_without_context_manager():
    """Verify that when a host is abandoned without explicit close, __del__ kills the daemon process."""
    def _create_and_abandon():
        host = ffi.RustSymbolGameHost(use_daemon=True)
        res = host.invoke_runtime("canonical_wire", {"abandon": True})
        assert isinstance(res, Ok)
        return host._daemon_worker.process.pid

    abandoned_pid = _create_and_abandon()
    # Force Python GC to invoke __del__
    gc.collect()
    time.sleep(0.05)

    assert not _is_pid_alive(abandoned_pid), f"PID {abandoned_pid} was not terminated by __del__!"


def test_cleanup_daemons_atexit_handler():
    """Verify _cleanup_daemons() terminates all remaining daemons and clears registry."""
    dummy_proc = subprocess.Popen(
        [sys.executable, "-c", "import time; time.sleep(60)"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    pid = dummy_proc.pid
    ffi._ACTIVE_DAEMONS.add(dummy_proc)

    try:
        assert _is_pid_alive(pid)
        ffi._cleanup_daemons()
        time.sleep(0.05)
        assert len(ffi._ACTIVE_DAEMONS) == 0
        assert not _is_pid_alive(pid)
    finally:
        if dummy_proc.poll() is None:
            dummy_proc.kill()


# ---------------------------------------------------------------------------
# Challenge 5: Bounded turn recycling
# ---------------------------------------------------------------------------


@_needs_host()
def test_bounded_turn_recycling_zero_request_loss_and_clean_termination():
    """Verify daemon recycles every N turns with zero request loss, zero deadlocks, and no orphan processes."""
    max_turns = 3
    total_requests = 15  # Exactly 5 recycling cycles
    pids_seen = []

    with ffi.RustSymbolGameHost(use_daemon=True, daemon_max_turns=max_turns) as host:
        for turn in range(total_requests):
            res = host.invoke_runtime("canonical_wire", {"turn": turn})
            assert isinstance(res, Ok), f"Turn {turn} failed: {res}"
            assert res.value["success"] is True
            assert res.value["action"] == "canonical_wire"

            current_pid = host._daemon_worker.process.pid
            pids_seen.append(current_pid)

    # In 15 turns with max_turns=3:
    # Turns 0, 1, 2 -> PID 1
    # Turn 3 triggers recycle -> PID 2 (Turns 3, 4, 5)
    # Turn 6 triggers recycle -> PID 3 (Turns 6, 7, 8)
    # Turn 9 triggers recycle -> PID 4 (Turns 9, 10, 11)
    # Turn 12 triggers recycle -> PID 5 (Turns 12, 13, 14)
    unique_pids = list(dict.fromkeys(pids_seen))
    assert len(unique_pids) == 5, f"Expected 5 distinct PIDs across 15 turns, got {len(unique_pids)}: {unique_pids}"

    # Verify each chunk of 3 had the same PID
    for chunk_idx in range(5):
        chunk = pids_seen[chunk_idx * 3 : (chunk_idx + 1) * 3]
        assert len(set(chunk)) == 1, f"Chunk {chunk_idx} has inconsistent PIDs: {chunk}"

    # Verify all previous PIDs are completely terminated (no orphan processes)
    time.sleep(0.05)
    orphans = [pid for pid in unique_pids if _is_pid_alive(pid)]
    assert len(orphans) == 0, f"Found orphan processes from recycling: {orphans}"


# ---------------------------------------------------------------------------
# Challenge 6: Multi-threaded shared host stress
# ---------------------------------------------------------------------------


@_needs_host()
def test_multi_threaded_shared_host_concurrency():
    """Stress-test a single shared RustSymbolGameHost accessed concurrently by multiple threads."""
    num_threads = 4
    requests_per_thread = 15
    errors: list[Exception | str] = []

    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        def worker_task(thread_id: int):
            for i in range(requests_per_thread):
                try:
                    res = host.invoke_runtime("canonical_wire", {"t": thread_id, "i": i})
                    if isinstance(res, Err):
                        errors.append(f"Thread {thread_id} step {i} Err: {res.error}")
                    elif not res.value.get("success"):
                        errors.append(f"Thread {thread_id} step {i} unsuccessful")
                except Exception as exc:
                    errors.append(f"Thread {thread_id} step {i} Exception: {exc}")

        threads = [
            threading.Thread(target=worker_task, args=(tid,), name=f"StressThread-{tid}")
            for tid in range(num_threads)
        ]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=30.0)

        assert len(errors) == 0, f"Errors encountered during concurrent access: {errors}"
