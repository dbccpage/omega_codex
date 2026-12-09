"""Real OS process-tree controls for the existing bounded catalog runner."""

from __future__ import annotations

import ctypes
import os
import subprocess
import sys
import time
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.domain import cicd as protocol
from anomalon.omega_engine.operations.domain.cicd.fields import _validate_detail
from anomalon.omega_engine.operations.infrastructure.cicd import local_ci_execution as execution
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import build_gate_result


def test_bounded_process_preserves_output_and_nonzero(tmp_path):
    result = execution._run_bounded_process(
        [
            sys.executable,
            "-c",
            "import sys; print('out'); print('err', file=sys.stderr); sys.exit(7)",
        ],
        cwd=tmp_path,
        timeout=10,
    )
    assert result.returncode == 7
    assert result.stdout.strip() == b"out"
    assert result.stderr.strip() == b"err"


@pytest.mark.skipif(os.name != "nt", reason="Windows unsigned DWORD exit status")
@pytest.mark.parametrize("code", [0, 0xC0000005, 0xFFFFFFFF])
def test_windows_supervisor_preserves_full_exit_status(tmp_path, code):
    signed_code = code if code < 0x80000000 else code - 0x100000000
    command = [sys.executable, "-c", f"import sys; sys.exit({signed_code})"]
    direct = subprocess.run(command, check=False, capture_output=True, timeout=5)
    contained = execution._run_bounded_process(command, cwd=tmp_path, timeout=5)
    assert direct.returncode == code
    assert contained.returncode == direct.returncode


def test_failure_detail_retains_diagnostics_with_existing_canonical_bound():
    result = subprocess.CompletedProcess(
        ["gate"], 7, b"out\x00\xff\n" * 2000, "e\u0301\x1b\n".encode() * 2000
    )
    detail = execution._process_detail(result)
    assert _validate_detail(detail) == detail
    assert "code 7" in detail and "stderr=" in detail and "stdout=" in detail
    assert "\\x1b" in detail and "\\x00" in detail
    assert len(detail) < 4096


def test_failure_detail_truncation_at_space_remains_canonical():
    output = b"a" * 1798 + b" " + b"b" * 100
    assert ascii(output.decode())[1799] == " "
    detail = execution._process_detail(subprocess.CompletedProcess(["gate"], 7, output, output))
    assert _validate_detail(detail) == detail


def test_failed_catalog_retains_measured_diagnostic_before_receipt_refusal(
    tmp_path, monkeypatch, capsys
):
    manifest = protocol.CanonicalCandidateManifestV1(
        base_oid="1" * 40, head_oid="2" * 40, entries=()
    )
    failed_id = protocol.active_gate_specs()[0].gate_id

    def measured(repository, *, gate, manifest, **kwargs):
        failed = gate.gate_id == failed_id
        return build_gate_result(
            gate,
            manifest,
            status=protocol.GateStatus.FAIL if failed else protocol.GateStatus.PASS,
            exit_code=7 if failed else 0,
            duration_ms=1,
            detail="measured failure" if failed else "measured pass",
        )

    monkeypatch.setattr(execution, "_run_active_gate", measured)
    monkeypatch.setattr(
        execution, "_resolve_trusted_host_executable", lambda *a, **k: sys.executable
    )
    results = execution._execute_gate_catalog(SimpleNamespace(root=tmp_path), manifest=manifest)
    assert len(results) == len(protocol.active_gate_specs())
    assert results[0].status is protocol.GateStatus.FAIL
    assert all(result.status is protocol.GateStatus.PASS for result in results[1:])
    captured = capsys.readouterr()
    assert failed_id in captured.err and "measured failure" in captured.err
    assert "measured pass" not in captured.err
    assert "OMEGA_LOCAL_CI_RESULTS_SHA256=" not in captured.out


def _windows_process_running(pid: int) -> bool:
    from ctypes import wintypes

    api = ctypes.WinDLL("kernel32", use_last_error=True)
    api.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    api.OpenProcess.restype = wintypes.HANDLE
    api.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
    api.WaitForSingleObject.restype = wintypes.DWORD
    api.CloseHandle.argtypes = [wintypes.HANDLE]
    handle = api.OpenProcess(0x100000, False, pid)  # SYNCHRONIZE
    if not handle:
        assert ctypes.get_last_error() == 87  # process no longer exists
        return False
    try:
        return api.WaitForSingleObject(handle, 0) == 258  # WAIT_TIMEOUT
    finally:
        api.CloseHandle(handle)


@pytest.mark.skipif(os.name != "nt", reason="Windows Job Object lifetime contract")
@pytest.mark.parametrize("mode", ["timeout", "success", "failure"])
@pytest.mark.parametrize("inherit_output", [False, True], ids=["detached-pipes", "inherited-pipes"])
def test_windows_job_reaps_grandchild_even_after_parent_exit(tmp_path, mode, inherit_output):
    marker = tmp_path / "grandchild.pid"
    child_marker = tmp_path / "child.pid"
    grandchild = (
        "import os,pathlib,time; "
        f"pathlib.Path({str(marker)!r}).write_text(str(os.getpid())); time.sleep(10)"
    )
    child = (
        "import subprocess,sys,time; "
        f"subprocess.Popen([sys.executable, '-c', {grandchild!r}], "
        "stdin=subprocess.DEVNULL, "
        + ("" if inherit_output else "stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL")
        + "); "
        "time.sleep(10)"
    )
    parent = (
        "import pathlib,subprocess,sys,time\n"
        f"child=subprocess.Popen([sys.executable, '-c', {child!r}], "
        "stdin=subprocess.DEVNULL, "
        + ("" if inherit_output else "stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL")
        + ")\n"
        f"pathlib.Path({str(child_marker)!r}).write_text(str(child.pid))\n"
        f"marker=pathlib.Path({str(marker)!r})\n"
        "deadline=time.monotonic()+5\n"
        "while not marker.exists() and time.monotonic()<deadline: time.sleep(.01)\n"
        "if not marker.exists(): raise SystemExit(99)\n"
        "print(child.pid, flush=True)\n"
        + (
            "time.sleep(10)\n"
            if mode == "timeout"
            else f"raise SystemExit({7 if mode == 'failure' else 0})\n"
        )
    )
    start = time.monotonic()
    if mode == "timeout":
        with pytest.raises(subprocess.TimeoutExpired):
            execution._run_bounded_process([sys.executable, "-c", parent], cwd=tmp_path, timeout=2)
    else:
        result = execution._run_bounded_process(
            [sys.executable, "-c", parent], cwd=tmp_path, timeout=5
        )
        assert result.returncode == (7 if mode == "failure" else 0)
        assert int(result.stdout.strip()) == int(child_marker.read_text())
    assert time.monotonic() - start < 6
    if mode != "timeout":
        assert time.monotonic() - start < 3
    grandchild_pid = int(marker.read_text())
    child_pid = int(child_marker.read_text())
    deadline = time.monotonic() + 2
    while _windows_process_running(grandchild_pid) and time.monotonic() < deadline:
        time.sleep(0.01)
    assert not _windows_process_running(grandchild_pid)
    assert not _windows_process_running(child_pid)


@pytest.mark.skipif(os.name != "nt", reason="Windows assignment must precede dispatch")
def test_job_assignment_failure_never_executes_target(tmp_path, monkeypatch):
    marker = tmp_path / "must-not-exist"

    def refuse(self, process):
        raise OSError("assignment refused")

    monkeypatch.setattr(execution._WindowsGateJob, "assign", refuse)
    with pytest.raises(OSError, match="assignment refused"):
        execution._run_bounded_process(
            [sys.executable, "-c", f"open({str(marker)!r}, 'w').close()"],
            cwd=tmp_path,
            timeout=5,
        )
    assert not marker.exists()


@pytest.mark.skipif(os.name == "nt", reason="POSIX session/process-group contract")
@pytest.mark.parametrize("mode", ["timeout", "success", "failure"])
def test_posix_descendants_cannot_write_delayed_heartbeat(tmp_path, mode):
    ready = tmp_path / "ready"
    heartbeat = tmp_path / "must-not-appear"
    grandchild = (
        "import pathlib,time; "
        f"pathlib.Path({str(ready)!r}).touch(); time.sleep(4); "
        f"pathlib.Path({str(heartbeat)!r}).touch()"
    )
    child = (
        "import subprocess,sys,time; "
        f"subprocess.Popen([sys.executable,'-c',{grandchild!r}]); time.sleep(10)"
    )
    parent = (
        "import pathlib,subprocess,sys,time\n"
        f"subprocess.Popen([sys.executable,'-c',{child!r}])\n"
        f"ready=pathlib.Path({str(ready)!r})\n"
        "deadline=time.monotonic()+5\n"
        "while not ready.exists() and time.monotonic()<deadline: time.sleep(.01)\n"
        "if not ready.exists(): raise SystemExit(99)\n"
        + (
            "time.sleep(10)\n"
            if mode == "timeout"
            else f"raise SystemExit({7 if mode == 'failure' else 0})\n"
        )
    )
    if mode == "timeout":
        with pytest.raises(subprocess.TimeoutExpired):
            execution._run_bounded_process([sys.executable, "-c", parent], cwd=tmp_path, timeout=2)
    else:
        result = execution._run_bounded_process(
            [sys.executable, "-c", parent], cwd=tmp_path, timeout=3
        )
        assert result.returncode == (7 if mode == "failure" else 0)
    assert ready.exists()
    time.sleep(4.1)
    assert not heartbeat.exists()
