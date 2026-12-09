"""Exercise host build ingress with real owned processes and a tiny Rust host."""

from __future__ import annotations

import ctypes
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import host_tools


def _repository(tmp_path: Path) -> Path:
    repository = tmp_path / "repository"
    manifest = repository / "omega_engine/crates_rs/Cargo.toml"
    manifest.parent.mkdir(parents=True)
    manifest.write_bytes(b"[workspace]\n")
    return repository


@pytest.mark.skipif(os.name != "nt", reason="Windows process handle observation")
def test_disk_loss_terminates_actual_owned_parent_and_child(tmp_path, monkeypatch):
    repository = _repository(tmp_path)
    target = tmp_path / "target"
    ready = tmp_path / "child.pid"
    script = tmp_path / "owned_build.py"
    script.write_bytes(
        b"import pathlib, subprocess, sys, time\n"
        b"child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(120)'])\n"
        b"pathlib.Path(sys.argv[1]).write_text(str(child.pid), encoding='ascii')\n"
        b"time.sleep(120)\n"
    )
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.OpenProcess.argtypes = [ctypes.c_ulong, ctypes.c_int, ctypes.c_ulong]
    kernel.OpenProcess.restype = ctypes.c_void_p
    kernel.WaitForSingleObject.argtypes = [ctypes.c_void_p, ctypes.c_ulong]
    kernel.WaitForSingleObject.restype = ctypes.c_ulong
    kernel.TerminateProcess.argtypes = [ctypes.c_void_p, ctypes.c_uint]
    kernel.CloseHandle.argtypes = [ctypes.c_void_p]
    original_popen = subprocess.Popen
    processes = []
    handles = []
    reads = 0

    def launch(command, **kwargs):
        if command[0] == sys.executable:
            process = original_popen([sys.executable, str(script), str(ready)], **kwargs)
            processes.append(process)
            return process
        return original_popen(command, **kwargs)

    def disk_usage(path):
        nonlocal reads
        reads += 1
        if reads == 1:
            return SimpleNamespace(free=host_tools._MIN_BUILD_FREE_BYTES)
        deadline = time.monotonic() + 10
        while not ready.is_file() and time.monotonic() < deadline:
            time.sleep(0.02)
        assert ready.is_file(), "owned build did not announce its child"
        child_pid = int(ready.read_bytes())
        handle = kernel.OpenProcess(0x00100001, False, child_pid)
        assert handle, ctypes.get_last_error()
        handles.append(handle)
        return SimpleNamespace(free=host_tools._MIN_BUILD_FREE_BYTES - 1)

    monkeypatch.setattr(host_tools, "resolve_cargo_executable", lambda root: Path(sys.executable))
    monkeypatch.setattr(host_tools, "shared_cargo_target_dir", lambda: target)
    monkeypatch.setattr(host_tools.subprocess, "Popen", launch)
    monkeypatch.setattr(host_tools.shutil, "disk_usage", disk_usage)
    try:
        assert host_tools.ensure_symbol_game_host(repository) is None
        assert len(processes) == 1 and processes[0].poll() is not None
        assert len(handles) == 1
        assert kernel.WaitForSingleObject(handles[0], 10_000) == 0
    finally:
        for process in processes:
            if process.poll() is None:
                host_tools._stop_owned_build(process)
        for handle in handles:
            if kernel.WaitForSingleObject(handle, 0) != 0:
                kernel.TerminateProcess(handle, 1)
                kernel.WaitForSingleObject(handle, 10_000)
            kernel.CloseHandle(handle)


def test_actual_tiny_cargo_host_preserves_debug_assertions(tmp_path, monkeypatch):
    repository = _repository(tmp_path)
    cargo = host_tools.resolve_cargo_executable(repository)
    if cargo is None:
        pytest.skip("trusted Cargo installation unavailable")
    target = tmp_path / "target"
    assert shutil.disk_usage(tmp_path).free >= host_tools._MIN_BUILD_FREE_BYTES + 64 * 1024**2
    crate = repository / "omega_engine/crates_rs"
    (crate / "Cargo.toml").write_bytes(
        b'[package]\nname = "omega_symbol_game"\nversion = "0.0.0"\nedition = "2021"\n'
    )
    (crate / "src").mkdir()
    (crate / "src/main.rs").write_bytes(
        b'fn main() { println!("{}:{}:{}", env!("CARGO_INCREMENTAL"), '
        b'env!("CARGO_PROFILE_DEV_DEBUG"), cfg!(debug_assertions)); }\n'
    )
    monkeypatch.setattr(host_tools, "shared_cargo_target_dir", lambda: target)
    monkeypatch.setenv("CARGO_INCREMENTAL", "1")
    monkeypatch.setenv("CARGO_PROFILE_DEV_DEBUG", "2")
    binary = host_tools.ensure_symbol_game_host(repository)
    assert binary == target / "debug" / (
        "omega_symbol_game.exe" if os.name == "nt" else "omega_symbol_game"
    )
    assert (
        subprocess.run([str(binary)], check=True, capture_output=True, timeout=10).stdout.strip()
        == b"0:0:true"
    )
    assert not (target / "debug/incremental").exists() or not any(
        (target / "debug/incremental").iterdir()
    )
