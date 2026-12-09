"""Native-host build ingress must refuse an unavailable disk budget."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import host_tools

MIN_FREE = 5 * 1024**3


@pytest.fixture
def build_environment(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    repository = tmp_path / "repository"
    manifest = repository / "omega_engine/crates_rs/Cargo.toml"
    manifest.parent.mkdir(parents=True)
    manifest.write_text("[workspace]\n", encoding="utf-8")
    target = tmp_path / "shared-target"
    cargo = tmp_path / "cargo.exe"

    class Calls(list):
        def __repr__(self):
            return f"<{len(self)} host invocations; captured environment omitted>"

    calls = Calls()
    monkeypatch.setattr(host_tools, "resolve_cargo_executable", lambda root: cargo)
    monkeypatch.setattr(host_tools, "shared_cargo_target_dir", lambda: target)

    class Build:
        pid = 123
        returncode = 0
        waits = 0
        stopped = False
        outcomes = []

        def wait(self, timeout):
            self.waits += 1
            if self.outcomes:
                outcome = self.outcomes.pop(0)
                if isinstance(outcome, BaseException):
                    raise outcome
            return self.returncode

    build = Build()

    def popen(command, *, cwd, env, stdin, creationflags, start_new_session):
        calls.append((command, cwd, env, stdin, creationflags, start_new_session))
        binary = (
            target
            / "debug"
            / ("omega_symbol_game.exe" if host_tools.os.name == "nt" else "omega_symbol_game")
        )
        binary.parent.mkdir(parents=True, exist_ok=True)
        binary.write_bytes(b"test binary; never executed")
        return build

    def stop(process):
        assert process is build
        process.stopped = True

    monkeypatch.setattr(host_tools.subprocess, "Popen", popen)
    monkeypatch.setattr(host_tools, "_stop_owned_build", stop)
    return repository, target, calls, build


@pytest.mark.parametrize("free", [0, MIN_FREE - 1])
def test_insufficient_disk_never_starts_cargo(build_environment, monkeypatch, capsys, free):
    repository, _, calls, _ = build_environment
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=free))
    assert host_tools.ensure_symbol_game_host(repository) is None
    assert calls == []
    assert "BUILD_DISK_BUDGET_REFUSED" in capsys.readouterr().err


def test_unobservable_disk_budget_never_starts_cargo(build_environment, monkeypatch, capsys):
    repository, _, calls, _ = build_environment

    def unavailable(path):
        raise OSError("planted unavailable volume")

    monkeypatch.setattr(shutil, "disk_usage", unavailable)
    assert host_tools.ensure_symbol_game_host(repository) is None
    assert calls == []
    assert "BUILD_DISK_BUDGET_REFUSED" in capsys.readouterr().err


def test_minimum_budget_preserves_bounded_native_build(build_environment, monkeypatch):
    repository, target, calls, build = build_environment
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=MIN_FREE))
    monkeypatch.setenv("CARGO_BUILD_JOBS", "999")
    binary = host_tools.ensure_symbol_game_host(repository)
    assert binary is not None and binary.parent == target / "debug"
    assert len(calls) == 1
    command, cwd, environment, stdin, creationflags, new_session = calls[0]
    assert command[1:] == [
        "build",
        "-j",
        "2",
        "--manifest-path",
        str(repository / "omega_engine/crates_rs/Cargo.toml"),
        "-p",
        "omega_symbol_game",
        "--bin",
        "omega_symbol_game",
    ]
    assert cwd == repository and stdin == subprocess.DEVNULL
    assert creationflags == (
        subprocess.CREATE_NEW_PROCESS_GROUP if host_tools.os.name == "nt" else 0
    )
    assert new_session is False
    assert not build.stopped
    assert environment["CARGO_TARGET_DIR"] == str(target)


def test_failed_build_does_not_admit_a_stale_binary(build_environment, monkeypatch):
    repository, target, _, build = build_environment
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=MIN_FREE))
    stale = (
        target
        / "debug"
        / ("omega_symbol_game.exe" if host_tools.os.name == "nt" else "omega_symbol_game")
    )
    stale.parent.mkdir(parents=True)
    stale.write_bytes(b"stale; never executed")
    build.returncode = 1
    assert host_tools.ensure_symbol_game_host(repository) is None


def test_budget_loss_before_admission_refuses_completed_host(
    build_environment, monkeypatch, capsys
):
    repository, _, calls, _ = build_environment
    readings = iter((MIN_FREE + 1, MIN_FREE - 1))
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=next(readings)))
    assert host_tools.ensure_symbol_game_host(repository) is None
    assert len(calls) == 1
    assert "BUILD_DISK_BUDGET_REFUSED" in capsys.readouterr().err


def test_build_footprint_does_not_inherit_debug_or_incremental_settings(
    build_environment, monkeypatch
):
    repository, _, calls, _ = build_environment
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=MIN_FREE))
    monkeypatch.setenv("CARGO_INCREMENTAL", "1")
    monkeypatch.setenv("CARGO_PROFILE_DEV_DEBUG", "2")
    assert host_tools.ensure_symbol_game_host(repository) is not None
    environment = calls[0][2]
    assert environment["CARGO_INCREMENTAL"] == "0"
    assert environment["CARGO_PROFILE_DEV_DEBUG"] == "0"


@pytest.mark.parametrize("during_build", [False, True])
@pytest.mark.parametrize("unobservable", [False, True])
def test_resource_loss_refuses_and_stops_only_live_build(
    build_environment,
    monkeypatch,
    capsys,
    during_build,
    unobservable,
):
    repository, _, calls, build = build_environment
    reads = 0

    def disk_usage(path):
        nonlocal reads
        reads += 1
        if reads == 1:
            return SimpleNamespace(free=MIN_FREE)
        if unobservable:
            raise OSError("lost volume")
        return SimpleNamespace(free=MIN_FREE - 1)

    monkeypatch.setattr(shutil, "disk_usage", disk_usage)
    if during_build:
        build.outcomes = [subprocess.TimeoutExpired("cargo", 0.5)]
    assert host_tools.ensure_symbol_game_host(repository) is None
    assert len(calls) == 1
    assert build.stopped == during_build
    assert "BUILD_DISK_BUDGET_REFUSED" in capsys.readouterr().err


def test_interruption_stops_owned_build_and_propagates(build_environment, monkeypatch):
    repository, _, _, build = build_environment
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=MIN_FREE))
    build.outcomes = [KeyboardInterrupt()]
    with pytest.raises(KeyboardInterrupt):
        host_tools.ensure_symbol_game_host(repository)
    assert build.stopped


def test_spawn_failure_does_not_attempt_phantom_cleanup(build_environment, monkeypatch):
    repository, _, _, build = build_environment
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=MIN_FREE))

    def unavailable(*args, **kwargs):
        raise OSError("Cargo spawn refused")

    monkeypatch.setattr(host_tools.subprocess, "Popen", unavailable)
    with pytest.raises(OSError, match="Cargo spawn refused"):
        host_tools.ensure_symbol_game_host(repository)
    assert not build.stopped


@pytest.mark.skipif(host_tools.os.name != "nt", reason="Windows taskkill contract")
@pytest.mark.parametrize("failure", ["already_exited", "timeout", "unavailable"])
def test_cleanup_failure_is_explicit_and_reaps_leader(monkeypatch, capsys, failure):
    class OwnedBuild:
        pid = 987654
        returncode = 0 if failure == "already_exited" else None
        killed = False
        reaped = False

        def poll(self):
            return self.returncode

        def kill(self):
            self.killed = True
            self.returncode = 1

        def wait(self, timeout):
            assert timeout == 10
            self.reaped = True
            return self.returncode

    def taskkill(command, **kwargs):
        assert Path(command[0]).is_absolute()
        assert Path(command[0]).name == "taskkill.exe"
        assert command[1:] == ["/PID", "987654", "/T", "/F"]
        assert kwargs == dict(
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=10,
            check=False,
        )
        if failure == "timeout":
            raise subprocess.TimeoutExpired(command, 10)
        if failure == "unavailable":
            raise OSError("taskkill unavailable")
        return subprocess.CompletedProcess(command, 1)

    process = OwnedBuild()
    monkeypatch.setattr(host_tools.subprocess, "run", taskkill)
    host_tools._stop_owned_build(process)
    assert process.reaped
    assert process.killed == (failure != "already_exited")
    assert "BUILD_CLEANUP_REFUSED" in capsys.readouterr().err


def test_posix_build_preserves_outer_process_group(build_environment, monkeypatch):
    repository, _, calls, _ = build_environment
    monkeypatch.setattr(host_tools, "_WINDOWS_PROCESS_CONTROL", False)
    monkeypatch.setattr(shutil, "disk_usage", lambda path: SimpleNamespace(free=MIN_FREE))
    assert host_tools.ensure_symbol_game_host(repository) is not None
    assert calls[0][4:] == (0, False)


@pytest.mark.parametrize("behavior", ["already_exited", "cooperative", "unresponsive"])
def test_posix_abort_never_signals_inherited_group(monkeypatch, capsys, behavior):
    class OwnedBuild:
        returncode = 0 if behavior == "already_exited" else None
        signals = []
        killed = False
        reaped = False

        def poll(self):
            return self.returncode

        def send_signal(self, value):
            assert value == host_tools.signal.SIGINT
            self.signals.append(value)
            if behavior == "cooperative":
                self.returncode = 0

        def kill(self):
            self.killed = True
            self.returncode = -9

        def wait(self, timeout):
            if timeout == 2 and self.returncode is None:
                raise subprocess.TimeoutExpired("owned Cargo", timeout)
            assert timeout in (2, 10)
            self.reaped = True
            return self.returncode

    def forbidden_group_signal(*args):
        raise AssertionError("must never signal inherited process group")

    monkeypatch.setattr(host_tools, "_WINDOWS_PROCESS_CONTROL", False)
    monkeypatch.setattr(host_tools.os, "killpg", forbidden_group_signal, raising=False)
    process = OwnedBuild()
    host_tools._stop_owned_build(process)
    assert process.reaped
    assert len(process.signals) == (behavior != "already_exited")
    assert process.killed == (behavior == "unresponsive")
    assert "POSIX descendants unverified" in capsys.readouterr().err
