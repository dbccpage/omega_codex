"""The cargo impact gate must run when local CI has removed PATH."""

from __future__ import annotations

import os
from pathlib import Path
from types import SimpleNamespace

from anomalon.omega_engine.operations.use_cases.cicd import cargo_impacted_crate_tests as gate


def test_resolve_cargo_uses_cargo_home_when_path_is_empty(
    monkeypatch, tmp_path: Path
) -> None:
    fake_repo = tmp_path / "repo"
    fake_repo.mkdir()
    monkeypatch.setattr(gate, "REPO_ROOT", fake_repo)
    cargo_home = tmp_path / "cargo-home"
    binary = cargo_home / "bin" / "cargo.exe"
    binary.parent.mkdir(parents=True)
    binary.write_bytes(b"MZ")
    monkeypatch.setenv("CARGO_HOME", str(cargo_home))
    monkeypatch.delenv("PATH", raising=False)
    monkeypatch.delenv("USERPROFILE", raising=False)

    resolved = gate.resolve_cargo_executable()

    assert resolved == binary.resolve()


def test_run_cargo_tests_spawns_the_absolute_proxy_with_a_toolchain_path(
    monkeypatch, tmp_path: Path
) -> None:
    fake_repo = tmp_path / "repo"
    fake_repo.mkdir()
    monkeypatch.setattr(gate, "REPO_ROOT", fake_repo)
    cargo_home = tmp_path / "cargo-home"
    binary = cargo_home / "bin" / "cargo.exe"
    binary.parent.mkdir(parents=True)
    binary.write_bytes(b"MZ")
    monkeypatch.setenv("CARGO_HOME", str(cargo_home))
    monkeypatch.setenv("SYSTEMROOT", str(tmp_path / "Windows"))
    monkeypatch.delenv("PATH", raising=False)
    seen: dict[str, object] = {}

    def fake_run(cmd, **kwargs):
        seen["cmd"] = cmd
        seen["env"] = kwargs.get("env")
        return SimpleNamespace(returncode=0)

    monkeypatch.setattr(gate.subprocess, "run", fake_run)

    code = gate.run_cargo_tests(tmp_path / "Cargo.toml", ["omega_measurement"])

    assert code == 0
    assert seen["cmd"][0] == str(binary.resolve())
    assert seen["cmd"][1:4] == ["test", "--locked", "--offline"]
    environment = seen["env"]
    assert isinstance(environment, dict)
    assert environment["PATH"].split(os.pathsep)[0] == str(binary.parent.resolve())
    assert Path(environment["CARGO_TARGET_DIR"]).name == "omega-local-ci-cargo-v1"
    assert environment["CARGO_PROFILE_TEST_DEBUG"] == "0"
    assert environment["CARGO_INCREMENTAL"] == "0"


def test_impact_discovery_uses_manifest_package_names(tmp_path):
    manifest = tmp_path / "Cargo.toml"
    manifest.write_text('[workspace]\nmembers = ["omega_linear_algebra"]\n', encoding="utf-8")
    member = tmp_path / "omega_linear_algebra"
    member.mkdir()
    (member / "Cargo.toml").write_text(
        '[package]\nname = "linear_algebra"\nversion = "0.1.0"\n', encoding="utf-8"
    )
    crates = gate.discover_crates_in_workspace(manifest)
    assert crates == {"linear_algebra": "omega_engine/crates_rs/omega_linear_algebra"}
    assert gate.find_impacted_crates(
        ["omega_engine/crates_rs/omega_linear_algebra/src/lib.rs"], crates
    ) == ["linear_algebra"]


def test_changed_paths_invoke_the_trusted_git_executable(
    monkeypatch, tmp_path: Path
) -> None:
    fake_repo = tmp_path / "repo"
    fake_repo.mkdir()
    monkeypatch.setattr(gate, "REPO_ROOT", fake_repo)
    git = tmp_path / "git.exe"
    git.write_bytes(b"MZ")
    monkeypatch.setenv("OMEGA_TRUSTED_GIT", str(git))
    monkeypatch.delenv("PATH", raising=False)
    seen: list[list[str]] = []

    def fake_run(cmd, **kwargs):
        seen.append(list(cmd))
        return SimpleNamespace(returncode=0, stdout="omega_engine/crates_rs/demo.rs\n")

    monkeypatch.setattr(gate.subprocess, "run", fake_run)

    paths = gate.get_changed_paths(base="aaa", head="bbb")

    assert seen[0][0] == str(Path(os.path.abspath(git)))
    assert paths == ["omega_engine/crates_rs/demo.rs"]


def test_missing_cargo_refuses_without_raising(monkeypatch, tmp_path: Path) -> None:
    fake_repo = tmp_path / "repo"
    fake_repo.mkdir()
    monkeypatch.setattr(gate, "REPO_ROOT", fake_repo)
    monkeypatch.setenv("CARGO_HOME", str(tmp_path / "absent"))
    monkeypatch.delenv("USERPROFILE", raising=False)
    monkeypatch.delenv("HOMEDRIVE", raising=False)
    monkeypatch.delenv("HOMEPATH", raising=False)
    monkeypatch.delenv("PATH", raising=False)

    assert gate.run_cargo_tests(tmp_path / "Cargo.toml", ["omega_measurement"]) == 127
