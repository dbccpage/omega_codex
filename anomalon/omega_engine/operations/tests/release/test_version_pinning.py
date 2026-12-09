"""Unit and pinning tests for release train versions across manifests and hosts.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.release.errors import VersionPinError
from anomalon.omega_engine.operations.domain.release.version import (
    HOST_DIRS,
    REPO_ROOT,
    assert_version_pinning,
    get_cargo_workspace_version,
    get_pyproject_version,
    get_train_version,
    pep440_to_semver,
    semver_to_pep440,
)


def _text(path: Path) -> str | None:
    if not path.is_file():
        return None
    return path.read_text(encoding="utf-8")


def _pin(root: Path) -> None:
    host_texts = {host: _text(root / host / "VERSION") for host in HOST_DIRS}
    assert_version_pinning(
        _text(root / ".agents" / "VERSION"),
        host_texts,
        (root / "omega_engine" / "crates_rs" / "Cargo.toml").read_text(encoding="utf-8"),
        (root / "pyproject.toml").read_text(encoding="utf-8"),
    )


def test_semver_and_pep440_roundtrip() -> None:
    """Verifies bidirectional mapping between SemVer and PEP 440."""
    assert semver_to_pep440("1.0.0-rc.1") == "1.0.0rc1"
    assert pep440_to_semver("1.0.0rc1") == "1.0.0-rc.1"

    assert semver_to_pep440("0.0.0-a00") == "0.0.0a0"
    assert pep440_to_semver("0.0.0a0") == "0.0.0-a00"

    assert semver_to_pep440("0.1.0") == "0.1.0"
    assert pep440_to_semver("0.1.0") == "0.1.0"


def test_three_host_version_files_are_identical() -> None:
    """All 3 host directories (.agents, .claude, .codex) must have identical VERSION files."""
    train_ver = get_train_version(_text(REPO_ROOT / ".agents" / "VERSION"))
    for host in HOST_DIRS:
        host_ver_file = REPO_ROOT / host / "VERSION"
        assert host_ver_file.is_file(), f"Missing {host}/VERSION"
        assert host_ver_file.read_text(encoding="utf-8").strip() == train_ver


def test_assert_version_pinning_passes_on_consistent_tree(tmp_path: Path) -> None:
    """Mock repository with consistent versions passes pinning assert."""
    target_ver = "1.0.0-rc.1"
    target_pep440 = "1.0.0rc1"

    for host in HOST_DIRS:
        h_dir = tmp_path / host
        h_dir.mkdir(parents=True)
        (h_dir / "VERSION").write_text(f"{target_ver}\n", encoding="utf-8")

    crates_dir = tmp_path / "omega_engine" / "crates_rs"
    crates_dir.mkdir(parents=True)
    cargo_content = f"""[workspace]
members = []

[workspace.package]
version = "{target_ver}"
"""
    (crates_dir / "Cargo.toml").write_text(cargo_content, encoding="utf-8")

    pyproject_content = f"""[project]
name = "omega_engine"
version = "{target_pep440}"
"""
    (tmp_path / "pyproject.toml").write_text(pyproject_content, encoding="utf-8")

    # Should pass without error
    res = _pin(tmp_path)
    assert res is None


def test_assert_version_pinning_fails_on_host_divergence(tmp_path: Path) -> None:
    """Divergent host version fails pinning assertion."""
    for host in HOST_DIRS:
        h_dir = tmp_path / host
        h_dir.mkdir(parents=True)
        (h_dir / "VERSION").write_text("1.0.0-rc.1\n", encoding="utf-8")

    # Diverge codex
    (tmp_path / ".codex" / "VERSION").write_text("0.9.0\n", encoding="utf-8")

    crates_dir = tmp_path / "omega_engine" / "crates_rs"
    crates_dir.mkdir(parents=True)
    (crates_dir / "Cargo.toml").write_text('[workspace.package]\nversion = "1.0.0-rc.1"\n', encoding="utf-8")
    (tmp_path / "pyproject.toml").write_text('[project]\nversion = "1.0.0rc1"\n', encoding="utf-8")

    with pytest.raises(VersionPinError, match="diverged from train version"):
        _pin(tmp_path)


def test_assert_version_pinning_fails_on_manifest_mismatch(tmp_path: Path) -> None:
    """Manifest mismatch fails pinning assertion."""
    for host in HOST_DIRS:
        h_dir = tmp_path / host
        h_dir.mkdir(parents=True)
        (h_dir / "VERSION").write_text("1.0.0-rc.1\n", encoding="utf-8")

    crates_dir = tmp_path / "omega_engine" / "crates_rs"
    crates_dir.mkdir(parents=True)
    # Cargo is 0.1.0 instead of 1.0.0-rc.1
    (crates_dir / "Cargo.toml").write_text('[workspace.package]\nversion = "0.1.0"\n', encoding="utf-8")
    (tmp_path / "pyproject.toml").write_text('[project]\nversion = "1.0.0rc1"\n', encoding="utf-8")

    with pytest.raises(VersionPinError, match="Cargo workspace version"):
        _pin(tmp_path)


def test_live_tree_keeps_the_unbumped_baseline() -> None:
    """Option A: red gates keep 0.0.0-a00 hosts and 0.1.0 manifests."""
    assert get_train_version(_text(REPO_ROOT / ".agents" / "VERSION")) == "0.0.0-a00"
    assert get_cargo_workspace_version(
        (REPO_ROOT / "omega_engine" / "crates_rs" / "Cargo.toml").read_text(encoding="utf-8")
    ) == "0.1.0"
    assert get_pyproject_version(
        (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
    ) == "0.1.0"
    with pytest.raises(VersionPinError, match="Cargo workspace version"):
        _pin(REPO_ROOT)
