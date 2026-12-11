"""Unit test for RULE_CARGO_WORKSPACE_ROOT_001 automated gate check.

Verifies:
1. The check passes cleanly on the actual repository tree.
2. Red-to-green mutation verification:
   - Fails when a stray root-level Cargo.toml is introduced.
   - Fails when omega_engine/crates_rs/Cargo.toml is missing.
   - Fails when omega_engine/crates_rs/Cargo.toml lacks the [workspace] table.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
CHECK_SCRIPT = REPO_ROOT / ".agents" / "skills" / "governance-test-isolation" / "scripts" / "check_test_isolation.py"


def _load_check_fn():
    spec = importlib.util.spec_from_file_location("check_test_isolation", CHECK_SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.check_cargo_workspace_root


def test_cargo_workspace_root_clean_pass():
    """Validates that the real repository satisfies RULE_CARGO_WORKSPACE_ROOT_001."""
    check_fn = _load_check_fn()
    violations = check_fn(REPO_ROOT)
    assert violations == [], f"Expected zero violations on real repo, got: {violations}"


def test_cargo_workspace_root_fails_when_root_manifest_present(tmp_path: Path):
    """Mutation check: fails closed if a root Cargo.toml is present."""
    check_fn = _load_check_fn()
    # Setup valid crates_rs/Cargo.toml
    crates_dir = tmp_path / "omega_engine" / "crates_rs"
    crates_dir.mkdir(parents=True)
    (crates_dir / "Cargo.toml").write_text("[workspace]\nmembers = []\n", encoding="utf-8")

    # Introduce forbidden root Cargo.toml
    (tmp_path / "Cargo.toml").write_text("[package]\nname = 'forbidden'\n", encoding="utf-8")

    violations = check_fn(tmp_path)
    assert len(violations) == 1
    assert "Root directory must not contain Cargo.toml" in violations[0]


def test_cargo_workspace_root_fails_when_crates_manifest_missing(tmp_path: Path):
    """Mutation check: fails closed if canonical workspace manifest is missing."""
    check_fn = _load_check_fn()
    # Missing omega_engine/crates_rs/Cargo.toml
    violations = check_fn(tmp_path)
    assert len(violations) == 1
    assert "Canonical Cargo workspace manifest missing" in violations[0]


def test_cargo_workspace_root_fails_when_workspace_header_missing(tmp_path: Path):
    """Mutation check: fails closed if Cargo.toml lacks [workspace]."""
    check_fn = _load_check_fn()
    crates_dir = tmp_path / "omega_engine" / "crates_rs"
    crates_dir.mkdir(parents=True)
    (crates_dir / "Cargo.toml").write_text("[package]\nname = 'not_a_workspace'\n", encoding="utf-8")

    violations = check_fn(tmp_path)
    assert len(violations) == 1
    assert "does not contain '[workspace]' table declaration" in violations[0]
