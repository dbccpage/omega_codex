"""Unit test for RULE_RUST_CORE_CRATE_TEST_HERMETICITY_001 automated gate check.

AuthorityEffect: None.

Verifies:
1. The check passes cleanly on the actual native Rust crates tree.
2. Red-to-green mutation verification:
   - Mutant 1: Fails closed when an integration test references an unpromoted scratch directory (e.g. "scratch/").
   - Mutant 2: Fails closed when an integration test references transient design demos (e.g. "ow/pfp/").
   - Mutant 3: Fails closed when an integration test references machine-specific absolute path roots (e.g. "C:\\Users").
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
    return module.check_rust_core_crate_test_hermeticity


def test_rust_core_crate_test_hermeticity_clean_pass():
    """Validates that all native Rust crates in the repository satisfy RULE_RUST_CORE_CRATE_TEST_HERMETICITY_001."""
    check_fn = _load_check_fn()
    violations = check_fn(REPO_ROOT)
    assert violations == [], f"Expected zero violations on real repository, got: {violations}"


def test_hermeticity_fails_on_scratch_reference(tmp_path: Path):
    """Mutant 1: Fails closed when a test references an unpromoted scratch directory."""
    check_fn = _load_check_fn()
    test_dir = tmp_path / "omega_engine" / "crates_rs" / "sample_crate" / "tests"
    test_dir.mkdir(parents=True)
    bad_test = test_dir / "test_scratch.rs"
    bad_test.write_text(
        '#[test]\nfn test_leak() {\n    let p = "scratch/temp_result.json";\n}\n',
        encoding="utf-8",
    )

    violations = check_fn(tmp_path)
    assert len(violations) == 1
    assert "unpromoted scratch directory reference" in violations[0]


def test_hermeticity_fails_on_transient_demo_reference(tmp_path: Path):
    """Mutant 2: Fails closed when a test references transient design demos."""
    check_fn = _load_check_fn()
    test_dir = tmp_path / "omega_engine" / "crates_rs" / "sample_crate" / "tests"
    test_dir.mkdir(parents=True)
    bad_test = test_dir / "test_demo_leak.rs"
    bad_test.write_text(
        '#[test]\nfn test_leak() {\n    let fixture = "ow/pfp/1_symbol_game_versions/cases.json";\n}\n',
        encoding="utf-8",
    )

    violations = check_fn(tmp_path)
    assert len(violations) >= 1
    assert any("transient design demo reference" in v for v in violations)


def test_hermeticity_fails_on_machine_specific_absolute_path(tmp_path: Path):
    """Mutant 3: Fails closed when a test contains machine-specific absolute path roots."""
    check_fn = _load_check_fn()
    test_dir = tmp_path / "omega_engine" / "crates_rs" / "sample_crate" / "tests"
    test_dir.mkdir(parents=True)
    bad_test = test_dir / "test_abs_path.rs"
    bad_test.write_text(
        '#[test]\nfn test_abs() {\n    let path = "C:\\\\Users\\\\developer\\\\fixture.bin";\n}\n',
        encoding="utf-8",
    )

    violations = check_fn(tmp_path)
    assert len(violations) == 1
    assert "machine-specific absolute path reference" in violations[0]
