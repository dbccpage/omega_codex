# -*- coding: utf-8 -*-
"""Tests for AST-based test quality gate and silent skip inspector.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/verification/)
AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.verification.test_quality_gate import (
    QualityFinding,
    TestQualityInspector,
    audit_test_file,
    main,
)

# Prevent pytest from attempting to collect the AST visitor as a test suite
TestQualityInspector.__test__ = False


def test_quality_finding_render() -> None:
    """QualityFinding renders the expected human-readable format string."""
    finding = QualityFinding(
        severity="ERROR",
        file_path="tests/test_demo.py",
        line_number=42,
        test_name="test_foo",
        check_code="BARE_RETURN_SILENT_SKIP",
        message="Bare return statement.",
    )
    rendered = finding.render()
    assert "[ERROR] tests/test_demo.py:42 (test_foo) - BARE_RETURN_SILENT_SKIP: Bare return statement." == rendered


def test_inspector_detects_bare_return_in_sync_and_async_tests() -> None:
    """Bare return statements in sync or async tests produce BARE_RETURN_SILENT_SKIP errors."""
    code = """
def test_sync_bare_return():
    return

async def test_async_bare_return():
    return
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    bare_returns = [f for f in inspector.findings if f.check_code == "BARE_RETURN_SILENT_SKIP"]
    assert len(bare_returns) == 2
    assert bare_returns[0].severity == "ERROR"
    assert bare_returns[0].test_name == "test_sync_bare_return"
    assert bare_returns[1].test_name == "test_async_bare_return"


def test_inspector_detects_tautological_existence_only() -> None:
    """Test with a single statement asserting .exists() produces TAUTOLOGICAL_EXISTENCE_ONLY warning."""
    code = """
def test_sole_exists(tmp_path):
    assert tmp_path.exists()
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    tautology_findings = [f for f in inspector.findings if f.check_code == "TAUTOLOGICAL_EXISTENCE_ONLY"]
    assert len(tautology_findings) == 1
    assert tautology_findings[0].severity == "WARN"
    assert tautology_findings[0].test_name == "test_sole_exists"


def test_inspector_allows_exists_with_additional_verification() -> None:
    """Test asserting .exists() alongside behavioral assertions produces no tautology warning."""
    code = """
def test_multi_statement(tmp_path):
    target = tmp_path / "data.txt"
    assert target.exists()
    assert target.read_text() == "valid"
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    assert not any(f.check_code == "TAUTOLOGICAL_EXISTENCE_ONLY" for f in inspector.findings)
    assert not any(f.check_code == "MISSING_ASSERTION" for f in inspector.findings)


def test_inspector_detects_explicit_pytest_skip() -> None:
    """Test calling pytest.skip produces PYTEST_SKIP_DETECTED warning."""
    code = """
def test_with_skip():
    pytest.skip("Under development")
    assert 1 == 1
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    skip_findings = [f for f in inspector.findings if f.check_code == "PYTEST_SKIP_DETECTED"]
    assert len(skip_findings) == 1
    assert skip_findings[0].severity == "WARN"
    assert skip_findings[0].test_name == "test_with_skip"


def test_inspector_detects_missing_assertion() -> None:
    """Test function containing zero assertion statements produces MISSING_ASSERTION error."""
    code = """
def test_noop():
    val = 1 + 1
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    missing = [f for f in inspector.findings if f.check_code == "MISSING_ASSERTION"]
    assert len(missing) == 1
    assert missing[0].severity == "ERROR"
    assert missing[0].test_name == "test_noop"


def test_inspector_recognizes_unittest_assert_methods() -> None:
    """Test functions using self.assert* are recognized as asserting."""
    code = """
def test_unittest_style(self):
    self.assertEqual(1, 1)
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    assert not any(f.check_code == "MISSING_ASSERTION" for f in inspector.findings)


def test_inspector_recognizes_pytest_raises_context_manager() -> None:
    """Test functions using with pytest.raises(...): are recognized as asserting."""
    code = """
def test_raises_style():
    with pytest.raises(ValueError):
        int("invalid")
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    assert not any(f.check_code == "MISSING_ASSERTION" for f in inspector.findings)


def test_inspector_ignores_non_test_functions() -> None:
    """Helper functions not prefixed with test_ are ignored by the inspector."""
    code = """
def helper_builder():
    return
"""
    tree = ast.parse(code)
    inspector = TestQualityInspector("test_file.py")
    inspector.visit(tree)

    assert inspector.findings == []


def test_audit_test_file_handles_syntax_error(tmp_path: Path) -> None:
    """Unparseable Python files produce PARSE_ERROR finding."""
    broken_file = tmp_path / "broken_test.py"
    broken_file.write_text("def test_syntax_err(:\n    assert True", encoding="utf-8")

    findings = audit_test_file(broken_file)
    assert len(findings) == 1
    assert findings[0].check_code == "PARSE_ERROR"
    assert findings[0].severity == "ERROR"


def test_main_cli_returns_zero_on_clean_test_files(tmp_path: Path, capsys) -> None:
    """CLI exit code is 0 when tests have proper assertions and no errors."""
    clean_test = tmp_path / "test_clean.py"
    clean_test.write_text(
        "def test_passes():\n    assert 1 == 1\n", encoding="utf-8"
    )

    exit_code = main([str(clean_test)])
    assert exit_code == 0
    captured = capsys.readouterr()
    assert "=== Test Quality Gate Audit (0 findings) ===" in captured.out


def test_main_cli_returns_zero_on_warnings_only(tmp_path: Path, capsys) -> None:
    """CLI exit code is 0 when findings contain only warnings (e.g. pytest.skip)."""
    warning_test = tmp_path / "test_warn.py"
    warning_test.write_text(
        "def test_skip():\n    pytest.skip('reason')\n    assert True\n",
        encoding="utf-8",
    )

    exit_code = main([str(warning_test)])
    assert exit_code == 0
    captured = capsys.readouterr()
    assert "=== Test Quality Gate Audit (1 findings) ===" in captured.out
    assert "PYTEST_SKIP_DETECTED" in captured.out


def test_main_cli_returns_one_on_errors_and_scans_directories(tmp_path: Path, capsys) -> None:
    """CLI exit code is 1 when any file contains ERROR severity findings."""
    test_dir = tmp_path / "tests_sub"
    test_dir.mkdir()
    err_test = test_dir / "test_error.py"
    err_test.write_text(
        "def test_silent():\n    return\n", encoding="utf-8"
    )

    exit_code = main([str(tmp_path)])
    assert exit_code == 1
    captured = capsys.readouterr()
    assert "BARE_RETURN_SILENT_SKIP" in captured.out
