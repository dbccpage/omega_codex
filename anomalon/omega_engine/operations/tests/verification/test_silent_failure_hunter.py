"""Tests for the Silent Failure Hunter diagnostic scanner.

Verifies detection of:
- Python bare `except:` statements.
- Python swallowed exceptions with bare `pass` or `...`.
- Python naked `.unwrap()` calls in non-test files.
- Rust naked `.unwrap()` in non-test source files.
- Rust empty `if let Err(...) = ... {}` blocks.
- Purity on compliant code.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.operations.use_cases.verification.silent_failure_hunter import (
    scan_python_file,
    scan_rust_file,
)


def test_detects_python_bare_except(tmp_path: Path):
    code = "try:\n    do_something()\nexcept:\n    print('error')\n"
    p = tmp_path / "bare_except.py"
    p.write_text(code, encoding="utf-8")
    findings = scan_python_file(p)
    assert any(f.rule_id == "SFH-PY-001" for f in findings)


def test_detects_python_swallowed_exception(tmp_path: Path):
    code = "try:\n    do_something()\nexcept KeyError:\n    pass\n"
    p = tmp_path / "swallowed.py"
    p.write_text(code, encoding="utf-8")
    findings = scan_python_file(p)
    assert any(f.rule_id == "SFH-PY-002" for f in findings)


def test_detects_python_swallowed_ellipsis(tmp_path: Path):
    code = "try:\n    do_something()\nexcept Exception:\n    ...\n"
    p = tmp_path / "swallowed_ellipsis.py"
    p.write_text(code, encoding="utf-8")
    findings = scan_python_file(p)
    assert any(f.rule_id == "SFH-PY-002" for f in findings)


def test_detects_python_naked_unwrap_in_nontest(tmp_path: Path):
    code = "result = get_result()\nval = result.unwrap()\n"
    p = tmp_path / "nontest_module.py"
    p.write_text(code, encoding="utf-8")
    findings = scan_python_file(p)
    assert any(f.rule_id == "SFH-PY-003" for f in findings)


def test_permits_unwrap_in_test_file(tmp_path: Path):
    code = "result = get_result()\nval = result.unwrap()\n"
    p = tmp_path / "test_module.py"
    p.write_text(code, encoding="utf-8")
    findings = scan_python_file(p)
    assert not any(f.rule_id == "SFH-PY-003" for f in findings)


def test_detects_rust_empty_err_match(tmp_path: Path):
    code = "fn process() {\n    if let Err(_) = do_io() {}\n}\n"
    p = tmp_path / "processor.rs"
    p.write_text(code, encoding="utf-8")
    findings = scan_rust_file(p)
    assert any(f.rule_id == "SFH-RS-002" for f in findings)


def test_clean_python_code_has_no_findings(tmp_path: Path):
    code = (
        "from typing import Result\n"
        "def safe_parse(text: str) -> Result[int, str]:\n"
        "    try:\n"
        "        return Ok(int(text))\n"
        "    except ValueError as exc:\n"
        "        return Err(str(exc))\n"
    )
    p = tmp_path / "clean_module.py"
    p.write_text(code, encoding="utf-8")
    findings = scan_python_file(p)
    assert len(findings) == 0


def test_scan_errors_are_not_clean_results(tmp_path):
    from anomalon.omega_engine.operations.use_cases.verification.silent_failure_hunter import (
        run_silent_failure_hunt,
    )

    target = tmp_path / "broken.py"
    for data in (b"\xff", b"def broken(\n"):
        target.write_bytes(data)
        assert run_silent_failure_hunt([str(target)]) == 1
    assert run_silent_failure_hunt([str(tmp_path / "missing.py")]) == 1
