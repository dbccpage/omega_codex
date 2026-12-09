# AuthorityEffect: None.
"""Tests for silent failure hunter scanner."""

from anomalon.omega_engine.operations.domain.cicd.silent_failure_scan import (
    scan_python_source,
    scan_rust_source,
)


def test_scan_python_bare_except() -> None:
    code = """
def bad_func():
    try:
        do_something()
    except:
        pass
"""
    findings = scan_python_source(code, "bad.py")
    assert len(findings) == 2  # BARE_EXCEPT and SWALLOWED_EXCEPTION
    assert any(f.kind == "BARE_EXCEPT" for f in findings)
    assert any(f.kind == "SWALLOWED_EXCEPTION" for f in findings)


def test_scan_python_swallowed_named_exception() -> None:
    code = """
def bad_func():
    try:
        do_something()
    except ValueError:
        pass
"""
    findings = scan_python_source(code, "bad.py")
    assert len(findings) == 1
    assert findings[0].kind == "SWALLOWED_EXCEPTION"
    assert "ValueError" in findings[0].message


def test_scan_python_proper_rop_error_handling() -> None:
    code = """
def good_func():
    try:
        val = do_something()
        return Ok(val)
    except ValueError as exc:
        return Err(Refusal(code="BAD_VAL", message=str(exc)))
"""
    findings = scan_python_source(code, "good.py")
    assert findings == []


def test_scan_rust_bare_unwrap_without_invariant() -> None:
    code = """
pub fn compute() -> i32 {
    let opt = Some(42);
    opt.unwrap()
}
"""
    findings = scan_rust_source(code, "src/math.rs")
    assert len(findings) == 1
    assert findings[0].kind == "RUST_BARE_UNWRAP"


def test_scan_rust_unwrap_with_invariant_comment() -> None:
    code = """
pub fn compute() -> i32 {
    let opt = Some(42);
    // Invariant: Some is guaranteed by preceding check
    opt.unwrap()
}
"""
    findings = scan_rust_source(code, "src/math.rs")
    assert findings == []
