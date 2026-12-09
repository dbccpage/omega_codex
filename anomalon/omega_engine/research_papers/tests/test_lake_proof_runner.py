"""Unit tests for fail-closed LakeProofRunner.

Verifies that missing Lake toolchain or missing theorems never return
synthetic success, and that distinct typed receipts are captured.
AuthorityEffect: None.
"""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import subprocess

from anomalon.omega_engine.research_papers.infrastructure.lean4_bridge.lake_runner import (
    LakeProofRunner,
    LeanVerificationReceipt,
    LeanVerificationStatus,
)


def test_missing_module_returns_fail_closed_receipt() -> None:
    runner = LakeProofRunner()
    receipt = runner.verify_module_detailed("nonexistent_module.lean")
    assert receipt.status == LeanVerificationStatus.MODULE_NOT_FOUND
    assert receipt.is_verified is False
    assert runner.verify_module("nonexistent_module.lean") is False
    assert runner.audit_axioms("nonexistent_module.lean", "my_thm") == {"UNRESOLVED_MODULE"}


def test_missing_lake_toolchain_returns_unavailable_toolchain() -> None:
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "Sample.lean"
        p.write_text("theorem valid_text : 1 = 1 := rfl\n", encoding="utf-8")

        runner = LakeProofRunner(workspace_root=Path(tmp))
        with patch("subprocess.run", side_effect=FileNotFoundError("lake not found")):
            receipt = runner.verify_module_detailed(str(p))
            assert receipt.status == LeanVerificationStatus.UNAVAILABLE_TOOLCHAIN
            assert receipt.is_verified is False
            assert runner.verify_module(str(p)) is False

            # Asking for axioms when toolchain is absent must NEVER return fake standard axioms
            axioms = runner.audit_axioms(str(p), "valid_text")
            assert axioms == {"UNAVAILABLE_TOOLCHAIN"}
            assert "propext" not in axioms


def test_nonexistent_theorem_returns_theorem_not_found() -> None:
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "Sample.lean"
        p.write_text("theorem actual_thm : 1 = 1 := rfl\n", encoding="utf-8")

        runner = LakeProofRunner(workspace_root=Path(tmp))
        # Theorem 'nonexistent_thm' does not exist in file
        axioms = runner.audit_axioms(str(p), "nonexistent_thm")
        assert axioms == {"THEOREM_NOT_FOUND"}
        assert runner.check_theorem_exists(str(p), "nonexistent_thm") is False
        assert runner.check_theorem_exists(str(p), "actual_thm") is True


def test_sorry_module_fails_verification_and_reports_sorry() -> None:
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "SorryModule.lean"
        p.write_text("theorem unproved : 0 = 1 := by sorry\n", encoding="utf-8")

        runner = LakeProofRunner(workspace_root=Path(tmp))
        # Even if lake execution is simulated with returncode 0, presence of sorry causes failure
        mock_res = subprocess.CompletedProcess(args=["lake"], returncode=0, stdout="", stderr="")
        with patch("subprocess.run", return_value=mock_res):
            receipt = runner.verify_module_detailed(str(p))
            assert receipt.status == LeanVerificationStatus.COMPILATION_FAILED
            assert receipt.is_verified is False
            assert receipt.text_lint_contains_sorry is True
            assert runner.verify_module(str(p)) is False
            assert runner.audit_axioms(str(p), "unproved") == {"sorry"}


def test_timeout_returns_timeout_status() -> None:
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "Loop.lean"
        p.write_text("theorem loop_thm : True := trivial\n", encoding="utf-8")

        runner = LakeProofRunner(workspace_root=Path(tmp))
        with patch("subprocess.run", side_effect=subprocess.TimeoutExpired(cmd=["lake"], timeout=30)):
            receipt = runner.verify_module_detailed(str(p))
            assert receipt.status == LeanVerificationStatus.TIMEOUT
            assert receipt.is_verified is False
            assert runner.verify_module(str(p)) is False


def test_sorry_in_lean_comments_does_not_false_positive() -> None:
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "CommentClean.lean"
        p.write_text(
            "-- Zero sorry markers in this module\n"
            "/- Nested /- sorryAx -/ block comment -/\n"
            "theorem clean_thm : 1 = 1 := rfl\n",
            encoding="utf-8",
        )
        runner = LakeProofRunner(workspace_root=Path(tmp))
        lint = runner.text_lint_module(str(p))
        assert lint["contains_sorry"] is False
        mock_res = subprocess.CompletedProcess(
            args=["lake"],
            returncode=0,
            stdout="'clean_thm' does not depend on any axioms\n",
            stderr="",
        )
        with patch("subprocess.run", return_value=mock_res):
            receipt = runner.verify_module_detailed(str(p))
            assert receipt.text_lint_contains_sorry is False
            assert receipt.is_verified is True
            assert runner.audit_axioms(str(p), "clean_thm") == set()

