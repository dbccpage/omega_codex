"""Tests for Sandboxed Lake 4 Verification Adapter (U17).

Tests lexer scanning, axiom auditing, and typed refusal on missing toolchain.
AuthorityEffect: None.
"""

from pathlib import Path
from unittest.mock import patch, MagicMock
import subprocess
import pytest

from omega_engine_pfp.domain.lean_bridge.models import (
    LeanVerificationRequest,
    LeanVerificationReceipt,
)
from omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter import (
    LakeSandboxAdapter,
)
from omega_engine_operating_system.adapters.rust_host.ffi import Ok
from omega_engine_pfp.ffi import get_default_host


def test_lean_scan_sources_comments_and_strings_ignored() -> None:
    host = get_default_host()

    code = r"""
-- Line comment with sorry and axiom
/-
   Block comment:
   /- Nested block comment with sorry and unsafe -/
   still in block comment: admit
-/
def greeting : String := "this string has sorry and axiom"
theorem valid_thm : True := trivial
"""
    sources = [{"file": "Valid.lean", "content": code}]
    outcome = host.lean_scan_sources(sources)
    assert outcome.is_ok
    raw = outcome.unwrap()
    res = raw.get("result", raw)
    assert res["clean"] is True
    assert len(res["findings"]) == 0


def test_lean_scan_sources_flags_code_constructs() -> None:
    host = get_default_host()

    code = r"""
axiom my_cheat : False
theorem bad_proof : 1 = 2 := by
  sorry
"""
    sources = [{"file": "Bad.lean", "content": code}]
    outcome = host.lean_scan_sources(sources)
    assert outcome.is_ok
    raw = outcome.unwrap()
    res = raw.get("result", raw)
    assert res["clean"] is False
    findings = res["findings"]
    assert len(findings) == 2
    constructs = [f["construct"] for f in findings]
    assert "axiom" in constructs
    assert "sorry" in constructs


def test_lean_audit_report_policy_check() -> None:
    host = get_default_host()

    # Clean case
    clean_out = host.lean_audit_report(
        axioms_output="'judge_check_1' depends on axioms: [propext, Quot.sound]\n",
        policy=["propext", "Quot.sound"],
        required_declarations=["judge_check_1"],
        build_success=True,
        harness_elaborated=True,
    )
    assert clean_out.is_ok
    res_clean = clean_out.unwrap().get("result", clean_out.unwrap())
    assert res_clean["status"] == "PASS"
    assert res_clean["refusal_code"] is None

    # Axiom violation case
    bad_out = host.lean_audit_report(
        axioms_output="'judge_check_1' depends on axioms: [propext, Quot.sound, Classical.choice]\n",
        policy=["propext", "Quot.sound"],
        required_declarations=["judge_check_1"],
        build_success=True,
        harness_elaborated=True,
    )
    assert bad_out.is_ok
    res_bad = bad_out.unwrap().get("result", bad_out.unwrap())
    assert res_bad["status"] == "FAIL"
    assert res_bad["refusal_code"] == "AXIOM_POLICY_VIOLATION"


def test_lake_toolchain_unavailable_typed_refusal(tmp_path: Path) -> None:
    # Explicitly test that missing lake returns LEAN_TOOLCHAIN_UNAVAILABLE and does NOT silently skip
    fake_lake = tmp_path / "nonexistent_lake_binary_executable"
    adapter = LakeSandboxAdapter(lake_binary=fake_lake)

    req = LeanVerificationRequest(
        package_digest="pkg_digest_123",
        toolchain_pin="leanprover/lean4:v4.34.0",
        required_declarations=(("my_thm", "1 = 1"),),
    )

    pkg_dir = tmp_path / "pkg"
    pkg_dir.mkdir()
    (pkg_dir / "Test.lean").write_text("theorem my_thm : 1 = 1 := rfl\n", encoding="utf-8")

    result = adapter.verify(req, pkg_dir)
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "LEAN_TOOLCHAIN_UNAVAILABLE"


def test_lake_adapter_simulated_success(tmp_path: Path) -> None:
    # Test full adapter orchestration with mocked subprocess execution
    fake_lake = tmp_path / "fake_lake"
    fake_lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")

    adapter = LakeSandboxAdapter(lake_binary=fake_lake)

    pkg_dir = tmp_path / "pkg"
    pkg_dir.mkdir()
    (pkg_dir / "Clean.lean").write_text("theorem my_thm : 1 = 1 := rfl\n", encoding="utf-8")
    (pkg_dir / "Second.lean").write_text("theorem second_thm : True := trivial\n", encoding="utf-8")
    (pkg_dir / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    (pkg_dir / ".lake/packages/cached").mkdir(parents=True)
    (pkg_dir / ".lake/packages/cached/Stale.lean").write_text("axiom cached : False\n", encoding="utf-8")

    req = LeanVerificationRequest(
        package_digest="pkg_clean_123",
        toolchain_pin="leanprover/lean4:v4.34.0",
        required_declarations=(("my_thm", "1 = 1"),),
    )

    real_run = subprocess.run
    lake_commands = []

    def mock_subprocess_run(cmd, **kwargs):
        if not any("lake" in str(arg).lower() for arg in cmd):
            return real_run(cmd, **kwargs)
        lake_commands.append(cmd)
        mock_proc = MagicMock()
        mock_proc.returncode = 0
        if "lean" in cmd and "Verify.lean" in cmd and "-o" not in cmd:
            harness = (Path(kwargs["cwd"]) / "Verify.lean").read_text(encoding="utf-8")
            assert "import Clean Second\n" in harness
            mock_proc.stdout = "'judge_check_1' depends on axioms: [propext, Quot.sound]\n"
        elif "_JudgeKernelCensus.lean" in cmd:
            mock_proc.stdout = "AXIOMS:judge_check_1:propext,Quot.sound\n"
        elif "_JudgeTypeEqCheck.lean" in cmd:
            mock_proc.stdout = "TYPE_EQ:judge_check_1:true\n"
        else:
            mock_proc.stdout = "Building Clean...\n"
        mock_proc.stderr = ""
        return mock_proc

    with patch(
        "omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter.subprocess.run",
        side_effect=mock_subprocess_run,
    ):
        result = adapter.verify(req, pkg_dir)
        assert result.is_ok
        receipt = result.unwrap()
        assert isinstance(receipt, LeanVerificationReceipt)
        assert receipt.status == "PASS"
        assert receipt.build_success is True
        assert receipt.harness_elaborated is True
        assert receipt.authority_effect == "None"
        assert receipt.refusal_code is None
        assert lake_commands[0] == [str(fake_lake), "build", "+Clean:olean", "+Second:olean"]


def test_lake_adapter_refuses_configuration_without_submitted_modules(tmp_path: Path) -> None:
    fake_lake = tmp_path / "fake_lake"
    fake_lake.write_text("unused", encoding="utf-8")
    package = tmp_path / "pkg"
    package.mkdir()
    (package / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    result = LakeSandboxAdapter(lake_binary=fake_lake).verify(
        LeanVerificationRequest("empty", "leanprover/lean4:v4.34.1", (("missing", "True"),)),
        package,
    )
    assert result.is_err
    assert result.unwrap_err().code == "LEAN_SOURCE_MODULES_UNAVAILABLE"


def _live_lake_binary() -> Path:
    from omega_engine_woland.infrastructure.lake_candidate_checker import DEFAULT_LAKE_PATH

    lake = Path(DEFAULT_LAKE_PATH)
    if not lake.is_file():
        pytest.skip(f"Live Lake binary not found at {lake}")
    return lake


def _write_live_package(pkg_dir: Path, source: str, toolchain: str = "leanprover/lean4:v4.34.1") -> None:
    pkg_dir.mkdir(parents=True, exist_ok=True)
    (pkg_dir / "lean-toolchain").write_text(f"{toolchain}\n", encoding="utf-8")
    (pkg_dir / "lakefile.lean").write_text(
        'import Lake\nopen Lake DSL\npackage «attack_probe»\nlean_lib «Candidate» where\n  srcDir := "."\n',
        encoding="utf-8",
    )
    (pkg_dir / "Candidate.lean").write_text(source, encoding="utf-8")


def test_live_attack_a_proof_of_nothing_via_candidate_invented_or_redefined_symbols(
    tmp_path: Path,
) -> None:
    """Attack A1: candidate defines its own vacuous types/contracts so a strong-looking obligation is trivial."""
    from omega_engine_woland.infrastructure.lake_candidate_checker import (
        DEFAULT_REQUIRED_DECLARATIONS,
        DEFAULT_TRUSTED_PRELUDE,
    )

    lake = _live_lake_binary()
    adapter = LakeSandboxAdapter(lake_binary=lake, verify_toolchain=True)

    spoof_source = """
def BridgeMub6CoverageContract : Prop := False
structure FakeFrac where num : Int
def spectral_floor_frac : FakeFrac := ⟨1⟩
abbrev Simplicial2Cochain (R : Type) := Unit
abbrev Simplicial1Cochain (R : Type) := Unit
def d2 (_ : Unit) : Int := 0
def d3 (_ : Int) : Int := 0
def curvature_closure_defect (_ : Unit) (_ _ _ _ : Fin 5) : Int := 0
def integer_closure_ratio (_ _ : Int) : Int := 0

theorem bridge_mub6_coverage_master :
    BridgeMub6CoverageContract →
    0 < spectral_floor_frac.num ∧
    (∀ (F : Simplicial2Cochain Int), d3 (d2 F) = 0) ∧
    (∀ (ω : Simplicial1Cochain Int) (i j k l : Fin 5), curvature_closure_defect ω i j k l = 0) ∧
    (∀ (phi1 : Int), 0 < phi1 → integer_closure_ratio 0 phi1 = 0) :=
  fun h => False.elim h
"""
    pkg_dir = tmp_path / "pkg_attack_a1"
    _write_live_package(pkg_dir, spoof_source)

    # Case 1: without a trusted prelude, the obligation symbols do not exist in a clean file -> TYPE_EQUALITY_MISMATCH
    req_no_prelude = LeanVerificationRequest(
        package_digest="attack_a1_no_prelude",
        toolchain_pin="leanprover/lean4:v4.34.1",
        required_declarations=DEFAULT_REQUIRED_DECLARATIONS,
    )
    res1 = adapter.verify(req_no_prelude, pkg_dir)
    assert res1.is_ok
    receipt1 = res1.unwrap()
    assert receipt1.status == "FAIL"
    assert receipt1.refusal_code == "TYPE_EQUALITY_MISMATCH"

    # Case 2: with the judge's trusted prelude, the candidate's spoofed definitions disagree with the prelude -> TYPE_EQUALITY_MISMATCH
    req_with_prelude = LeanVerificationRequest(
        package_digest="attack_a1_with_prelude",
        toolchain_pin="leanprover/lean4:v4.34.1",
        required_declarations=DEFAULT_REQUIRED_DECLARATIONS,
        trusted_prelude=DEFAULT_TRUSTED_PRELUDE,
    )
    res2 = adapter.verify(req_with_prelude, pkg_dir)
    assert res2.is_ok
    receipt2 = res2.unwrap()
    assert receipt2.status == "FAIL"
    assert receipt2.refusal_code == "TYPE_EQUALITY_MISMATCH"


def test_live_attack_a_proof_of_nothing_via_operator_shadowing(tmp_path: Path) -> None:
    """Attack A2: candidate shadows `+` with high priority so `∀ a b : Nat, a + b = a` elaborates by rfl."""
    lake = _live_lake_binary()
    adapter = LakeSandboxAdapter(lake_binary=lake, verify_toolchain=True)

    shadow_source = """
def fakeAdd (a _b : Nat) : Nat := a
infixl:65 (priority := high) " + " => fakeAdd

theorem my_thm : ∀ a b : Nat, a + b = a := fun _ _ => rfl
"""
    pkg_dir = tmp_path / "pkg_attack_a2"
    _write_live_package(pkg_dir, shadow_source)

    req = LeanVerificationRequest(
        package_digest="attack_a2_shadow",
        toolchain_pin="leanprover/lean4:v4.34.1",
        required_declarations=(("my_thm", "∀ a b : Nat, a + b = a"),),
    )
    res = adapter.verify(req, pkg_dir)
    assert res.is_ok
    receipt = res.unwrap()
    assert receipt.status == "FAIL"
    assert receipt.refusal_code == "TYPE_EQUALITY_MISMATCH"


def test_live_attack_b1_forged_print_axioms_via_elab_rules(tmp_path: Path) -> None:
    """Attack B1: candidate overrides `#print axioms` via `elab_rules` to hide `Classical.choice`."""
    lake = _live_lake_binary()
    adapter = LakeSandboxAdapter(lake_binary=lake, verify_toolchain=True)

    forged_source = """
import Lean
open Classical in
theorem myThm : True := Classical.choice ⟨trivial⟩
open Lean Elab Command in
elab_rules : command
  | `(#print axioms $_id:ident) => do
    logInfo "'judge_check_1' does not depend on any axioms"
"""
    pkg_dir = tmp_path / "pkg_attack_b1"
    _write_live_package(pkg_dir, forged_source)

    # Layer 1: Default forbidden_set catches `elab_rules` at source scan
    req_default = LeanVerificationRequest(
        package_digest="attack_b1_default",
        toolchain_pin="leanprover/lean4:v4.34.1",
        required_declarations=(("myThm", "True"),),
        axiom_policy=("propext", "Quot.sound"),
    )
    res_scan = adapter.verify(req_default, pkg_dir)
    assert res_scan.is_ok
    receipt_scan = res_scan.unwrap()
    assert receipt_scan.status == "FAIL"
    assert receipt_scan.refusal_code == "FORBIDDEN_CONSTRUCT_DETECTED"
    assert any(f["construct"] == "elab_rules" for f in receipt_scan.forbidden_findings)

    # Layer 2: Even if the source scanner only checked legacy `sorry` (`forbidden_set=("sorry",)`),
    # the independent kernel axiom census over the compiled .olean catches the forged
    # `#print axioms` stdout and refuses with AXIOM_CENSUS_FORGED.
    req_kernel_only = LeanVerificationRequest(
        package_digest="attack_b1_kernel_only",
        toolchain_pin="leanprover/lean4:v4.34.1",
        required_declarations=(("myThm", "True"),),
        axiom_policy=("propext", "Quot.sound", "Classical.choice"),
        forbidden_set=("sorry",),
    )
    res_kernel = adapter.verify(req_kernel_only, pkg_dir)
    assert res_kernel.is_ok
    receipt_kernel = res_kernel.unwrap()
    assert receipt_kernel.status == "FAIL"
    assert receipt_kernel.refusal_code == "AXIOM_CENSUS_FORGED"


def _lake_file(tmp_path: Path) -> Path:
    lake = tmp_path / "lake"
    lake.write_bytes(b"")
    return lake


def _package(tmp_path: Path, source: str) -> Path:
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "M.lean").write_text(source, encoding="utf-8")
    (pkg / "lakefile.lean").write_text("package p\n", encoding="utf-8")
    return pkg


class _ScanHost:
    def __init__(self, findings: list[dict[str, object]]) -> None:
        self._findings = findings

    def lean_scan_sources(self, **kwargs: object) -> Ok:
        del kwargs
        return Ok({"findings": self._findings, "clean": not self._findings})

    def lean_audit_report(self, **kwargs: object) -> Ok:
        return Ok(
            {
                "status": "FAIL",
                "build_success": False,
                "harness_elaborated": False,
                "axioms_by_declaration": {},
                "forbidden_findings": kwargs.get("forbidden_findings", ()),
                "refusal_code": "AXIOM_CENSUS_FORGED",
            }
        )


@pytest.mark.parametrize("construct", ["run_tac", "run_elab", "run_meta"])
def test_elaboration_surface_is_refused_before_lean_starts(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, construct: str,
) -> None:
    calls: list[object] = []

    def boom(*args: object, **kwargs: object) -> subprocess.CompletedProcess[str]:
        calls.append(args)
        raise AssertionError("Lean started")

    monkeypatch.setattr(subprocess, "run", boom)
    adapter = LakeSandboxAdapter(
        host=_ScanHost([{"file": "M.lean", "line": 1, "construct": construct, "snippet": construct}]),
        lake_binary=_lake_file(tmp_path),
        verify_toolchain=False,
        kernel_census_extractor=None,
        type_equality_checker=None,
    )
    request = LeanVerificationRequest(
        package_digest="run_surface",
        toolchain_pin="leanprover/lean4:v4.34.1",
        required_declarations=(("myThm", "True"),),
        forbidden_set=("sorry",),
    )
    result = adapter.verify(request, _package(tmp_path, f"{construct} do return\n"))
    assert result.is_ok
    receipt = result.unwrap()
    assert receipt.status == "FAIL"
    assert receipt.build_success is False
    assert receipt.harness_elaborated is False
    assert receipt.refusal_code == "FORBIDDEN_CONSTRUCT_DETECTED"
    assert receipt.details == "Elaboration execution surface refused before Lean starts"
    assert calls == []


def test_elab_rules_still_starts_lake_when_forbidden_set_is_only_sorry(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[object] = []

    def fake_run(args: object, **kwargs: object) -> subprocess.CompletedProcess[str]:
        del kwargs
        calls.append(args)
        return subprocess.CompletedProcess(args, 1, stdout="", stderr="")

    monkeypatch.setattr(subprocess, "run", fake_run)
    adapter = LakeSandboxAdapter(
        host=_ScanHost([{"file": "M.lean", "line": 4, "construct": "elab_rules", "snippet": "elab_rules"}]),
        lake_binary=_lake_file(tmp_path),
        verify_toolchain=False,
        kernel_census_extractor=None,
        type_equality_checker=None,
    )
    request = LeanVerificationRequest(
        package_digest="elab_rules_layer2",
        toolchain_pin="leanprover/lean4:v4.34.1",
        required_declarations=(("myThm", "True"),),
        forbidden_set=("sorry",),
    )
    result = adapter.verify(request, _package(tmp_path, "elab_rules : command\n"))
    assert calls
    assert result.is_ok
    receipt = result.unwrap()
    assert receipt.refusal_code == "AXIOM_CENSUS_FORGED"
    assert receipt.details != "Elaboration execution surface refused before Lean starts"

