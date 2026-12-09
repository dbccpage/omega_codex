"""Unit tests for LakeTotalitySyncGuardUseCase.

AuthorityEffect: None.
"""

from pathlib import Path
from tempfile import TemporaryDirectory

from anomalon.omega_engine.research_papers.domain.models.lake_totality import (
    AxiomAuditVerdict,
    FourListTotality,
    LakeTotalityReceipt,
)
from anomalon.omega_engine.research_papers.use_cases.lake_totality_guard import (
    LakeTotalitySyncGuardUseCase,
)


def test_lake_totality_axiom_audit_clean() -> None:
    with TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        lean_file = tmp_path / "Clean.lean"
        lean_file.write_text(
            """-- Clean Lean 4 module
def add (a b : Nat) : Nat := a + b

theorem add_comm_local (a b : Nat) : a + b = b + a := by
  omega
""",
            encoding="utf-8",
        )

        guard = LakeTotalitySyncGuardUseCase()
        verdict = guard.audit_axiom_purity(tmp_path)

        assert isinstance(verdict, AxiomAuditVerdict)
        assert verdict.passed is True
        assert len(verdict.sorry_occurrences) == 0
        assert len(verdict.synthetic_axioms) == 0
        assert verdict.authority_effect == "None"


def test_lake_totality_detects_sorry() -> None:
    with TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        lean_file = tmp_path / "SorryModule.lean"
        lean_file.write_text(
            """theorem unproved_claim (n : Nat) : n = 0 := by
  sorry
""",
            encoding="utf-8",
        )

        guard = LakeTotalitySyncGuardUseCase()
        verdict = guard.audit_axiom_purity(tmp_path)

        assert verdict.passed is False
        assert len(verdict.sorry_occurrences) == 1
        assert verdict.sorry_occurrences[0]["line"] == 2


def test_lake_totality_detects_synthetic_axiom() -> None:
    with TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        lean_file = tmp_path / "SyntheticAxiom.lean"
        lean_file.write_text(
            """axiom omnipotent_oracle : False

theorem bad_claim : 0 = 1 := by
  cases omnipotent_oracle
""",
            encoding="utf-8",
        )

        guard = LakeTotalitySyncGuardUseCase()
        verdict = guard.audit_axiom_purity(tmp_path)

        assert verdict.passed is False
        assert "omnipotent_oracle" in verdict.synthetic_axioms


def test_four_list_totality_bijection() -> None:
    guard = LakeTotalitySyncGuardUseCase()
    modules = ["Alpha", "Beta", "Gamma"]

    totality = guard.audit_four_list_totality(
        filesystem_modules=modules,
        manifest_targets=modules,
        pinned_targets=modules,
        lakefile_roots=modules,
    )

    assert isinstance(totality, FourListTotality)
    assert totality.is_bijective is True
    assert len(totality.discrepancies) == 0
    assert totality.authority_effect == "None"


def test_four_list_totality_detects_mismatch() -> None:
    guard = LakeTotalitySyncGuardUseCase()
    fs = ["Alpha", "Beta"]
    manifest = ["Alpha", "Beta", "Unbuilt"]

    totality = guard.audit_four_list_totality(
        filesystem_modules=fs,
        manifest_targets=manifest,
        pinned_targets=fs,
        lakefile_roots=fs,
    )

    assert totality.is_bijective is False
    assert "manifest_missing_from_fs" in totality.discrepancies
    assert "Unbuilt" in totality.discrepancies["manifest_missing_from_fs"]


def test_audit_book_lean_mock_package() -> None:
    with TemporaryDirectory() as tmp:
        book_dir = Path(tmp) / "mock_book"
        lean_dir = book_dir / "lean4"
        claims_dir = book_dir / "claims"
        lean_dir.mkdir(parents=True)
        claims_dir.mkdir(parents=True)

        (lean_dir / "ModuleA.lean").write_text("def x : Nat := 1\n", encoding="utf-8")
        (claims_dir / "claim_evidence_manifest.yaml").write_text(
            """claims:
  B001:C001:
    lean_target: ModuleA
""",
            encoding="utf-8",
        )

        guard = LakeTotalitySyncGuardUseCase()
        receipt = guard.audit_book_lean(
            book_dir=book_dir,
            eadc="EA:000.mock.001",
            book_id="mock_book",
        )

        assert isinstance(receipt, LakeTotalityReceipt)
        assert receipt.passed is True
        assert receipt.authority_effect == "None"
        assert receipt.four_list.is_bijective is True
