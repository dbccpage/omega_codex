"""Compile HCT and check kernel output. Law fields remain hypotheses. AuthorityEffect: None."""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "lean4/research_programs/higher_category_theory"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def check_census(output: str, expected: set[str]) -> None:
    records = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        output,
    )
    assert {name for name, _ in records} == expected, output
    assert len(records) == len(expected), output
    for name, raw in records:
        axioms = {item.strip() for item in raw.split(",") if item.strip()}
        assert axioms <= ALLOWED, (name, axioms - ALLOWED)


@pytest.fixture(scope="module")
def compiled_package() -> Path:
    result = subprocess.run(
        ["lake", "build"], cwd=PACKAGE, capture_output=True, text=True,
        encoding="utf-8", check=False, timeout=300,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    return PACKAGE


def test_kernel_build_and_dependency_census(compiled_package: Path) -> None:
    result = subprocess.run(
        ["lake", "env", "lean", "Census.lean"], cwd=compiled_package,
        capture_output=True, text=True, encoding="utf-8", check=False, timeout=120,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    expected = {
        "HigherCategoryTheory." + name
        for name in re.findall(r"^#print axioms (\S+)", (PACKAGE / "Census.lean").read_text(encoding="utf-8"), re.M)
    }
    assert len(expected) == 57
    check_census(result.stdout, expected)


@pytest.mark.parametrize("proof", ["sorry", "auditAssumption"])
def test_compiled_untrusted_axiom_is_rejected(
    compiled_package: Path, tmp_path: Path, proof: str,
) -> None:
    probe = tmp_path / "AxiomProbe.lean"
    probe.write_text(
        "import Master\nnamespace HigherCategoryTheory\n"
        "axiom auditAssumption : False\n"
        f"theorem auditProbe : False := {proof}\n"
        "#print axioms auditProbe\nend HigherCategoryTheory\n",
        encoding="utf-8",
    )
    result = subprocess.run(
        ["lake", "env", "lean", str(probe)], cwd=compiled_package,
        capture_output=True, text=True, encoding="utf-8", check=False, timeout=120,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    with pytest.raises(AssertionError):
        check_census(result.stdout, {"HigherCategoryTheory.auditProbe"})


def test_missing_census_output_is_rejected() -> None:
    with pytest.raises(AssertionError):
        check_census("", {"HigherCategoryTheory.cartesian_pentagon_theorem"})


def test_hct_census_has_no_attestation_string() -> None:
    text = (PACKAGE / "Census.lean").read_text(encoding="utf-8")
    assert "censusAttestation" not in text
    assert re.findall(r"^def \w+ : String", text, re.M) == []
    assert len(re.findall(r"^#print axioms ", text, re.M)) == 57
