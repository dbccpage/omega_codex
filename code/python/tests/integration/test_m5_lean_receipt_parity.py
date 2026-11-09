"""Integration test for Lean 4 execution receipt parity across M5 modules.

AuthorityEffect: None; exact constructive verification.
"""

from pathlib import Path
import pytest

from wdp.standalone_calculi import audit_lean_axiom_file

ROOT = Path(__file__).resolve().parents[4]
LEAN_DIR = ROOT / "lean4" / "WitnessedDifference"


def test_lean_m5_module_axioms_parity():
    # Audit newly ported/authored M5 modules
    target_files = [
        "AmplitudeBridge.lean",
        "ComponentCompletion.lean",
        "ComponentRepair.lean",
        "ComponentReports.lean",
        "ComponentQuantum.lean",
        "ComplexGrowth.lean",
        "GuardedChainTransport.lean",
        "PresentationCompletion.lean",
        "PresentationDuality.lean",
        "ProtectedCharacterQuotient.lean",
        "DyadicCompactOpen.lean",
    ]
    for fname in target_files:
        fpath = LEAN_DIR / fname
        assert fpath.is_file(), f"Missing Lean file {fpath}"
        res = audit_lean_axiom_file(fpath)
        assert res.is_ok, f"Module {fname} failed axiom audit: {res.message}"
        rep = res.value
        assert rep.allowed_axioms_only is True
        assert rep.sorries_found == 0
