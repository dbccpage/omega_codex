from fractions import Fraction
import pytest
from conftest import crucible_path
from omega_engine.verifiers import (RationalIdentityVerifier, AlgebraicVerifier,
    CrucibleVerifier, LeanReplayVerifier, VerifierRegistry)
from omega_engine.errors import Refusal
def test_rational_identity_positive_negative_malformed():
    v=RationalIdentityVerifier()
    assert v.verify("(x+1)**2 == x**2 + 2*x + 1").verdict=="PASS"
    assert v.verify("(x+1)*(x-1) == x**2 - 1").verdict=="PASS"
    assert v.verify("(x+1)**2 == x**2 + 2*x + 2").verdict=="FAIL"  # near miss
    assert v.verify("x/2 + x/3 == 5*x/6").verdict=="PASS"
    assert v.verify("open('f') == 1").verdict=="INCONCLUSIVE"
    assert v.verify("x == ").verdict=="INCONCLUSIVE"
def test_algebraic_positive_negative_malformed():
    v=AlgebraicVerifier()
    # sqrt(2) satisfies t^2-2; 1+sqrt(2) satisfies t^2-2t-1
    assert v.verify(Fraction(0),Fraction(1),2,[-2,0,1]).verdict=="PASS"
    assert v.verify(Fraction(1),Fraction(1),2,[-1,-2,1]).verdict=="PASS"
    assert v.verify(Fraction(0),Fraction(1),2,[-3,0,1]).verdict=="FAIL"
    assert v.verify(Fraction(0),Fraction(1),4,[-4,0,1]).verdict=="INCONCLUSIVE"  # square d
    assert v.verify(0.0,1,2,[-2,0,1]).verdict=="INCONCLUSIVE"  # float refused
def test_crucible_verifier_missing_is_inconclusive(tmp_path):
    v=CrucibleVerifier(crucible_path(),timeout=30)
    assert v.verify(tmp_path/"nope.py").verdict=="INCONCLUSIVE"
    bad=tmp_path/"bad.py"; bad.write_text("import os\n")
    assert v.verify(bad).verdict=="FAIL"
def test_lean_verifier_absent_and_sorry(tmp_path):
    v=LeanReplayVerifier(lean_binary="/nonexistent/lean-xyz")
    v.lean=None  # force absent regardless of host
    f=tmp_path/"T.lean"; f.write_text("theorem t : 1 = 1 := rfl\n")
    assert v.verify(f).verdict=="INCONCLUSIVE"  # never PASS without lean
    f.write_text("theorem t : 1 = 2 := by sorry\n")
    assert v.verify(f).verdict=="FAIL"
    f.write_text("axiom bad : False\n")
    assert v.verify(f).verdict=="FAIL"
    assert v.verify(tmp_path/"missing.lean").verdict=="INCONCLUSIVE"
def test_registry():
    r=VerifierRegistry(); r.register(RationalIdentityVerifier())
    assert r.names()==["rational_identity"]
    with pytest.raises(Refusal): r.register(RationalIdentityVerifier())
    with pytest.raises(Refusal): r.get("nope")
def _stub_lean(tmp_path, body):
    stub=tmp_path/"lean-stub"; stub.write_text("#!/bin/sh\n"+body+"\n"); stub.chmod(0o755)
    return str(stub)
def test_lean_stub_pass_fail_sorryax_missing_binary(tmp_path):
    # stub fixture: exercises PASS/FAIL plumbing only, not real Lean verification
    f=tmp_path/"T.lean"; f.write_text("theorem t : 1 = 1 := rfl\n")
    v=LeanReplayVerifier(lean_binary=_stub_lean(tmp_path,"exit 0"))
    assert v.verify(f).verdict=="PASS"
    v=LeanReplayVerifier(lean_binary=_stub_lean(tmp_path,"echo 'error: type mismatch' >&2; exit 1"))
    assert v.verify(f).verdict=="FAIL"
    v=LeanReplayVerifier(lean_binary=_stub_lean(
        tmp_path,"echo \"'t' depends on axioms: [sorryAx]\"; exit 0"))
    assert v.verify(f).verdict=="FAIL"  # sorryAx output never PASSes
    v=LeanReplayVerifier(lean_binary="/nonexistent/lean-xyz")
    assert v.verify(f).verdict=="INCONCLUSIVE"  # missing binary fails closed, no crash
