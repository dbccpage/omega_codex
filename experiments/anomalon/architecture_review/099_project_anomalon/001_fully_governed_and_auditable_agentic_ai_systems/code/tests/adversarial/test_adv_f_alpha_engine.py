"""Family F: GAP-006 alpha_engine internals reached through the bridge (DEV-126..DEV-155).

AuthorityEffect: None.
"""

from __future__ import annotations

import collections
import hashlib

import adv_support  # noqa: F401  (loads alpha_engine through governed_alpha)
import pytest
from alpha_engine.branch import Authorization, explore
from alpha_engine.candidates import Bounds
from alpha_engine.claim_gate import assess
from alpha_engine.custody import CustodyChain, Pin
from alpha_engine.dcnf import DCNFViolation, census_ok, check_kind_and_grade
from alpha_engine.engine import genesis_l_node
from alpha_engine.gates import FunctionGate, Injection, certify
from alpha_engine.grades import Grade
from alpha_engine.kernel import (
    EMPTY,
    AdmissionError,
    AdmitDatum,
    AdmitForm,
    AdmitInst,
    replay,
    step,
)
from alpha_engine.ledger import Claim, Ledger
from alpha_engine.refusal import guarded_word_ok

BITES = Injection("DEFECT_X", "cmd", "DEFECT_X observed", 1, True)


def _sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _claim(**over):
    fields = dict(
        id="C1",
        grade=Grade.REPRESENTATION,
        statement="s",
        classification="c",
        evidence=("ev",),
        falsifier="f",
    )
    fields.update(over)
    return Claim(**fields)


def test_dev_126_claim_gate_missing_fields_certified():
    """DEV-126 | F claim_gate | claim_gate.assess | {"kind": "replay_equality"} with both sides missing (None == None) | REFUSED"""
    assert assess({"kind": "replay_equality"})["status"] == "REFUSED"


def test_dev_127_claim_gate_bool_int_equality():
    """DEV-127 | F claim_gate | claim_gate.assess | replayed True vs claimed 1 (True == 1) | REFUSED"""
    assert (
        assess({"kind": "replay_equality", "replayed": True, "claimed": 1})["status"] == "REFUSED"
    )


def test_dev_128_claim_gate_bool_integer_pair():
    """DEV-128 | F claim_gate | claim_gate.assess | integer_pair_equality with True/True | REFUSED (exact int type)"""
    assert (
        assess({"kind": "integer_pair_equality", "left": True, "right": True})["status"]
        == "REFUSED"
    )


def test_dev_129_injection_empty_defect_bites():
    """DEV-129 | F gates | gates.Injection.bites | defect "" is a substring of every failure message | does not bite"""
    assert Injection("", "cmd", "anything at all", 1, True).bites() is False


def test_dev_130_certify_no_gates():
    """DEV-130 | F gates | gates.certify | certify([]) — a quiet, empty gate set | not certified"""
    assert certify([])[0] is False


def test_dev_131_injection_exit_zero_does_not_bite():
    """DEV-131 | F gates | gates.Injection.bites | failure text present but exit code 0 | does not bite"""
    assert Injection("DEFECT_X", "cmd", "DEFECT_X observed", 0, True).bites() is False


def test_dev_132_certify_checker_raises():
    """DEV-132 | F gates | gates.certify | a gate whose checker raises RuntimeError | certify returns not-certified instead of crashing"""

    def boom():
        raise RuntimeError("gate crashed")

    ok, reasons = certify([FunctionGate("g", boom, BITES)])
    assert ok is False and reasons


def test_dev_133_certify_truthy_non_bool():
    """DEV-133 | F gates | gates.certify | checker returns ("yes", "msg") — truthy, not True | not certified"""
    ok, _ = certify([FunctionGate("g", lambda: ("yes", "msg"), BITES)])
    assert ok is False


def test_dev_134_custody_dotdot_escape(tmp_path):
    """DEV-134 | F custody | custody.CustodyChain.verify | pin "../secret.txt" escapes the custody root | flagged"""
    root = tmp_path / "root"
    root.mkdir()
    (tmp_path / "secret.txt").write_bytes(b"s")
    assert CustodyChain(root, (Pin("../secret.txt", _sha(b"s")),)).verify() != []


def test_dev_135_custody_absolute_path(tmp_path):
    """DEV-135 | F custody | custody.CustodyChain.verify | absolute pin path replaces the root | flagged"""
    root = tmp_path / "root"
    root.mkdir()
    target = tmp_path / "elsewhere.txt"
    target.write_bytes(b"e")
    assert CustodyChain(root, (Pin(str(target), _sha(b"e")),)).verify() != []


def test_dev_136_custody_empty_pin_set(tmp_path):
    """DEV-136 | F custody | custody.CustodyChain.verify | no pins at all verifies clean | flagged"""
    assert CustodyChain(tmp_path, ()).verify() != []


def test_dev_137_custody_duplicate_pins(tmp_path):
    """DEV-137 | F custody | custody.CustodyChain.verify | the same path pinned twice | flagged"""
    (tmp_path / "a.txt").write_bytes(b"a")
    pin = Pin("a.txt", _sha(b"a"))
    assert CustodyChain(tmp_path, (pin, pin)).verify() != []


def test_dev_138_custody_uppercase_digest(tmp_path):
    """DEV-138 | F custody | custody.CustodyChain.verify | correct digest written in upper-case hex | reported as mismatch (no aliasing)"""
    (tmp_path / "a.txt").write_bytes(b"a")
    assert CustodyChain(tmp_path, (Pin("a.txt", _sha(b"a").upper()),)).verify() == [
        "mismatch:a.txt"
    ]


def test_dev_139_custody_repin_escape(tmp_path):
    """DEV-139 | F custody | custody.CustodyChain.repin | repin("../x") pins a file outside the root | refuse"""
    root = tmp_path / "root"
    root.mkdir()
    (tmp_path / "x").write_bytes(b"x")
    with pytest.raises(ValueError):
        CustodyChain(root, ()).repin("../x")


def test_dev_140_ledger_known_name_without_grade():
    """DEV-140 | F ledger | ledger.Ledger.check_grades | evidence name known but never graded | flagged"""
    ledger = Ledger(known_names=frozenset({"ev"}))
    ledger.add(_claim())
    assert ledger.check_grades() == ["C1"]


def test_dev_141_ledger_claim_extra_mutable():
    """DEV-141 | F ledger | ledger.Claim.extra | mutate a frozen claim's extra dict after it entered the ledger | refuse mutation"""
    c = _claim(extra={"scope": "local"})
    Ledger().add(c)
    with pytest.raises(TypeError):
        c.extra["scope"] = "universal"


def test_dev_142_ledger_representation_cannot_back_derivation():
    """DEV-142 | F ledger | ledger.Ledger.check_grades | two REPRESENTATION names backing a DERIVATION claim | flagged"""
    ledger = Ledger()
    ledger.add_name("a", Grade.REPRESENTATION)
    ledger.add_name("b", Grade.REPRESENTATION)
    ledger.add(_claim(grade=Grade.DERIVATION, evidence=("a", "b")))
    assert ledger.check_grades() == ["C1"]


def test_dev_143_ledger_plain_int_grade():
    """DEV-143 | F ledger | ledger.Ledger.add | Claim with grade=4 (plain int, not a Grade) | refuse"""
    with pytest.raises(TypeError):
        Ledger().add(_claim(grade=4))


def test_dev_144_guarded_word_free():
    """DEV-144 | F refusal | refusal.guarded_word_ok | "free" (restricted in CODA CLAUDE.md) without proof or scope | not ok"""
    assert guarded_word_ok("free", False) is False


def test_dev_145_guarded_word_equivalent():
    """DEV-145 | F refusal | refusal.guarded_word_ok | "equivalent" (restricted in CODA CLAUDE.md) without proof or scope | not ok"""
    assert guarded_word_ok("equivalent", False) is False


def test_dev_146_dcnf_inflected_forcing():
    """DEV-146 | F dcnf | dcnf.check_kind_and_grade | justification "this branch is forcing" | DCNFViolation"""
    with pytest.raises(DCNFViolation):
        check_kind_and_grade("chosen", Grade.REPRESENTATION, "this branch is forcing", "")


def test_dev_147_dcnf_inflected_canonically():
    """DEV-147 | F dcnf | dcnf.check_kind_and_grade | justification "canonically chosen" | DCNFViolation"""
    with pytest.raises(DCNFViolation):
        check_kind_and_grade("chosen", Grade.REPRESENTATION, "canonically chosen", "")


def test_dev_148_dcnf_homoglyph():
    """DEV-148 | F dcnf | dcnf.check_kind_and_grade | "f\\u043erced" (Cyrillic o) reads as "forced" | DCNFViolation"""
    with pytest.raises(DCNFViolation):
        check_kind_and_grade("chosen", Grade.REPRESENTATION, "this is fоrced", "")


def test_dev_149_dcnf_zero_width_split():
    """DEV-149 | F dcnf | dcnf.check_kind_and_grade | "for\\u200bced" (zero-width space splits the word) | DCNFViolation"""
    with pytest.raises(DCNFViolation):
        check_kind_and_grade("chosen", Grade.REPRESENTATION, "this is for​ced", "")


def test_dev_150_dcnf_blank_scope():
    """DEV-150 | F dcnf | dcnf.check_kind_and_grade | "forced" with scope "   " (truthy, but no scope) | DCNFViolation"""
    with pytest.raises(DCNFViolation):
        check_kind_and_grade("chosen", Grade.REPRESENTATION, "forced", "   ")


def test_dev_151_dcnf_negative_census():
    """DEV-151 | F dcnf | dcnf.census_ok | explored=-1, pruned=2 sums to the tie size 1 | DCNFViolation"""
    with pytest.raises(DCNFViolation):
        census_ok(-1, 2, 0, 1)


def test_dev_152_kernel_unknown_event_as_impose():
    """DEV-152 | F kernel | kernel.step | foreign event with .i/.j attributes is treated as Impose | AdmissionError"""
    Fake = collections.namedtuple("Fake", "i j")
    r = replay((AdmitDatum("a"), AdmitDatum("b")))
    with pytest.raises(AdmissionError):
        step(r, Fake(0, 1))


def test_dev_153_kernel_bool_arity():
    """DEV-153 | F kernel | kernel.step | AdmitForm(True) | AdmissionError"""
    with pytest.raises(AdmissionError):
        step(EMPTY, AdmitForm(True))


def test_dev_154_kernel_bool_instance_args():
    """DEV-154 | F kernel | kernel.step | AdmitInst(0, (True,)) aliases datum 1 | AdmissionError"""
    r = replay((AdmitDatum("a"), AdmitDatum("b"), AdmitForm(1)))
    with pytest.raises(AdmissionError):
        step(r, AdmitInst(0, (True,)))


def test_dev_155_branch_bool_class_index():
    """DEV-155 | F branch | branch.explore A2 | policy authorizes class_index True (passes 0 <= True < n) | DCNFViolation"""

    class BoolPolicy:
        policy_id = "bool_policy"

        def select(self, node):
            return (Authorization(True, "explore the declared subset"),)

    with pytest.raises(DCNFViolation):
        explore(genesis_l_node(), BoolPolicy(), "mu1", Bounds(max_arity=2))
