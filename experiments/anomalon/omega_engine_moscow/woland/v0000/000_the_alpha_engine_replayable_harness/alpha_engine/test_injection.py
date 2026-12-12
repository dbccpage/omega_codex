"""Each harness checker is proved by seeding the defect it exists to catch."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from alpha_engine.candidates import Bounds
from alpha_engine.claim_gate import assess
from alpha_engine.custody import CustodyChain, Pin, sha256_bytes
from alpha_engine.engine import (
    License,
    apply_authorized,
    attach_branches,
    closure_pairs,
    evaluate,
    genesis_l_node,
)
from alpha_engine.gates import FunctionGate, Injection, certify
from alpha_engine.grades import Grade, supports
from alpha_engine.iso import isomorphic
from alpha_engine.kernel import (
    EMPTY,
    AdmissionError,
    AdmitDatum,
    AdmitForm,
    Impose,
    Regime,
    replay,
    step,
)
from alpha_engine.ledger import Claim, Ledger
from alpha_engine.observe import collapsed_pairs, separable


class TestInjection(unittest.TestCase):
    def test_grade_inflation_is_named(self) -> None:
        led = Ledger()
        led.add_name("receipt_only", Grade.REPRESENTATION)
        led.add(
            Claim(
                "AE-PROBE-GRADE",
                Grade.DERIVATION,
                "s",
                "c",
                ("receipt_only",),
                "f",
            )
        )
        bad = led.check_grades()
        self.assertEqual(bad, ["AE-PROBE-GRADE"])
        self.assertFalse(supports(Grade.REPRESENTATION, Grade.DERIVATION))
        recovered = Ledger()
        recovered.add_name("supply_no_op", Grade.DERIVATION)
        recovered.add(
            Claim(
                "AE-PROBE-GRADE",
                Grade.DERIVATION,
                "s",
                "c",
                ("supply_no_op",),
                "f",
            )
        )
        self.assertEqual(recovered.check_grades(), [])

    def test_ledger_missing_name_is_named(self) -> None:
        led = Ledger()
        led.add(Claim("AE-PROBE", Grade.REPRESENTATION, "s", "c", ("zzz_probe",), "f"))
        bad = led.check_evidence_resolves()
        self.assertEqual(bad, ["AE-PROBE:zzz_probe"])
        recovered = Ledger()
        recovered.add_name("test_kernel.py", Grade.REPRESENTATION)
        recovered.add(
            Claim(
                "AE-PROBE",
                Grade.REPRESENTATION,
                "s",
                "c",
                ("test_kernel.py",),
                "f",
            )
        )
        self.assertEqual(recovered.check_evidence_resolves(), [])

    def test_custody_drift_names_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "pin.txt").write_bytes(b"clean\n")
            digest = sha256_bytes(b"clean\n")
            (root / "pin.txt").write_bytes(b"dirty\n")
            bad = CustodyChain(root, (Pin("pin.txt", digest),)).verify()
            self.assertEqual(bad, ["mismatch:pin.txt"])
            (root / "pin.txt").write_bytes(b"clean\n")
            self.assertEqual(CustodyChain(root, (Pin("pin.txt", digest),)).verify(), [])

    def test_unauthorized_apply_named(self) -> None:
        node = attach_branches(evaluate(genesis_l_node(), "mu2", Bounds(2)))
        child = node.children[0]
        out = apply_authorized(node.children[0], License(False, "probe", "s", 0))
        self.assertIsNone(out)
        self.assertEqual(child.regime, genesis_l_node().regime)
        self.assertIsNone(child.license)
        recovered = apply_authorized(child, License(True, "probe", "s", 0))
        self.assertIsNotNone(recovered)
        assert recovered is not None
        self.assertTrue(separable(recovered.regime, 0, 1))
        self.assertIsNotNone(recovered.license)

    def test_reality_schema_named(self) -> None:
        result = assess({"kind": "all_reality_derived"})
        self.assertEqual(result["status"], "REFUSED")
        self.assertIn("No checker", result["reason"])
        recovered = assess({"kind": "integer_pair_equality", "left": 0, "right": 0})
        self.assertEqual(recovered["status"], "CERTIFIED")

    def test_injection_admit_form_zero_names_arity_and_recovers(self) -> None:
        with self.assertRaises(AdmissionError) as ctx:
            step(EMPTY, AdmitForm(0))
        self.assertIn("arity", str(ctx.exception).lower())
        recovered = step(EMPTY, AdmitForm(1))
        self.assertEqual(recovered.forms, (1,))

    def test_injection_impose_oob_names_requirement_and_recovers(self) -> None:
        r = replay((AdmitDatum("a"), AdmitDatum("b")))
        with self.assertRaises(AdmissionError) as ctx:
            step(r, Impose(0, 2))
        self.assertIn("out of range", str(ctx.exception))
        recovered = step(r, Impose(0, 1))
        self.assertIn((0, 1), recovered.reqs)

    def test_injection_iso_bound_names_bound_and_recovers(self) -> None:
        data = tuple(f"d{i}" for i in range(7))
        huge = Regime(data, (), frozenset(), frozenset(), frozenset())
        with self.assertRaises(ValueError) as ctx:
            isomorphic(huge, huge)
        self.assertIn("bound", str(ctx.exception).lower())
        small = replay((AdmitDatum("a"), AdmitDatum("b")))
        self.assertTrue(isomorphic(small, small))

    def test_injection_closure_pairs_supply_enabled_names_supply_and_recovers(
        self,
    ) -> None:
        regime = genesis_l_node().regime
        with self.assertRaises(ValueError) as ctx:
            closure_pairs(regime, supply_enabled=True)
        self.assertIn("supply", str(ctx.exception).lower())
        self.assertEqual(closure_pairs(regime, supply_enabled=False), collapsed_pairs(regime))

    def test_injection_conjecture_schema_must_not_become_certified(self) -> None:
        result = assess({"kind": "conjecture", "claimed_status": "CERTIFIED"})
        self.assertEqual(result["status"], "CONJECTURE")
        self.assertNotEqual(result["status"], "CERTIFIED")
        recovered = assess({"kind": "integer_pair_equality", "left": 1, "right": 1})
        self.assertEqual(recovered["status"], "CERTIFIED")

    def test_injection_quiet_function_gate_without_biting_injection(self) -> None:
        quiet = FunctionGate(
            "quiet_probe",
            lambda: (True, "ok"),
            Injection("quiet-defect", "run", "passed", 0, True),
        )
        ok, reasons = certify([quiet])
        self.assertFalse(ok)
        self.assertTrue(any("injection" in r for r in reasons))
        biting = FunctionGate(
            "bite_probe",
            lambda: (True, "ok"),
            Injection(
                "quiet-defect",
                "inject",
                "FAIL named quiet-defect",
                1,
                True,
            ),
        )
        recovered, recovered_reasons = certify([biting])
        self.assertTrue(recovered)
        self.assertEqual(recovered_reasons, [])


if __name__ == "__main__":
    unittest.main()
