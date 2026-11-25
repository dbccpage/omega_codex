"""Falsifying tests for TregSupervisor boundaries, ResidualTracker, DeliberationReceipt, Inventory, and CLI."""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import io
import json
import pathlib
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

_CODE_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

from pfp_operads import (
    AuthorityLevel,
    CANONICAL_COLOURS,
    CheckedFalsePositive,
    Colour,
    ContractivityStatus,
    DeliberationReceipt,
    Ok,
    Refusal,
    RefusalCode,
    RegistryStatus,
    ResidualTracker,
    Terms,
    TregSupervisor,
    load_inventory_file,
    make_exact_fraction,
    parse_inventory_dict,
    sha256_canonical,
    verify_receipt,
)
from pfp_operads.cli import main as cli_main


def _fp(op: str, tag: str) -> CheckedFalsePositive:
    res = CheckedFalsePositive.create(
        target_operation=op,
        subject_sha256=sha256_canonical({"subj": tag}),
        checker_id="independent_verifier",
        evidence_sha256=sha256_canonical({"ev": tag}),
    )
    assert isinstance(res, Ok)
    return res.value


class TestTregResidualReceiptsInventory(unittest.TestCase):
    def test_treg_exact_boundaries(self) -> None:
        # 1. N=2 with 2/2 (100% FP) stays BLOCKING_GATE (sample floor N >= 3)
        sup_a = TregSupervisor(tau_threshold=Fraction(2, 5), min_suppressions=3)
        for tag in ("a1", "a2"):
            r = sup_a.record_step("op_a", True, False, false_positive=_fp("op_a", tag), learned_detector=True)
            self.assertIsInstance(r, Ok)
        self.assertEqual(sup_a.authority_level("op_a"), AuthorityLevel.BLOCKING_GATE)
        self.assertFalse(sup_a.is_downgraded("op_a"))

        # 2. N=3 with 1/3 (33.3% FP < 40%) stays BLOCKING_GATE
        sup_b = TregSupervisor(tau_threshold=Fraction(2, 5), min_suppressions=3)
        sup_b.record_step("op_b", True, True, learned_detector=True)
        sup_b.record_step("op_b", True, True, learned_detector=True)
        r_b = sup_b.record_step("op_b", True, False, false_positive=_fp("op_b", "b1"), learned_detector=True)
        self.assertIsInstance(r_b, Ok)
        assert isinstance(r_b, Ok)
        self.assertEqual(r_b.value.toxicity, Fraction(1, 3))
        self.assertEqual(r_b.value.authority_level, AuthorityLevel.BLOCKING_GATE)

        # 3. N=5 with 2/5 (exact 40% boundary) stays BLOCKING_GATE (strict > tau)
        sup_c = TregSupervisor(tau_threshold=Fraction(2, 5), min_suppressions=3)
        for _ in range(3):
            sup_c.record_step("op_c", True, True, learned_detector=True)
        sup_c.record_step("op_c", True, False, false_positive=_fp("op_c", "c1"), learned_detector=True)
        r_c = sup_c.record_step("op_c", True, False, false_positive=_fp("op_c", "c2"), learned_detector=True)
        self.assertIsInstance(r_c, Ok)
        assert isinstance(r_c, Ok)
        self.assertEqual(r_c.value.toxicity, Fraction(2, 5))
        self.assertEqual(r_c.value.authority_level, AuthorityLevel.BLOCKING_GATE)
        self.assertIsNone(r_c.value.receipt)

        # 4. N=5 with 3/5 (60% > 40%): crosses > 2/5 at step 4 (2/4 = 1/2) and remains DIAGNOSTIC_ONLY at 3/5
        sup_d = TregSupervisor(tau_threshold=Fraction(2, 5), min_suppressions=3)
        for _ in range(2):
            sup_d.record_step("op_d", True, True, learned_detector=True)
        r_d3 = sup_d.record_step("op_d", True, False, false_positive=_fp("op_d", "d1"), learned_detector=True)
        self.assertIsInstance(r_d3, Ok)
        assert isinstance(r_d3, Ok)
        self.assertEqual(r_d3.value.authority_level, AuthorityLevel.BLOCKING_GATE)
        r_d4 = sup_d.record_step("op_d", True, False, false_positive=_fp("op_d", "d2"), learned_detector=True)
        self.assertIsInstance(r_d4, Ok)
        assert isinstance(r_d4, Ok)
        self.assertTrue(r_d4.value.downgraded_now)
        self.assertEqual(r_d4.value.authority_level, AuthorityLevel.DIAGNOSTIC_ONLY)
        self.assertIsNotNone(r_d4.value.receipt)
        r_d5 = sup_d.record_step("op_d", True, False, false_positive=_fp("op_d", "d3"), learned_detector=True)
        self.assertIsInstance(r_d5, Ok)
        assert isinstance(r_d5, Ok)
        self.assertEqual(r_d5.value.toxicity, Fraction(3, 5))
        self.assertEqual(r_d5.value.authority_level, AuthorityLevel.DIAGNOSTIC_ONLY)
        self.assertFalse(r_d5.value.downgraded_now)
        rcpt_d = sup_d.receipt_for("op_d")
        self.assertIsNotNone(rcpt_d)
        assert rcpt_d is not None
        self.assertEqual(rcpt_d.authority_effect, "None")

        # 5. N=3 with 2/3 (66.7% > 40%) downgrades immediately on step 3
        sup_e = TregSupervisor(tau_threshold=Fraction(2, 5), min_suppressions=3)
        sup_e.record_step("op_e", True, True, learned_detector=True)
        sup_e.record_step("op_e", True, False, false_positive=_fp("op_e", "e1"), learned_detector=True)
        r_e3 = sup_e.record_step("op_e", True, False, false_positive=_fp("op_e", "e2"), learned_detector=True)
        self.assertIsInstance(r_e3, Ok)
        assert isinstance(r_e3, Ok)
        self.assertTrue(r_e3.value.downgraded_now)
        self.assertEqual(r_e3.value.toxicity, Fraction(2, 3))
        self.assertEqual(r_e3.value.authority_level, AuthorityLevel.DIAGNOSTIC_ONLY)
        self.assertIsNotNone(r_e3.value.receipt)

        # 6. Crossing from exact 2/5 at N=5 to 3/6 = 1/2 at N=6 downgrades on step 6
        r_c6 = sup_c.record_step("op_c", True, False, false_positive=_fp("op_c", "c3"), learned_detector=True)
        self.assertIsInstance(r_c6, Ok)
        assert isinstance(r_c6, Ok)
        self.assertTrue(r_c6.value.downgraded_now)
        self.assertEqual(r_c6.value.toxicity, Fraction(1, 2))
        self.assertEqual(r_c6.value.authority_level, AuthorityLevel.DIAGNOSTIC_ONLY)

    def test_treg_hostile_refusals_and_deduplication(self) -> None:
        sup = TregSupervisor()
        # Protected gate refuses FP regulation
        r_prot = sup.record_step(
            "mandatory_gate",
            True,
            False,
            false_positive=_fp("mandatory_gate", "p1"),
            learned_detector=True,
            protected=True,
        )
        self.assertIsInstance(r_prot, Refusal)
        assert isinstance(r_prot, Refusal)
        self.assertEqual(r_prot.code, RefusalCode.PROTECTED_GATE)

        # Self-checking FP refused
        self_fp = CheckedFalsePositive.create(
            target_operation="op_x",
            subject_sha256="a" * 64,
            checker_id="op_x",
            evidence_sha256="b" * 64,
        )
        self.assertIsInstance(self_fp, Refusal)
        assert isinstance(self_fp, Refusal)
        self.assertEqual(self_fp.code, RefusalCode.INVALID_FALSE_POSITIVE)

        # Bad hex digest refused
        bad_hex = CheckedFalsePositive.create(
            target_operation="op_x",
            subject_sha256="not_hex",
            checker_id="checker",
            evidence_sha256="b" * 64,
        )
        self.assertIsInstance(bad_hex, Refusal)

        # Duplicate subject_sha256 does not double-count
        dup_fp = _fp("op_dup", "same_subject")
        sup.record_step("op_dup", True, False, false_positive=dup_fp, learned_detector=True)
        sup.record_step("op_dup", True, False, false_positive=dup_fp, learned_detector=True)
        r_dup = sup.record_step("op_dup", True, False, false_positive=dup_fp, learned_detector=True)
        self.assertIsInstance(r_dup, Ok)
        assert isinstance(r_dup, Ok)
        self.assertEqual(r_dup.value.sample_count, 1)
        self.assertFalse(sup.is_downgraded("op_dup"))

    def test_residual_tracker_exact_rationals_and_hostile_inputs(self) -> None:
        tracker = ResidualTracker(window_size=3)
        r1 = tracker.record("op1", Fraction(5, 2), Fraction(2, 1))
        r2 = tracker.record("op1", Fraction(2, 1), Fraction(2, 1))
        self.assertEqual(r1, Ok(ContractivityStatus.PROVISIONAL))
        self.assertEqual(r2, Ok(ContractivityStatus.PROVISIONAL))
        r3 = tracker.record("op1", Fraction(2, 1), Fraction(3, 2))
        self.assertEqual(r3, Ok(ContractivityStatus.CONTRACTIVE_OBSERVED))

        # Dilative step flips to NON_CONTRACTIVE
        r4 = tracker.record("op1", Fraction(3, 2), Fraction(7, 4))
        self.assertEqual(r4, Ok(ContractivityStatus.NON_CONTRACTIVE))

        # Reject float, bool, negative value, and zero/negative denominator
        bad_float = tracker.record("op1", 1.5, 1.0)
        self.assertIsInstance(bad_float, Refusal)
        assert isinstance(bad_float, Refusal)
        self.assertEqual(bad_float.code, RefusalCode.INVALID_RATIONAL)

        bad_bool = tracker.record("op1", True, Fraction(1, 2))
        self.assertIsInstance(bad_bool, Refusal)
        self.assertEqual(bad_bool.code, RefusalCode.INVALID_RATIONAL)

        bad_neg = tracker.record("op1", Fraction(-1, 2), Fraction(0, 1))
        self.assertIsInstance(bad_neg, Refusal)
        self.assertEqual(bad_neg.code, RefusalCode.INVALID_RATIONAL)

        for num, den in ((1, 0), (1, -2), (-1, 3)):
            frac_res = make_exact_fraction(num, den, allow_negative=False)
            self.assertIsInstance(frac_res, Refusal)
            assert isinstance(frac_res, Refusal)
            self.assertEqual(frac_res.code, RefusalCode.INVALID_RATIONAL)

    def test_deliberation_receipt_authority_and_tamper_detection(self) -> None:
        bad_auth = DeliberationReceipt.create(
            receipt_id="r-bad",
            op_ids=["lint_code"],
            input_colours=[Colour.CODE],
            output_colour=Colour.AUDIT,
            input_digest="0" * 64,
            inventory_digest="1" * 64,
            tree_digest="2" * 64,
            outcome="OK",
            authority_effect="PROMOTE",
        )
        self.assertIsInstance(bad_auth, Refusal)
        assert isinstance(bad_auth, Refusal)
        self.assertEqual(bad_auth.code, RefusalCode.AUTHORITY_VIOLATION)

        good_res = DeliberationReceipt.create(
            receipt_id="r-good",
            op_ids=["lint_code"],
            input_colours=[Colour.CODE],
            output_colour=Colour.AUDIT,
            input_digest=sha256_canonical({"file": "a.py"}),
            inventory_digest="1" * 64,
            tree_digest="2" * 64,
            outcome="OK",
            terms=Terms(holds_on=("closed_c10",)),
        )
        self.assertIsInstance(good_res, Ok)
        assert isinstance(good_res, Ok)
        rcpt = good_res.value
        self.assertIsInstance(verify_receipt(rcpt), Ok)

        # Tampering digest triggers RECEIPT_TAMPERED
        tampered = replace(rcpt, digest_sha256="f" * 64)
        t_res = verify_receipt(tampered)
        self.assertIsInstance(t_res, Refusal)
        assert isinstance(t_res, Refusal)
        self.assertEqual(t_res.code, RefusalCode.RECEIPT_TAMPERED)

        # Different inputs produce different digests (fixes legacy defect 3)
        good_res_b = DeliberationReceipt.create(
            receipt_id="r-good",
            op_ids=["lint_code"],
            input_colours=[Colour.CODE],
            output_colour=Colour.AUDIT,
            input_digest=sha256_canonical({"file": "b.py"}),
            inventory_digest="1" * 64,
            tree_digest="2" * 64,
            outcome="OK",
            terms=Terms(holds_on=("closed_c10",)),
        )
        assert isinstance(good_res_b, Ok)
        self.assertNotEqual(rcpt.digest_sha256, good_res_b.value.digest_sha256)

    def test_inventory_validation_and_drift_detection(self) -> None:
        valid_inv = {
            "authority_effect": "None",
            "colours": list(CANONICAL_COLOURS),
            "ops": [
                {
                    "capability_slice": "TECHNE",
                    "cost": 1,
                    "inputs": ["Code"],
                    "op_id": "scan_code",
                    "output": "Audit",
                    "polarity": "PLUS",
                    "residual_effect": "unknown",
                    "terms": ["closed_c10"],
                }
            ],
            "schema_version": "pfp.operads.inventory.v0",
            "status": "SETTLED",
        }
        loaded = parse_inventory_dict(valid_inv)
        self.assertIsInstance(loaded, Ok)
        assert isinstance(loaded, Ok)
        self.assertTrue(loaded.value.drift.is_clean)
        self.assertEqual(loaded.value.status, RegistryStatus.SETTLED)

        # PROPOSED status flagged in drift report
        prop_inv = dict(valid_inv, status="PROPOSED")
        prop_loaded = parse_inventory_dict(prop_inv)
        self.assertIsInstance(prop_loaded, Ok)
        assert isinstance(prop_loaded, Ok)
        self.assertFalse(prop_loaded.value.drift.is_clean)

        # Non-C10 colour ('Spec' or 'Claim') refused
        bad_col_inv = dict(valid_inv, colours=list(CANONICAL_COLOURS) + ["Spec"])
        r_col = parse_inventory_dict(bad_col_inv)
        self.assertIsInstance(r_col, Refusal)
        assert isinstance(r_col, Refusal)
        self.assertEqual(r_col.code, RefusalCode.INVALID_COLOUR)

        # File loading roundtrip via stdlib JSON
        with tempfile.TemporaryDirectory() as tmp:
            inv_file = pathlib.Path(tmp) / "inv.json"
            inv_file.write_text(json.dumps(valid_inv), encoding="utf-8")
            from_disk = load_inventory_file(inv_file)
            self.assertIsInstance(from_disk, Ok)

    def test_cli_commands(self) -> None:
        for argv in (
            ["resolve", "--inputs", "Code,State", "--goal", "Receipt"],
            ["verify-tree", "--op-id", "compile_receipt"],
            ["check-treg", "--false-positives", "3", "--total-suppressions", "5"],
            ["emit-receipt", "--inputs", "Code,State", "--goal", "Receipt"],
        ):
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(argv)
            self.assertEqual(rc, 0, msg=f"CLI failed for {argv}: {buf.getvalue()}")
            parsed = json.loads(buf.getvalue())
            self.assertEqual(parsed["authority_effect"], "None")


if __name__ == "__main__":
    unittest.main()
