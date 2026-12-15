"""Kernel: supply inertia, replay, genesis, six-event refusals."""

from __future__ import annotations

import unittest

from alpha_engine.kernel import (
    EMPTY,
    GENESIS_F,
    GENESIS_L,
    AdmissionError,
    AdmitDatum,
    AdmitForm,
    AdmitInst,
    AdmitRuleAll,
    Impose,
    Supply,
    certify,
    replay,
    step,
)


class TestKernel(unittest.TestCase):
    def test_supply_is_noop(self) -> None:
        self.assertEqual(step(EMPTY, Supply("<>")), EMPTY)

    def test_empty_replay(self) -> None:
        self.assertEqual(replay(()), EMPTY)

    def test_genesis_l(self) -> None:
        r = replay(GENESIS_L)
        self.assertEqual(r.data, ("<a>", "<ab>"))
        self.assertEqual(r.forms, ())
        self.assertTrue(certify(GENESIS_L, r))

    def test_genesis_f_retains_seed(self) -> None:
        r = replay(GENESIS_F)
        self.assertEqual(r.data, ("<>", "<a>", "<ab>"))

    def test_readmit_designates(self) -> None:
        r = step(EMPTY, AdmitDatum("<a>"))
        r2 = step(r, AdmitDatum("<a>"))
        self.assertEqual(r, r2)
        self.assertEqual(len(r2.data), 1)

    def test_bad_arity_refused(self) -> None:
        with self.assertRaises(ValueError):
            step(EMPTY, AdmitForm(0))

    def test_admit_inst_unknown_form(self) -> None:
        r = replay((AdmitDatum("a"),))
        with self.assertRaises(AdmissionError) as ctx:
            step(r, AdmitInst(0, (0,)))
        self.assertIn("unknown form", str(ctx.exception))

    def test_admit_inst_arity_mismatch(self) -> None:
        r = replay((AdmitDatum("a"), AdmitForm(1)))
        with self.assertRaises(AdmissionError) as ctx:
            step(r, AdmitInst(0, (0, 0)))
        self.assertIn("arity", str(ctx.exception))

    def test_admit_inst_args_out_of_range(self) -> None:
        r = replay((AdmitDatum("a"), AdmitForm(1)))
        with self.assertRaises(AdmissionError) as ctx:
            step(r, AdmitInst(0, (1,)))
        self.assertIn("out of range", str(ctx.exception))

    def test_admit_rule_all_unknown_form(self) -> None:
        with self.assertRaises(AdmissionError) as ctx:
            step(EMPTY, AdmitRuleAll(0))
        self.assertIn("unknown form", str(ctx.exception))

    def test_impose_i_ge_j_refused(self) -> None:
        r = replay((AdmitDatum("a"), AdmitDatum("b")))
        with self.assertRaises(AdmissionError):
            step(r, Impose(1, 1))
        with self.assertRaises(AdmissionError):
            step(r, Impose(1, 0))

    def test_impose_j_out_of_range(self) -> None:
        r = replay((AdmitDatum("a"), AdmitDatum("b")))
        with self.assertRaises(AdmissionError) as ctx:
            step(r, Impose(0, 2))
        self.assertIn("out of range", str(ctx.exception))

    def test_admit_datum_readmission_is_noop(self) -> None:
        r = step(EMPTY, AdmitDatum("<a>"))
        r2 = step(r, AdmitDatum("<a>"))
        self.assertEqual(r, r2)
        self.assertEqual(r2.data, ("<a>",))

    def test_certify_nonempty_base_is_this_package_predicate(self) -> None:
        """Non-EMPTY base is this package's extra predicate, not sealed certify."""
        base = replay((AdmitDatum("x"),))
        hist = (AdmitDatum("y"),)
        claimed = replay(hist, base)
        self.assertTrue(certify(hist, claimed, base))
        self.assertFalse(certify(hist, claimed, EMPTY))
        self.assertTrue(certify((), base, base))


if __name__ == "__main__":
    unittest.main()
