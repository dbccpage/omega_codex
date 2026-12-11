"""Iso tests for this package's iso.py only.

Not a citation of sealed 3/L or 5/F class counts.
"""

from __future__ import annotations

import unittest

from alpha_engine.candidates import Bounds, min_responses
from alpha_engine.iso import class_key, isomorphic, quotient_classes
from alpha_engine.kernel import GENESIS_L, AdmitDatum, AdmitForm, AdmitInst, Regime, replay


class TestIso(unittest.TestCase):
    def test_n_gt_6_raises_rather_than_guessing(self) -> None:
        data = tuple(f"d{i}" for i in range(7))
        a = Regime(data, (), frozenset(), frozenset(), frozenset())
        b = Regime(data, (), frozenset(), frozenset(), frozenset())
        with self.assertRaises(ValueError) as ctx:
            isomorphic(a, b)
        msg = str(ctx.exception).lower()
        self.assertIn("bound", msg)
        self.assertIn("refuse", msg)

    def test_m_gt_4_raises_rather_than_guessing(self) -> None:
        forms = (1, 1, 1, 1, 1)
        a = Regime(("x",), forms, frozenset(), frozenset(), frozenset())
        b = Regime(("x",), forms, frozenset(), frozenset(), frozenset())
        with self.assertRaises(ValueError) as ctx:
            isomorphic(a, b)
        self.assertIn("bound", str(ctx.exception).lower())

    def test_bound_at_six_data_and_four_forms_searches(self) -> None:
        a = Regime(
            tuple(str(i) for i in range(6)),
            (1, 1, 1, 1),
            frozenset(),
            frozenset(),
            frozenset(),
        )
        self.assertTrue(isomorphic(a, a))

    def test_presentation_tokens_are_forgotten(self) -> None:
        a = replay((AdmitDatum("alpha"), AdmitDatum("beta"), AdmitForm(1), AdmitInst(0, (0,))))
        b = replay((AdmitDatum("x"), AdmitDatum("y"), AdmitForm(1), AdmitInst(0, (0,))))
        self.assertNotEqual(a.data, b.data)
        self.assertTrue(isomorphic(a, b))

    def test_form_and_rule_relabel(self) -> None:
        a = Regime(("p", "q"), (1, 2), frozenset(), frozenset({0}), frozenset())
        b = Regime(("p", "q"), (2, 1), frozenset(), frozenset({1}), frozenset())
        self.assertTrue(isomorphic(a, b))
        wrong_rule = Regime(("p", "q"), (2, 1), frozenset(), frozenset({0}), frozenset())
        self.assertFalse(isomorphic(a, wrong_rule))

    def test_quotient_partitions_by_isomorphism_not_class_key(self) -> None:
        base = replay(GENESIS_L)
        req = (0, 1)
        mins = min_responses(base, req, "mu2", Bounds(max_arity=2))
        self.assertIsNotNone(mins)
        assert mins is not None
        keys = {class_key(base, req, d) for d in mins}
        classes = quotient_classes(base, req, mins)
        self.assertGreater(len(keys), 1)
        self.assertEqual(len(classes), 1)
        self.assertGreater(len(keys), len(classes))


if __name__ == "__main__":
    unittest.main()
