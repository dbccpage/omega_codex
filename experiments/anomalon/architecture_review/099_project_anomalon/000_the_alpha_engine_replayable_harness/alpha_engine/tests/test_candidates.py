from __future__ import annotations

import unittest

from alpha_engine.candidates import (
    AdmitForm,
    AdmitInst,
    Bounds,
    NewForm,
    NewInst,
    apply_delta,
    delta_events,
    enumerate_form_inst,
    min_responses,
    mu1,
    mu2,
)
from alpha_engine.iso import isomorphic, quotient_classes
from alpha_engine.kernel import GENESIS_F, GENESIS_L, replay
from alpha_engine.observe import separable


class TestCandidates(unittest.TestCase):
    def setUp(self) -> None:
        self.base = replay(GENESIS_L)
        self.req = (0, 1)
        self.bounds = Bounds(max_arity=2)

    def test_mu1_minima_exist_and_cost_two(self) -> None:
        mins = min_responses(self.base, self.req, "mu1", self.bounds)
        self.assertIsNotNone(mins)
        assert mins is not None
        self.assertTrue(all(mu1(d) == 2 for d in mins))
        for d in mins:
            r = apply_delta(self.base, d, self.req)
            self.assertTrue(separable(r, 0, 1))

    def test_mu1_retains_arity_tie(self) -> None:
        mins = min_responses(self.base, self.req, "mu1", self.bounds)
        assert mins is not None
        classes = quotient_classes(self.base, self.req, mins)
        self.assertGreaterEqual(len(classes), 2)

    def test_mu2_unique_class(self) -> None:
        mins = min_responses(self.base, self.req, "mu2", self.bounds)
        assert mins is not None
        self.assertTrue(all(mu2(d)[1] == 1 for d in mins))
        classes = quotient_classes(self.base, self.req, mins)
        self.assertEqual(len(classes), 1)

    def test_endpoint_marks_are_isomorphic(self) -> None:
        mins = min_responses(self.base, self.req, "mu2", self.bounds)
        assert mins is not None
        self.assertGreaterEqual(len(mins), 2)
        r0 = apply_delta(self.base, mins[0], self.req)
        r1 = apply_delta(self.base, mins[1], self.req)
        self.assertTrue(isomorphic(r0, r1))

    def test_enumerate_form_inst_only_newform_newinst_on_endpoints(self) -> None:
        deltas = enumerate_form_inst(self.base, self.req, self.bounds)
        self.assertTrue(deltas)
        i, j = self.req
        for delta in deltas:
            self.assertEqual(len(delta), 2)
            form_item, inst_item = delta
            self.assertIsInstance(form_item, NewForm)
            self.assertIsInstance(inst_item, NewInst)
            assert isinstance(form_item, NewForm)
            assert isinstance(inst_item, NewInst)
            self.assertGreaterEqual(form_item.arity, 1)
            self.assertLessEqual(form_item.arity, self.bounds.max_arity)
            self.assertEqual(len(inst_item.args), form_item.arity)
            self.assertTrue(all(a == inst_item.args[0] for a in inst_item.args))
            self.assertIn(inst_item.args[0], (i, j))

    def test_bounds_has_no_max_items(self) -> None:
        self.assertNotIn("max_items", Bounds.__dataclass_fields__)

    def test_delta_events_targets_newly_added_form(self) -> None:
        events = delta_events((NewForm(2), NewInst((1, 1))), n_forms=4)
        self.assertEqual(events, (AdmitForm(2), AdmitInst(4, (1, 1))))

    def test_f_local_grammar_class_counts_are_this_enumerator(self) -> None:
        base = replay(GENESIS_F)
        req = (1, 2)
        mu1_mins = min_responses(base, req, "mu1", self.bounds)
        mu2_mins = min_responses(base, req, "mu2", self.bounds)
        self.assertIsNotNone(mu1_mins)
        self.assertIsNotNone(mu2_mins)
        assert mu1_mins is not None
        assert mu2_mins is not None
        self.assertEqual(len(quotient_classes(base, req, mu1_mins)), 2)
        self.assertEqual(len(quotient_classes(base, req, mu2_mins)), 1)


if __name__ == "__main__":
    unittest.main()
