from __future__ import annotations

import unittest

from alpha_engine.candidates import Bounds
from alpha_engine.engine import (
    EvalResult,
    License,
    apply_authorized,
    attach_branches,
    closure_pairs,
    evaluate,
    genesis_f_node,
    genesis_l_node,
    propose_untrusted,
    record_supply,
)
from alpha_engine.iso import isomorphic
from alpha_engine.kernel import Impose
from alpha_engine.observe import collapsed_pairs, separable
from alpha_engine.run import demonstration


class TestEngine(unittest.TestCase):
    def test_evaluation_does_not_admit(self) -> None:
        node = genesis_l_node()
        ev = evaluate(node, "mu1", Bounds(2))
        self.assertEqual(ev.regime, node.regime)

    def test_unauthorized_apply_none(self) -> None:
        node = attach_branches(evaluate(genesis_l_node(), "mu2", Bounds(2)))
        child = node.children[0]
        out = apply_authorized(child, License(False, "test", "unary", 0))
        self.assertIsNone(out)
        self.assertEqual(child.regime.data, genesis_l_node().regime.data)

    def test_denied_license_does_not_write_node_license(self) -> None:
        node = attach_branches(evaluate(genesis_l_node(), "mu2", Bounds(2)))
        child = node.children[0]
        self.assertIsNone(child.license)
        out = apply_authorized(child, License(False, "test", "unary", 0))
        self.assertIsNone(out)
        self.assertIsNone(child.license)
        neg = apply_authorized(child, License(True, "test", "unary", -1))
        self.assertIsNone(neg)
        self.assertIsNone(child.license)

    def test_licensed_unary_separates_and_replays(self) -> None:
        node = attach_branches(evaluate(genesis_l_node(), "mu2", Bounds(2)))
        child = node.children[0]
        out = apply_authorized(child, License(True, "test", "unary", 0))
        self.assertIsNotNone(out)
        assert out is not None
        self.assertTrue(out.certified())
        self.assertTrue(separable(out.regime, 0, 1))
        self.assertEqual(out.status, "separated")
        self.assertEqual(collapsed_pairs(out.regime), ())
        self.assertEqual(closure_pairs(out.regime, supply_enabled=False), ())

    def test_mu1_branches_retained(self) -> None:
        node = attach_branches(evaluate(genesis_l_node(), "mu1", Bounds(2)))
        self.assertGreaterEqual(len(node.children), 2)
        self.assertTrue(all(c.regime == node.regime for c in node.children))

    def test_untrusted_proposal_inert(self) -> None:
        node = genesis_l_node()
        p = propose_untrusted(node, "all reality follows from the seed")
        self.assertEqual(p.regime, node.regime)
        self.assertEqual(p.proposals[-1].kind, "untrusted_text")

    def test_supply_record_inert(self) -> None:
        node = genesis_l_node()
        s = record_supply(node, "<fresh>")
        self.assertEqual(s.regime, node.regime)
        self.assertEqual(s.history[-1].token, "<fresh>")  # type: ignore[attr-defined]

    def test_unique_delta_not_auto_applied(self) -> None:
        ev = evaluate(genesis_l_node(), "mu2", Bounds(2))
        assert ev.eval_result is not None
        self.assertEqual(len(ev.eval_result.classes), 1)
        self.assertEqual(ev.regime, genesis_l_node().regime)

    def test_closure_refuses_to_supply(self) -> None:
        with self.assertRaises(ValueError):
            closure_pairs(genesis_l_node().regime, supply_enabled=True)

    def test_evaluate_returns_eval_result_not_partial_decide_grade(self) -> None:
        ev = evaluate(genesis_l_node(), "mu2", Bounds(2))
        self.assertIsInstance(ev.eval_result, EvalResult)
        self.assertFalse(hasattr(ev.eval_result, "unique_delta"))
        self.assertEqual(ev.history, genesis_l_node().history)
        self.assertIsNone(ev.license)

    def test_negative_target_class_refuses(self) -> None:
        node = attach_branches(evaluate(genesis_l_node(), "mu2", Bounds(2)))
        out = apply_authorized(node.children[0], License(True, "test", "unary", -1))
        self.assertIsNone(out)

    def test_mu2_unique_class_without_license_not_applied(self) -> None:
        ev = evaluate(genesis_l_node(), "mu2", Bounds(2))
        assert ev.eval_result is not None
        self.assertEqual(len(ev.eval_result.classes), 1)
        self.assertIsNone(ev.license)
        self.assertEqual(ev.regime, genesis_l_node().regime)
        branched = attach_branches(ev)
        self.assertIsNone(
            apply_authorized(branched.children[0], License(False, "test", "unary", 0))
        )

    def test_target_class_is_not_a_tie_selector(self) -> None:
        node = attach_branches(evaluate(genesis_l_node(), "mu1", Bounds(2)))
        self.assertGreaterEqual(len(node.children), 2)
        c0, c1 = node.children[0], node.children[1]
        applied_c0_idx0 = apply_authorized(c0, License(True, "test", "s", 0))
        applied_c0_idx1 = apply_authorized(c0, License(True, "test", "s", 1))
        applied_c1 = apply_authorized(c1, License(True, "test", "s", 1))
        self.assertIsNotNone(applied_c0_idx0)
        self.assertIsNotNone(applied_c0_idx1)
        self.assertIsNotNone(applied_c1)
        assert applied_c0_idx0 is not None
        assert applied_c0_idx1 is not None
        assert applied_c1 is not None
        self.assertEqual(applied_c0_idx0.regime, applied_c0_idx1.regime)
        self.assertFalse(isomorphic(applied_c0_idx0.regime, applied_c1.regime))

    def test_f_evaluation_does_not_admit(self) -> None:
        node = genesis_f_node()
        self.assertEqual(node.requirement, (1, 2))
        ev = evaluate(node, "mu1", Bounds(2))
        self.assertEqual(ev.regime, node.regime)

    def test_f_mu1_branches_retained(self) -> None:
        node = attach_branches(evaluate(genesis_f_node(), "mu1", Bounds(2)))
        self.assertGreaterEqual(len(node.children), 2)
        self.assertTrue(all(c.regime == node.regime for c in node.children))

    def test_f_licensed_unary_leaves_leftover_pairs(self) -> None:
        node = attach_branches(evaluate(genesis_f_node(), "mu2", Bounds(2)))
        child = node.children[0]
        denied = apply_authorized(child, License(False, "test", "unary", 0))
        self.assertIsNone(denied)
        out = apply_authorized(child, License(True, "test", "unary", 0))
        self.assertIsNotNone(out)
        assert out is not None
        self.assertTrue(out.certified())
        self.assertTrue(separable(out.regime, 1, 2))
        leftover = collapsed_pairs(out.regime)
        self.assertNotEqual(leftover, ())
        self.assertEqual(out.requirement, (1, 2))
        for pair in leftover:
            self.assertNotIn(pair, out.regime.reqs)
        impose_count = sum(1 for e in out.history if isinstance(e, Impose))
        self.assertEqual(impose_count, 1)

    def test_demonstration_records_local_f_counts_and_leftovers(self) -> None:
        payload = demonstration()
        self.assertEqual(payload["reading_F_collapsed_pairs"], [[0, 1], [0, 2], [1, 2]])
        self.assertEqual(payload["reading_F_mu1_class_count_local_grammar"], 2)
        self.assertEqual(payload["reading_F_mu2_class_count_local_grammar"], 1)
        self.assertTrue(payload["reading_F_leftover_pairs_need_not_be_empty"])
        self.assertNotEqual(payload["reading_F_post_license_leftover_pairs"], [])
        self.assertEqual(payload["reading_F_requirement_after_license"], [1, 2])
        self.assertTrue(payload["reading_L_mu1_class_count_local_grammar"] >= 2)
        self.assertEqual(payload["reading_L_mu2_class_count_local_grammar"], 1)


if __name__ == "__main__":
    unittest.main()
