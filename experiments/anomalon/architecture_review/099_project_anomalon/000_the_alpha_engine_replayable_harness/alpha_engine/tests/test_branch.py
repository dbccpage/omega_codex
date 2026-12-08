"""Driver A — the Branch Explorer: contracts A1–A5 on the real tie."""

from __future__ import annotations

import unittest

from alpha_engine.branch import ExploreAll, ExploreSubset, explore
from alpha_engine.candidates import Bounds
from alpha_engine.dcnf import check_kind_and_grade
from alpha_engine.engine import attach_branches, evaluate, genesis_f_node, genesis_l_node
from alpha_engine.grades import Grade


class TestBranchExplorer(unittest.TestCase):
    def setUp(self) -> None:
        self.bounds = Bounds(max_arity=2)

    def test_tie_set_is_exactly_layer1_retained_classes(self) -> None:
        ev = attach_branches(evaluate(genesis_l_node(), "mu1", self.bounds))
        res = explore(genesis_l_node(), ExploreAll(), "mu1", self.bounds, node_id="L")
        self.assertEqual(len(res.record.tie_set), len(ev.children))
        self.assertGreater(len(res.record.tie_set), 1)  # it is a tie

    def test_explore_all_selects_the_whole_tie_and_expansions_certify(self) -> None:
        res = explore(genesis_l_node(), ExploreAll(), "mu1", self.bounds, node_id="L")
        self.assertEqual(set(res.record.selected), set(res.record.tie_set))
        self.assertEqual(res.open_, ())
        for _, node in res.expanded:
            self.assertTrue(node.certified())  # A4
            self.assertIsNotNone(node.license)
            assert node.license is not None
            self.assertEqual(node.license.granter, "explore_all")

    def test_census_accounts_for_every_retained_branch(self) -> None:
        res = explore(genesis_l_node(), ExploreAll(), "mu1", self.bounds, node_id="L")
        self.assertEqual(
            len(res.expanded) + len(res.prunes) + len(res.open_), len(res.record.tie_set)
        )

    def test_subset_policy_leaves_unexplored_branches_open_not_dropped(self) -> None:
        res = explore(genesis_f_node(), ExploreSubset((0,)), "mu1", self.bounds, node_id="F")
        self.assertEqual(len(res.record.selected), 1)
        self.assertEqual(len(res.open_), len(res.record.tie_set) - 1)

    def test_record_is_a_declared_choice_at_representation(self) -> None:
        res = explore(genesis_l_node(), ExploreAll(), "mu1", self.bounds)
        self.assertEqual(res.record.kind, "chosen")
        self.assertEqual(res.record.grade, Grade.REPRESENTATION)
        check_kind_and_grade(
            res.record.kind, res.record.grade, res.record.justification, res.record.scope
        )

    def test_downstream_score_is_the_declared_measure(self) -> None:
        res = explore(genesis_l_node(), ExploreAll(), "mu1", self.bounds)
        for _, score in res.record.downstream_score:
            names = [name for name, _ in score]
            self.assertEqual(names, ["separates", "leftover_collapsed_pairs"])


if __name__ == "__main__":
    unittest.main()
