import copy
import itertools
import json
from pathlib import Path
import unittest
from witnessed_decisions.core import solve, fixed_cost, sufficient, query_sufficient, common, conflicts
from witnessed_decisions.checker import check, replay
from witnessed_decisions.demo import load_fixture, task_switch
from witnessed_decisions.intuition import comparison


class FiniteTests(unittest.TestCase):
    def setUp(self):
        self.f = load_fixture()

    def test_reverse_countermodels_and_receipts(self):
        data = json.loads(Path("fixtures/presentations.json").read_text())
        models = data["models"]
        self.assertEqual(models["M0"]["A_observes_B"], models["M1"]["A_observes_B"])
        self.assertNotEqual(models["M0"]["B_observes_A"]["audit"], models["M1"]["B_observes_A"]["audit"])
        for label, count in [("independent", 1), ("irrelevant", 2)]:
            r = data["receipts"][label]
            surviving = [m for m in models if models[m][r["direction"]][r["context"]] == r["outcome"]]
            self.assertEqual(len(surviving), count)

    def test_fiber_criterion_exhaustive_policy_enumeration(self):
        cases = 0
        # 0..3 presentations; 2 labels; all 4 subsets of 2 actions, including empty.
        subsets = [set(), {0}, {1}, {0, 1}]
        for n in range(4):
            for labels in itertools.product(range(2), repeat=n):
                q = dict(enumerate(labels))
                for sets in itertools.product(subsets, repeat=n):
                    actions = dict(enumerate(sets))
                    exists = any(all(policy[q[p]] in actions[p] for p in q)
                                 for policy in itertools.product(range(2), repeat=2))
                    self.assertEqual(bool(sufficient(q, actions)), exists)
                    cases += 1
        self.assertEqual(cases, 585)

    def test_pairwise_misses_triple(self):
        for pair in itertools.combinations(self.f["models"], 2):
            self.assertTrue(common(self.f, pair))
        self.assertEqual(conflicts(self.f), [("m1", "m2", "m3")])

    def test_exact_costs_fixed_and_adaptive(self):
        for target, cost in [("action", 1), ("identity", 11)]:
            r = solve(self.f, cost, target)
            self.assertEqual(r["worst_cost"], cost)
            self.assertEqual(fixed_cost(self.f, target), cost)
            self.assertTrue(check(self.f, r, cost, target))

    def test_budget_and_no_solution_separate(self):
        r = solve(self.f, 0)
        self.assertEqual(r["status"], "unresolved_budget")
        self.assertTrue(check(self.f, r, 0))
        f = copy.deepcopy(self.f)
        f["tests"] = {"constant": {"cost": 1, "outcomes": dict.fromkeys(f["models"], "0")}}
        r = solve(f, 100)
        self.assertEqual(r["status"], "impossible")
        self.assertTrue(check(f, r, 100))
        r["certificate"] = ["m1", "m2"]
        with self.assertRaises(ValueError):
            check(f, r, 100)

    def test_no_mandate_and_receipt_tampering(self):
        r = solve(self.f, 1)
        journal = [{"test": "t1", "outcome": "1", "source": "synthetic-oracle-v1", "context": self.f["context"]}]
        self.assertEqual(replay(self.f, r, journal, [], 1)["status"], "no_action_mandate")
        self.assertEqual(replay(self.f, r, journal, ["c"], 1)["status"], "action_authorized")
        self.assertEqual(replay(self.f, r, [], ["c"], 1)["status"], "pending_observation")
        mutations = [lambda x: x.update(worst_cost=0),
                     lambda x: x["assumptions"].append("invented premise"),
                     lambda x: x["tree"]["children"]["1"].update(models=["m2"]),
                     lambda x: x["tree"]["children"].pop("0"),
                     lambda x: x["tree"]["children"]["1"].update(action="b"),
                     lambda x: x.update(budget=100)]
        for mutate in mutations:
            bad = copy.deepcopy(r)
            mutate(bad)
            with self.assertRaises(ValueError):
                check(self.f, bad, 1)
        with self.assertRaises(ValueError):
            replay(self.f, r, [dict(journal[0], outcome="unknown")], [], 1)

    def test_task_switch_aggregation_and_constant_map(self):
        result = task_switch()
        self.assertEqual(result, {"today_sufficient": True, "tomorrow_sufficient": False,
            "retained_receipt_repairs": True, "individual_x_knows_parity": False,
            "individual_y_knows_parity": False, "joint_knows_parity": True, "constant_knows_parity": False})
        self.assertTrue(query_sufficient({0: 0, 1: 0}, {0: "same", 1: "same"}))

    def test_intuition_shift_and_no_false_pruning(self):
        rows = comparison()["rows"]
        self.assertTrue(any(r.get("valid_for_hidden") is False for r in rows if r["method"] == "cached"))
        for r in rows:
            self.assertLessEqual(r["spent"], 16)
            self.assertIn(r["hidden_for_adjudicator_only"], r["residual"])
            if r["method"] in ("cached_plus_check", "misleading_plus_check", "evidence_directed"):
                self.assertTrue(r.get("valid_for_family", True))
        self.assertTrue(any(r["status"] == "unresolved_budget" for r in rows))

    def test_reject_invalid_model_inputs(self):
        for cost in [0, -1, True, 1.5]:
            f = copy.deepcopy(self.f)
            f["tests"]["t1"]["cost"] = cost
            with self.assertRaises(ValueError):
                solve(f, 1)

    def test_adaptive_can_be_cheaper_than_fixed(self):
        f = copy.deepcopy(self.f)
        f["models"] = ["00", "01", "10", "11"]
        f["actions"] = {m: [m] for m in f["models"]}
        f["tests"] = {
            "root": {"cost": 1, "outcomes": dict(zip(f["models"], ["0", "0", "1", "1"]))},
            "left": {"cost": 1, "outcomes": dict(zip(f["models"], ["0", "1", "0", "0"]))},
            "right": {"cost": 1, "outcomes": dict(zip(f["models"], ["0", "0", "0", "1"]))}}
        self.assertEqual(solve(f, 2)["worst_cost"], 2)
        self.assertEqual(fixed_cost(f), 3)
        self.assertTrue(check(f, solve(f, 2), 2))

    def test_two_state_oracle_against_independent_closed_form(self):
        # All 9 nonempty action assignments and all 16 two-test outcome tables.
        for acts in itertools.product([["a"], ["b"], ["a", "b"]], repeat=2):
            for values in itertools.product(["0", "1"], repeat=4):
                f = copy.deepcopy(self.f)
                f["models"] = ["x", "y"]
                f["actions"] = dict(zip(f["models"], acts))
                f["tests"] = {"u": {"cost": 2, "outcomes": dict(zip(f["models"], values[:2]))},
                              "v": {"cost": 5, "outcomes": dict(zip(f["models"], values[2:]))}}
                candidates = [t["cost"] for t in f["tests"].values() if t["outcomes"]["x"] != t["outcomes"]["y"]]
                expected = 0 if set(acts[0]) & set(acts[1]) else min(candidates, default=None)
                r = solve(f, 10)
                self.assertEqual(r.get("worst_cost"), expected)
                self.assertTrue(check(f, r, 10))


if __name__ == "__main__":
    unittest.main()
