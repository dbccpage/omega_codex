import ast
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from concurrent.futures import TimeoutError as FutureTimeoutError
from unittest.mock import Mock

from witnessed_decisions.core import digest
from witnessed_decisions.ranking_tasks import corpus, fingerprint, fit, teacher_examples
from witnessed_decisions.ranking_worker import rank, decode
from witnessed_decisions.ranking_experiment import (
    Oracle,
    Worker,
    execute,
    check_action,
    replay,
    replay_trace,
    ReplayError,
    validate_shared_costs,
)


def toy():
    return {
        "models": ["x", "y"],
        "actions": {"x": ["a"], "y": ["b"]},
        "assumptions": ["synthetic two-state task"],
        "tests": {
            "t0": {"cost": 1, "outcomes": {"x": "0", "y": "1"}},
            "t1": {"cost": 2, "outcomes": {"x": "0", "y": "1"}},
        },
    }


MODEL = {"weights": [0, 1, 0, 0, 0, 0]}


def local_worker(request):
    return {"order": rank(request), "worker_cpu_ns": 0}


class RankingTests(unittest.TestCase):
    def test_real_future_timeout_is_normalized(self):
        worker = Worker.__new__(Worker)
        worker.pool = Mock()
        worker.process = Mock()
        worker.pool.submit.return_value.result.side_effect = FutureTimeoutError()
        with self.assertRaises(TimeoutError):
            worker.read()

    def test_worker_rejects_duplicate_nonfinite_and_invalid_identity_inputs(self):
        for text in ('{"method":"fixed","method":"learned"}', '{"weight":NaN}'):
            with self.assertRaises(ValueError):
                decode(text)
        with self.assertRaises(ValueError):
            rank(
                {
                    "method": "fixed",
                    "weights": MODEL["weights"],
                    "candidates": [{"id": True, "features": [1, 0.1, 0.5, 1, 1, 0.5]}],
                }
            )

    def test_replay_audit_errors_cannot_become_worker_refusals(self):
        task = toy()
        row = execute(task, Oracle(task, "x", 2), "fixed", MODEL, 2, 1024, local_worker)
        replay_trace(task, row, "x", "fixed", MODEL, 2)
        bad = deepcopy(row)
        bad["attempts"][0]["request"]["method"] = "learned"
        with self.assertRaises(ReplayError):
            replay_trace(task, bad, "x", "fixed", MODEL, 2)
        bad = deepcopy(row)
        bad["attempts"][0]["reply"]["order"].reverse()
        with self.assertRaises(ReplayError):
            replay_trace(task, bad, "x", "fixed", MODEL, 2)
        bad = deepcopy(row)
        bad["costs"].pop("validation")
        with self.assertRaises(ValueError):
            replay_trace(task, bad, "x", "fixed", MODEL, 2)

        def timeout(request):
            raise TimeoutError()

        failed = execute(task, Oracle(task, "x", 2), "fixed", MODEL, 2, 1024, timeout)
        replay_trace(task, failed, "x", "fixed", MODEL, 2)

    def test_shared_cost_shapes_cannot_silently_omit_work(self):
        clock = {"wall_ns": 1, "cpu_ns": 1}
        model = {"epochs": 2, "training_examples": 1}
        report = {
            "corpus_seed": 811,
            "task_setup": clock.copy(),
            "diagnostic_cost": clock.copy(),
            "worker_startup": {
                method: {"wall_ns": 1, "host_cpu_ns": 1}
                for method in ["fixed", "cheapest", "learned"]
            },
            "training_costs": {
                "label_preparation": clock.copy(),
                "optimization": clock.copy(),
                "gradient_coordinate_updates": 12,
            },
        }
        validate_shared_costs(report, model)
        for key in ("task_setup", "worker_startup", "training_costs"):
            bad = deepcopy(report)
            bad[key] = {}
            with self.assertRaises((ValueError, KeyError)):
                validate_shared_costs(bad, model)

    def test_teacher_continuation_cost_has_independent_closed_form(self):
        task = {
            "models": ["x", "y", "z"],
            "actions": {"x": ["a"], "y": ["b"], "z": ["c"]},
            "tests": {
                "t0": {"cost": 1, "outcomes": {"x": "0", "y": "0", "z": "1"}},
                "t1": {"cost": 2, "outcomes": {"x": "0", "y": "1", "z": "2"}},
            },
            "assumptions": ["toy"],
        }
        full = [r for r in teacher_examples(task) if len(r["belief"]) == 3]
        self.assertAlmostEqual(full[0]["target"], (1 + 2 * 2 / 3) / 24)
        self.assertAlmostEqual(full[1]["target"], 2 / 24)

    def test_checker_rejects_malformed_counters_statuses_and_records(self):
        task = toy()
        result = execute(
            task, Oracle(task, "x", 0), "fixed", MODEL, 0, 1024, local_worker
        )
        for field, value in (
            ("observation_units", False),
            ("compute_units", -1),
            ("observation_budget", True),
            ("status", "unknown"),
        ):
            bad = deepcopy(result)
            bad[field] = value
            self.assertFalse(check_action(task, bad, "x"), field)
        self.assertFalse(check_action(task, None, "x"))

    def test_missing_worker_cpu_is_not_a_measured_zero(self):
        def timeout(request):
            raise TimeoutError()

        result = execute(toy(), Oracle(toy(), "x", 1), "fixed", MODEL, 1, 1024, timeout)
        self.assertIs(result.get("worker_cpu_complete"), False)
        self.assertEqual(result["attempts"][0].get("failure"), "timeout")

    def test_oracle_rejects_invalid_budgets_and_task_mismatch(self):
        for budget in (True, -1, 1.5):
            with self.assertRaises(ValueError):
                Oracle(toy(), "x", budget)
        original = toy()
        oracle = Oracle(original, "x", 1)
        original["tests"]["t0"]["cost"] = 2
        with self.assertRaises(ValueError):
            execute(original, oracle, "fixed", MODEL, 1, 1024, local_worker)
        self.assertEqual(oracle.reads, 0)

    def test_split_deduplication_and_renaming_invariance(self):
        records = corpus(train_count=2, test_count=2)
        self.assertEqual(len({r["fingerprint"] for r in records}), 6)
        first = toy()
        renamed = {
            "models": ["Y", "X"],
            "actions": {"X": ["A"], "Y": ["B"]},
            "assumptions": ["rename"],
            "tests": {
                "q": {"cost": 1, "outcomes": {"X": "z", "Y": "w"}},
                "r": {"cost": 2, "outcomes": {"X": "u", "Y": "v"}},
            },
        }
        self.assertEqual(fingerprint(first), fingerprint(renamed))

    def test_training_uses_only_train_and_learns_nonzero_deterministic_weights(self):
        records = corpus(train_count=2, test_count=1)
        train = [r for r in records if r["split"] == "train"]
        model, costs = fit(train)
        again, _ = fit(train)
        self.assertEqual(model, again)
        self.assertNotEqual(model["weights"], [0] * 6)
        self.assertGreater(costs["gradient_coordinate_updates"], 0)
        with self.assertRaises(ValueError):
            fit([r for r in records if r["split"] == "heldout"])
        self.assertEqual(
            [r["target"] for r in teacher_examples(toy())], [1 / 24, 2 / 24]
        )

    def test_hidden_state_not_in_rank_request_and_no_false_pruning(self):
        requests = []

        def spy(request):
            requests.append(deepcopy(request))
            return local_worker(request)

        frozen = digest(MODEL)
        for hidden in ("x", "y"):
            task = toy()
            result = execute(
                task, Oracle(task, hidden, 1), "learned", MODEL, 1, 1024, spy
            )
            self.assertTrue(check_action(task, result, hidden))
            self.assertEqual(result["observation_units"], 1)
            self.assertEqual(result["belief"], [hidden])
        self.assertEqual(requests[0], requests[1])
        self.assertEqual(set(requests[0]), {"method", "weights", "candidates"})
        self.assertEqual(digest(MODEL), frozen)

    def test_identical_paid_prefixes_give_identical_later_rank_requests(self):
        task = {
            "models": ["x", "y", "z"],
            "actions": {"x": ["a"], "y": ["b"], "z": ["c"]},
            "assumptions": ["synthetic prefix test"],
            "tests": {
                "t0": {"cost": 1, "outcomes": {"x": "0", "y": "0", "z": "1"}},
                "t1": {"cost": 2, "outcomes": {"x": "0", "y": "1", "z": "2"}},
            },
        }
        traces = []
        for hidden in ("x", "y"):
            requests = []

            def spy(request):
                requests.append(deepcopy(request))
                return local_worker(request)

            result = execute(
                task, Oracle(task, hidden, 3), "fixed", MODEL, 3, 1024, spy
            )
            self.assertTrue(check_action(task, result, hidden))
            self.assertEqual(result["observation_reads"], 2)
            traces.append(requests)
        self.assertEqual(traces[0], traces[1])

    def test_budget_enforcement_before_observation_and_zero_observation_solution(self):
        task = toy()
        for observation_budget, compute_budget, status in (
            (0, 1024, "unresolved_observation_budget"),
            (2, 0, "unresolved_compute_budget"),
        ):
            oracle = Oracle(task, "x", observation_budget)
            result = execute(
                task,
                oracle,
                "fixed",
                MODEL,
                observation_budget,
                compute_budget,
                local_worker,
            )
            self.assertEqual(result["status"], status)
            self.assertEqual(oracle.reads, 0)
        oracle = Oracle(task, "x", 0)
        with self.assertRaises(ValueError):
            oracle.acquire("t0")
        self.assertEqual(oracle.reads, 0)
        task["actions"] = {"x": ["common"], "y": ["common"]}
        result = execute(task, Oracle(task, "x", 0), "fixed", MODEL, 0, 2, local_worker)
        self.assertEqual(result["status"], "certified_action")
        self.assertEqual(result["observation_reads"], 0)

    def test_bad_rank_and_processing_failure_cannot_acquire_or_authorize(self):
        for worker in (
            lambda r: {"order": ["hidden-test"], "worker_cpu_ns": 0},
            lambda r: (_ for _ in ()).throw(TimeoutError()),
        ):
            task = toy()
            oracle = Oracle(task, "x", 4)
            result = execute(task, oracle, "learned", MODEL, 4, 1024, worker)
            self.assertEqual(result["status"], "processing_failure")
            self.assertIsNone(result["action"])
            self.assertEqual(oracle.reads, 0)
            self.assertEqual(len(result["attempts"]), 1)
            self.assertEqual(result["costs"]["ranking_rpc"]["calls"], 1)

    def test_no_affordable_refinement_does_not_claim_witness_exhaustion(self):
        task = toy()
        task["tests"]["t0"]["outcomes"] = {"x": "0", "y": "0"}
        result = execute(
            task, Oracle(task, "x", 1), "fixed", MODEL, 1, 1024, local_worker
        )
        self.assertEqual(result["status"], "unresolved_no_affordable_refinement")
        self.assertEqual(result["observation_reads"], 0)
        resolved = execute(
            task, Oracle(task, "x", 2), "fixed", MODEL, 2, 1024, local_worker
        )
        self.assertEqual(resolved["status"], "certified_action")

    def test_independent_checker_rejects_false_action_and_edited_evidence(self):
        task = toy()
        result = execute(
            task, Oracle(task, "x", 1), "fixed", MODEL, 1, 1024, local_worker
        )
        bad = deepcopy(result)
        bad["action"] = "b"
        self.assertFalse(check_action(task, bad, "x"))
        bad = deepcopy(result)
        bad["steps"][0]["outcome"] = "1"
        self.assertFalse(check_action(task, bad, "x"))

    def test_real_isolated_worker_schema_and_capabilities(self):
        worker = Worker()
        try:
            request = {
                "method": "learned",
                "weights": MODEL["weights"],
                "candidates": [{"id": "t0", "features": [1, 0.1, 0.5, 1, 1, 0.5]}],
            }
            self.assertEqual(worker(request)["order"], ["t0"])
            self.assertIn("error", worker({**request, "oracle": "forbidden"}))
        finally:
            worker.close()
        code = ast.parse(
            (
                Path(__file__).resolve().parents[1]
                / "witnessed_decisions/ranking_worker.py"
            ).read_text()
        )
        self.assertEqual(
            {n.names[0].name for n in ast.walk(code) if isinstance(n, ast.Import)},
            {"json", "sys", "time"},
        )

    def test_missing_run_does_not_pass_replay(self):
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp)
            (p / "manifest.json").write_text('{"source_sha256":{},"output_sha256":{}}')
            with self.assertRaises(ValueError):
                replay(p)


if __name__ == "__main__":
    unittest.main()
