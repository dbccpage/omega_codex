"""Learned ranking with a stateless subprocess and host-owned paid observations."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, TimeoutError as FutureTimeoutError
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import time

from .core import common, digest, validate
from .ranking_tasks import WIDTH, corpus, features, fit, groups, teacher_examples
from .ranking_worker import rank, decode

ROOT = Path(__file__).resolve().parents[1]
METHODS = ("fixed", "cheapest", "learned")
PHASES = {
    "oracle_preparation": "collector",
    "validation": "operator",
    "features": "operator",
    "ranking_rpc": "operator",
    "observation": "collector",
    "filtering": "operator",
    "checking": "reviewer",
    "serialization": "institution",
}


def encoded(x):
    return json.dumps(
        x, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode()


class Meter:
    def __init__(self):
        self.costs = {p: {"wall_ns": 0, "host_cpu_ns": 0, "calls": 0} for p in PHASES}

    def call(self, phase, fn, *args):
        wall, cpu = time.perf_counter_ns(), time.process_time_ns()
        try:
            return fn(*args)
        finally:
            c = self.costs[phase]
            c["wall_ns"] += time.perf_counter_ns() - wall
            c["host_cpu_ns"] += time.process_time_ns() - cpu
            c["calls"] += 1


class Worker:
    def __init__(self):
        wall, cpu = time.perf_counter_ns(), time.process_time_ns()
        self.pool = ThreadPoolExecutor(max_workers=1)
        self.closed = False
        try:
            self.process = subprocess.Popen(
                [
                    sys.executable,
                    "-B",
                    "-I",
                    "-u",
                    str(Path(__file__).with_name("ranking_worker.py")),
                ],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                encoding="utf-8",
            )
        except OSError:
            self.pool.shutdown(wait=True)
            raise
        try:
            if self.read() != {"ready": True}:
                raise ValueError("worker handshake")
        except Exception:
            self.close()
            raise
        self.startup = {
            "wall_ns": time.perf_counter_ns() - wall,
            "host_cpu_ns": time.process_time_ns() - cpu,
        }

    def read(self):
        return self.receive(self.pool.submit(self.process.stdout.readline, 200001))

    def receive(self, future):
        try:
            line = future.result(timeout=5)
        except FutureTimeoutError as error:
            raise TimeoutError("rank worker deadline") from error
        if not line or len(line) > 200000:
            raise ValueError("worker reply unavailable/oversized")
        return decode(line)

    def __call__(self, request):
        if self.closed:
            raise OSError("rank worker is closed")
        try:
            payload = encoded(request).decode()
            if len(payload) > 200000:
                raise ValueError("rank request oversized")

            def transfer():
                self.process.stdin.write(payload + "\n")
                self.process.stdin.flush()
                return self.process.stdout.readline(200001)

            return self.receive(self.pool.submit(transfer))
        except (ValueError, TimeoutError, OSError):
            self.close()
            raise

    def close(self):
        if self.closed:
            return
        self.closed = True
        if self.process.poll() is None:
            self.process.kill()
        self.process.wait(timeout=5)
        try:
            self.process.stdin.close()
        except OSError:
            pass
        finally:
            self.process.stdout.close()
            self.pool.shutdown(wait=True)


class Oracle:
    """Only the host holds this object. Access checks happen before table lookup."""

    def __init__(self, task, hidden, budget):
        wall, cpu = time.perf_counter_ns(), time.process_time_ns()
        validate(task)
        if type(budget) is not int or budget < 0 or hidden not in task["models"]:
            raise ValueError("oracle model/budget contract")
        self._task, self._hidden, self.budget = deepcopy(task), hidden, budget
        self.task_sha256 = digest(task)
        self.spent, self.reads = 0, 0
        self.preparation = {
            "wall_ns": time.perf_counter_ns() - wall,
            "host_cpu_ns": time.process_time_ns() - cpu,
            "calls": 1,
        }

    def acquire(self, test):
        if type(test) is not str or test not in self._task["tests"]:
            raise ValueError("unknown observation instrument")
        cost = self._task["tests"][test]["cost"]
        if self.spent + cost > self.budget:
            raise ValueError("unpaid observation refused")
        self.spent += cost
        self.reads += 1
        return self._task["tests"][test]["outcomes"][self._hidden]


def execute(task, oracle, method, model, observation_budget, compute_budget, worker):
    meter = Meter()

    def validate_context():
        validate(task)
        if (
            oracle.task_sha256 != digest(task)
            or oracle.budget != observation_budget
            or oracle.spent != 0
            or oracle.reads != 0
        ):
            raise ValueError("oracle must bind this task and a fresh equal budget")
        if (
            method not in METHODS
            or type(observation_budget) is not int
            or observation_budget < 0
            or type(compute_budget) is not int
            or compute_budget < 0
        ):
            raise ValueError("method/budget contract")

    meter.call("validation", validate_context)
    meter.costs["oracle_preparation"] = dict(oracle.preparation)
    belief, used, steps = list(task["models"]), [], []
    attempts = []
    compute, worker_cpu, action = 0, 0, None
    worker_cpu_complete = True
    while True:
        if compute + len(belief) > compute_budget:
            status = "unresolved_compute_budget"
            break
        compute += len(belief)
        shared = meter.call("checking", common, task, belief)
        if shared:
            action, status = sorted(shared)[0], "certified_action"
            break
        remaining = [t for t in sorted(task["tests"]) if t not in used]
        affordable = [
            t
            for t in remaining
            if oracle.spent + task["tests"][t]["cost"] <= observation_budget
        ]
        if not affordable:
            status = "unresolved_observation_budget"
            break
        # This predeclared charge includes public partition scans and six features.
        feature_units = len(affordable) * len(belief) * WIDTH
        if compute + feature_units > compute_budget:
            status = "unresolved_compute_budget"
            break
        compute += feature_units

        def view():
            return [
                {"id": t, "features": features(task, belief, t)}
                for t in affordable
                if len(groups(task, belief, t)) > 1
            ]

        candidates = meter.call("features", view)
        if not candidates:
            status = "unresolved_no_affordable_refinement"
            break
        ranking_units = len(candidates) * (WIDTH if method == "learned" else 1)
        if compute + ranking_units > compute_budget:
            status = "unresolved_compute_budget"
            break
        compute += ranking_units
        request = {
            "method": method,
            "weights": list(model["weights"]),
            "candidates": candidates,
        }
        reply = None
        try:
            reply = meter.call("ranking_rpc", worker, request)
            if (
                type(reply) is dict
                and type(reply.get("worker_cpu_ns")) is int
                and reply["worker_cpu_ns"] >= 0
            ):
                worker_cpu += reply["worker_cpu_ns"]
            else:
                worker_cpu_complete = False
            if (
                set(reply) != {"order", "worker_cpu_ns"}
                or type(reply["worker_cpu_ns"]) is not int
                or reply["worker_cpu_ns"] < 0
                or type(reply["order"]) is not list
                or sorted(reply["order"]) != sorted(c["id"] for c in candidates)
            ):
                raise ValueError("invalid proposal permutation")
        except (ValueError, TypeError, KeyError, TimeoutError, OSError) as error:
            if reply is None:
                worker_cpu_complete = False
            failure = (
                "timeout"
                if isinstance(error, TimeoutError)
                else "transport"
                if isinstance(error, OSError)
                else "protocol"
            )
            attempts.append({"request": request, "reply": reply, "failure": failure})
            status = "processing_failure"
            break
        attempts.append({"request": request, "reply": reply, "failure": None})
        selected = reply["order"][0]
        outcome = meter.call("observation", oracle.acquire, selected)
        before = list(belief)
        belief = meter.call(
            "filtering",
            lambda: [
                m for m in belief if task["tests"][selected]["outcomes"][m] == outcome
            ],
        )
        used.append(selected)
        steps.append(
            {
                "before": before,
                "request": request,
                "reply": reply,
                "test": selected,
                "outcome": outcome,
                "after": list(belief),
            }
        )
        if not belief:
            status = "inconsistent_evidence"
            break
    trace = {
        "status": status,
        "action": action,
        "belief": belief,
        "steps": steps,
        "attempts": attempts,
    }
    storage = meter.call("serialization", encoded, trace)
    return {
        **trace,
        "observation_budget": observation_budget,
        "compute_budget": compute_budget,
        "observation_units": oracle.spent,
        "observation_reads": oracle.reads,
        "compute_units": compute,
        "worker_cpu_ns": worker_cpu,
        "worker_cpu_complete": worker_cpu_complete,
        "rank_request_bytes": sum(len(encoded(s["request"])) for s in attempts),
        "rank_reply_bytes": sum(
            len(encoded(s["reply"])) for s in attempts if s["reply"] is not None
        ),
        "observation_json_bytes": sum(
            len(encoded({"test": s["test"], "outcome": s["outcome"]})) for s in steps
        ),
        "retained_trace_bytes": len(storage),
        "costs": meter.costs,
    }


def check_action(task, result, hidden):
    """Independent trace/safety check; never calls execute or the ranker."""
    try:
        return _check_action(task, result, hidden)
    except (ValueError, TypeError, KeyError, IndexError):
        return False


def _check_action(task, result, hidden):
    validate(task)
    if type(result) is not dict or hidden not in task["models"]:
        return False
    statuses = {
        "certified_action",
        "unresolved_compute_budget",
        "unresolved_observation_budget",
        "unresolved_no_affordable_refinement",
        "processing_failure",
        "inconsistent_evidence",
    }
    if (
        result["status"] not in statuses
        or type(result["steps"]) is not list
        or type(result["belief"]) is not list
    ):
        return False
    for key in (
        "observation_units",
        "observation_reads",
        "observation_budget",
        "compute_units",
        "compute_budget",
    ):
        if type(result[key]) is not int or result[key] < 0:
            return False
    compatible = list(task["models"])
    seen, spent = set(), 0
    for step in result["steps"]:
        test = step["test"]
        if test in seen or test not in task["tests"] or step["before"] != compatible:
            return False
        seen.add(test)
        table = task["tests"][test]
        spent += table["cost"]
        if step["outcome"] != table["outcomes"][hidden]:
            return False
        compatible = [m for m in compatible if table["outcomes"][m] == step["outcome"]]
        if compatible != step["after"] or not compatible:
            return False
    if (
        result["belief"] != compatible
        or spent != result["observation_units"]
        or len(seen) != result["observation_reads"]
        or spent > result["observation_budget"]
        or result["compute_units"] > result["compute_budget"]
    ):
        return False
    if result["status"] == "certified_action":
        return type(result["action"]) is str and all(
            result["action"] in task["actions"][m] for m in compatible
        )
    return result["action"] is None


def summary(rows):
    out = {}
    for split in ("heldout", "shifted"):
        for budget in (0, 2, 4, 8, 16):
            for method in METHODS:
                rs = [
                    r
                    for r in rows
                    if r["split"] == split
                    and r["method"] == method
                    and r["observation_budget"] == budget
                ]
                out[f"{split}/{budget}/{method}"] = {
                    "trials": len(rs),
                    "statuses": dict(Counter(r["status"] for r in rs)),
                    "worker_cpu_incomplete_trials": sum(
                        not r["worker_cpu_complete"] for r in rs
                    ),
                    "independent_check_failures": sum(
                        not r["independent_check_passed"] for r in rs
                    ),
                    "unsafe_certifications": sum(
                        r["status"] == "certified_action"
                        and not r["independent_check_passed"]
                        for r in rs
                    ),
                    "certified_observation_units": sum(
                        r["observation_units"]
                        for r in rs
                        if r["status"] == "certified_action"
                    ),
                    **{
                        k: sum(r[k] for r in rs)
                        for k in (
                            "observation_units",
                            "observation_reads",
                            "compute_units",
                            "worker_cpu_ns",
                            "independent_check_wall_ns",
                            "rank_request_bytes",
                            "rank_reply_bytes",
                            "observation_json_bytes",
                            "retained_trace_bytes",
                        )
                    },
                    "costs": {
                        p: {
                            k: sum(r["costs"][p][k] for r in rs)
                            for k in ("wall_ns", "host_cpu_ns", "calls")
                        }
                        for p in PHASES
                    },
                }
    return out


def source_files():
    return [
        ROOT / "witnessed_decisions" / name
        for name in (
            "ranking_tasks.py",
            "ranking_worker.py",
            "ranking_experiment.py",
            "core.py",
        )
    ] + [ROOT / "tests/test_ranking.py", ROOT / "docs/ranking_protocol.md"]


def diagnostics(records, model):
    """Post-freeze public-table teacher diagnostics, never used to refit/select."""
    rows = []
    for record in records:
        for row in teacher_examples(record["task"]):
            prediction = sum(w * x for w, x in zip(model["weights"], row["features"]))
            rows.append(
                {
                    **row,
                    "split": record["split"],
                    "task_sha256": record["task_sha256"],
                    "prediction": prediction,
                    "absolute_error_units": 24 * abs(prediction - row["target"]),
                }
            )
    return rows


def campaign(directory):
    directory.mkdir(parents=True, exist_ok=False)
    wall, cpu = time.perf_counter_ns(), time.process_time_ns()
    records = corpus()
    setup = {
        "wall_ns": time.perf_counter_ns() - wall,
        "cpu_ns": time.process_time_ns() - cpu,
    }
    model, training_costs = fit([r for r in records if r["split"] == "train"])
    model_sha = digest(model)
    wall, cpu = time.perf_counter_ns(), time.process_time_ns()
    diagnostic_rows = diagnostics(records, model)
    diagnostic_cost = {
        "wall_ns": time.perf_counter_ns() - wall,
        "cpu_ns": time.process_time_ns() - cpu,
    }
    (directory / "diagnostics.jsonl").write_bytes(
        b"".join(encoded(r) + b"\n" for r in diagnostic_rows)
    )
    (directory / "tasks.json").write_bytes(encoded(records) + b"\n")
    (directory / "model.json").write_bytes(encoded(model) + b"\n")
    rows, startups = [], {}
    workers = {}
    try:
        for method in METHODS:
            workers[method] = Worker()
            startups[method] = workers[method].startup
        with (
            (directory / "rows.jsonl").open("wb") as raw,
            (directory / "adjudication.jsonl").open("wb") as labels,
        ):
            for record in records:
                if record["split"] == "train":
                    continue
                task = record["task"]
                for hidden_index, hidden in enumerate(task["models"]):
                    for budget in (0, 2, 4, 8, 16):
                        for repetition in range(3):
                            order = METHODS[repetition:] + METHODS[:repetition]
                            for position, method in enumerate(order):
                                oracle = Oracle(task, hidden, budget)
                                result = execute(
                                    task,
                                    oracle,
                                    method,
                                    model,
                                    budget,
                                    1024,
                                    workers[method],
                                )
                                started = time.perf_counter_ns()
                                accepted = check_action(task, result, hidden)
                                check_ns = time.perf_counter_ns() - started
                                row = {
                                    **result,
                                    "row": len(rows),
                                    "task_sha256": record["task_sha256"],
                                    "split": record["split"],
                                    "method": method,
                                    "repetition": repetition,
                                    "position": position,
                                    "model_sha256": model_sha,
                                    "independent_check_wall_ns": check_ns,
                                    "independent_check_passed": accepted,
                                }
                                labels.write(
                                    encoded(
                                        {
                                            "row": len(rows),
                                            "hidden": hidden,
                                            "hidden_index": hidden_index,
                                            "independent_check": accepted,
                                        }
                                    )
                                    + b"\n"
                                )
                                raw.write(encoded(row) + b"\n")
                                rows.append(row)
    finally:
        for worker in workers.values():
            worker.close()
    if digest(model) != model_sha:
        raise RuntimeError("model mutated after training")
    result = {
        "schema": "learned-ranking/2",
        "python": sys.version,
        "platform": platform.platform(),
        "corpus_seed": 811,
        "task_setup": setup,
        "training_costs": training_costs,
        "diagnostic_cost": diagnostic_cost,
        "teacher_prediction_mae_units": {
            split: sum(
                r["absolute_error_units"]
                for r in diagnostic_rows
                if r["split"] == split
            )
            / sum(r["split"] == split for r in diagnostic_rows)
            for split in ("train", "heldout", "shifted")
        },
        "worker_startup": startups,
        "payer_allocation_stipulated": PHASES,
        "model_sha256": model_sha,
        "summary": summary(rows),
    }
    (directory / "summary.json").write_bytes(encoded(result) + b"\n")
    manifest = {
        "command": [sys.executable, *sys.argv],
        "source_sha256": {
            p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in source_files()
        },
        "output_sha256": {
            p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in directory.iterdir()
        },
    }
    (directory / "manifest.json").write_bytes(encoded(manifest) + b"\n")
    return result


class ReplayError(RuntimeError):
    """Audit disagreement must never become a simulated worker refusal."""


def replay_trace(task, row, hidden, method, model, budget):
    calls = iter(row["attempts"])

    def recorded_worker(request):
        try:
            step = next(calls)
        except StopIteration as error:
            raise ReplayError("missing rank attempt") from error
        if type(step) is not dict or set(step) != {"request", "reply", "failure"}:
            raise ReplayError("rank attempt schema")
        if encoded(step["request"]) != encoded(request):
            raise ReplayError("rank request changed")
        if step["failure"] in ("timeout", "transport"):
            if step["reply"] is not None:
                raise ReplayError("transport failure has a reply")
            if step["failure"] == "timeout":
                raise TimeoutError("retained timeout")
            raise OSError("retained transport failure")
        if step["failure"] not in (None, "protocol"):
            raise ReplayError("unknown rank failure")
        if (
            step["failure"] is None
            and step["reply"] is not None
            and "order" in step["reply"]
            and step["reply"]["order"] != rank(request)
        ):
            raise ReplayError("frozen ranking changed")
        return step["reply"]

    rerun = execute(
        task,
        Oracle(task, hidden, budget),
        method,
        model,
        budget,
        1024,
        recorded_worker,
    )
    for key in rerun:
        if key != "costs" and encoded(rerun[key]) != encoded(row[key]):
            raise ValueError("trace/account reconciliation: " + key)
    for phase, cost in row["costs"].items():
        if (
            phase not in PHASES
            or set(cost) != {"wall_ns", "host_cpu_ns", "calls"}
            or cost["calls"] != rerun["costs"][phase]["calls"]
        ):
            raise ValueError("phase calls")
        if any(type(v) is not int or v < 0 for v in cost.values()):
            raise ValueError("clock/count contract")
        if cost["calls"] == 0 and (cost["wall_ns"] != 0 or cost["host_cpu_ns"] != 0):
            raise ValueError("unused phase clock")
    if set(row["costs"]) != set(PHASES):
        raise ValueError("phase inventory")
    if type(row["worker_cpu_complete"]) is not bool:
        raise ValueError("worker CPU completeness")


def replay(directory):
    manifest = json.loads((directory / "manifest.json").read_bytes())
    if set(manifest["source_sha256"]) != {
        p.relative_to(ROOT).as_posix() for p in source_files()
    }:
        raise ValueError("source inventory")
    if set(manifest["output_sha256"]) != {
        "tasks.json",
        "model.json",
        "rows.jsonl",
        "adjudication.jsonl",
        "summary.json",
        "diagnostics.jsonl",
    }:
        raise ValueError("output inventory")
    for inventory, base in (("source_sha256", ROOT), ("output_sha256", directory)):
        for name, sha in manifest[inventory].items():
            if hashlib.sha256((base / name).read_bytes()).hexdigest() != sha:
                raise ValueError("source/output drift: " + name)
    records = json.loads((directory / "tasks.json").read_bytes())
    if encoded(records) != encoded(corpus()):
        raise ValueError("task design changed")
    model = json.loads((directory / "model.json").read_bytes())
    trained, _ = fit([r for r in records if r["split"] == "train"])
    if encoded(model) != encoded(trained):
        raise ValueError("model not reproduced from training split")
    recorded_diagnostics = [
        json.loads(l)
        for l in (directory / "diagnostics.jsonl").read_bytes().splitlines()
    ]
    if encoded(recorded_diagnostics) != encoded(diagnostics(records, model)):
        raise ValueError("post-freeze diagnostics")
    rows = [json.loads(l) for l in (directory / "rows.jsonl").read_bytes().splitlines()]
    labels = [
        json.loads(l)
        for l in (directory / "adjudication.jsonl").read_bytes().splitlines()
    ]
    expected = [
        (r, h, b, rep, pos, m)
        for r in records
        if r["split"] != "train"
        for h in r["task"]["models"]
        for b in (0, 2, 4, 8, 16)
        for rep in range(3)
        for pos, m in enumerate(METHODS[rep:] + METHODS[:rep])
    ]
    if len(rows) != len(expected) or len(labels) != len(expected):
        raise ValueError("evaluation coverage")
    for index, (row, label, cell) in enumerate(zip(rows, labels, expected)):
        record, hidden, budget, rep, pos, method = cell
        task = record["task"]
        binding = {
            "row": index,
            "task_sha256": record["task_sha256"],
            "split": record["split"],
            "method": method,
            "repetition": rep,
            "position": pos,
            "model_sha256": digest(model),
        }
        accepted = check_action(task, row, hidden)
        if encoded({k: row[k] for k in binding}) != encoded(binding) or encoded(
            label
        ) != encoded(
            {
                "row": index,
                "hidden": hidden,
                "hidden_index": task["models"].index(hidden),
                "independent_check": accepted,
            }
        ):
            raise ValueError("evaluation design binding")
        if (
            type(row["independent_check_passed"]) is not bool
            or row["independent_check_passed"] != accepted
        ):
            raise ValueError("independent safety audit binding")
        if (
            type(row["independent_check_wall_ns"]) is not int
            or row["independent_check_wall_ns"] < 0
        ):
            raise ValueError("independent check clock")
        replay_trace(task, row, hidden, method, model, budget)
    report = json.loads((directory / "summary.json").read_bytes())
    if (
        report["model_sha256"] != digest(model)
        or report["schema"] != "learned-ranking/2"
    ):
        raise ValueError("report binding")
    if encoded(report["payer_allocation_stipulated"]) != encoded(PHASES):
        raise ValueError("payer allocation")
    if encoded(report["summary"]) != encoded(summary(rows)):
        raise ValueError("summary reconciliation")
    expected_mae = {
        split: sum(
            r["absolute_error_units"]
            for r in recorded_diagnostics
            if r["split"] == split
        )
        / sum(r["split"] == split for r in recorded_diagnostics)
        for split in ("train", "heldout", "shifted")
    }
    if encoded(report["teacher_prediction_mae_units"]) != encoded(expected_mae):
        raise ValueError("diagnostic summary")
    validate_shared_costs(report, model)
    return {
        "trials": len(rows),
        "training_reproduced": True,
        "safety_design_and_accounts": "checked",
        "clocks": "retained and reconciled, not reproduced",
    }


def validate_shared_costs(report, model):
    if type(report["corpus_seed"]) is not int or report["corpus_seed"] != 811:
        raise ValueError("corpus seed")
    if set(report["worker_startup"]) != set(METHODS):
        raise ValueError("startup inventory")
    if set(report["training_costs"]) != {
        "label_preparation",
        "optimization",
        "gradient_coordinate_updates",
    }:
        raise ValueError("training cost inventory")
    for phase in [
        report["task_setup"],
        report["diagnostic_cost"],
        report["training_costs"]["label_preparation"],
        report["training_costs"]["optimization"],
    ]:
        if (
            type(phase) is not dict
            or set(phase) != {"wall_ns", "cpu_ns"}
            or any(type(v) is not int or v < 0 for v in phase.values())
        ):
            raise ValueError("shared cost clock")
    for phase in report["worker_startup"].values():
        if (
            type(phase) is not dict
            or set(phase) != {"wall_ns", "host_cpu_ns"}
            or any(type(v) is not int or v < 0 for v in phase.values())
        ):
            raise ValueError("startup cost clock")
    if (
        type(report["training_costs"]["gradient_coordinate_updates"]) is not int
        or report["training_costs"]["gradient_coordinate_updates"]
        != model["epochs"] * model["training_examples"] * WIDTH
    ):
        raise ValueError("training update count")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--output", type=Path)
    group.add_argument("--replay", type=Path)
    args = p.parse_args()
    result = replay(args.replay) if args.replay else campaign(args.output)
    print(
        json.dumps(
            result
            if args.replay
            else {
                "model_sha256": result["model_sha256"],
                "cells": len(result["summary"]),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
