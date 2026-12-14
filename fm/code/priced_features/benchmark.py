#!/usr/bin/env python3
"""Run the pinned Lean policies and audit their executions against the frozen evaluator table."""

import argparse
import hashlib
import itertools
import json
import os
import pathlib
import platform
import statistics
import subprocess
import tempfile
from collections import Counter

REPO = pathlib.Path(__file__).resolve().parents[3]
PROJECT = REPO / "fm" / "lean"
DATA = PROJECT / "verification" / "priced_features"
MODULE = "Aleph.«0.3.0.5.0.PricedFeatureSearch»"
POLICIES = ("greedy", "exhaustive", "witnessed")


def sha(value):
    data = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(data.encode()).hexdigest()


def source_paths():
    def query(targets):
        output = subprocess.check_output(["lake", "query", "--json", *targets], cwd=PROJECT, text=True)
        return [json.loads(line) for line in output.splitlines()]

    imports, = query([f"+{MODULE}:transImports"])
    project_sources = query([f"+{name}:lean" for name in [*imports, MODULE]])
    return [*(pathlib.Path(path) for path in project_sources), DATA / "Benchmark.lean",
            DATA / "tasks.json", DATA / "protocol.json", pathlib.Path(__file__)]


def source_hashes(paths):
    keys = {}
    for path in sorted(paths):
        resolved = path.resolve()
        try:
            key = resolved.relative_to(PROJECT).as_posix()
        except ValueError:
            key = resolved.relative_to(REPO).as_posix()
        keys[key] = hashlib.sha256(resolved.read_bytes()).hexdigest()
    return keys


def endpoint_pairs(task):
    return [[a, b] for a, b in itertools.combinations(range(len(task["cases"])), 2)
            if task["base"][a] == task["base"][b] and task["need"][a] != task["need"][b]]


def reports(task, selection):
    chosen = [f for f in task["features"] if f["id"] in selection]
    return [{"base": base, "bits": [f["bits"][i] for f in chosen]}
            for i, base in enumerate(task["base"])]


def adequate(task, output):
    if len(output) != len(task["cases"]):
        return False
    decoded = {}
    for record, label in zip(output, task["need"], strict=True):
        value = (record["base"], tuple(record["bits"]))
        if value in decoded and decoded[value] != label:
            return False
        decoded[value] = label
    return True


def check_repair(task, record):
    selected = record["selected"]
    columns = [f for f in task["features"] if f["id"] in selected]
    price = sum(f["price"] for f in columns)
    return (record["task"] == task["id"] and selected == [f["id"] for f in columns]
            and price == record["cost"] and price <= task["budget"]
            and record["report"] == reports(task, selected) and adequate(task, record["report"]))


def optimum(task):
    """The offline evaluator reads labels directly; it is never called by the policies."""
    features = task["features"]
    best = None
    ties = set()
    for size in range(len(features) + 1):
        for chosen in itertools.combinations(features, size):
            price = sum(f["price"] for f in chosen)
            ids = tuple(f["id"] for f in chosen)
            if price > task["budget"] or (best is not None and price > best):
                continue
            if adequate(task, reports(task, ids)):
                if price != best:
                    best, ties = price, set()
                ties.add(ids)
    return best, ties


def inspect(task, result, policy):
    if result["task"] != task["id"]:
        raise ValueError("output belongs to a different task")
    status = result["outcome"]
    if task["id"] == "invalid-id":
        assert status == "invalid"
        return None
    if len(task["cases"]) > 12 or len(task["features"]) > 8:
        assert status == "unsupported" and result["pairs"] is None
        return None
    assert result["pairs"] == endpoint_pairs(task)
    assert result["tiesCompleteOnSuccess"] == (policy != "greedy")
    best, ties = optimum(task)
    if status in {"alreadyAdequate", "repaired"}:
        assert best is not None and check_repair(task, result)
        assert (status == "alreadyAdequate") == (not result["pairs"])
        assert result["imageAdequate"] and result["totalDecoder"] is (False if task["needSize"] == 0 else None)
        if policy != "greedy":
            assert result["cost"] == best
            assert {tuple(plan) for plan in result["ties"]} == ties
        return best
    if status == "poolRefused":
        a, b = result["witness"]
        assert [a, b] in result["pairs"] and all(f["bits"][a] == f["bits"][b] for f in task["features"])
        assert best is None
    elif status == "budgetRefused":
        assert best is None and result["pairs"]
        assert all(any(f["bits"][a] != f["bits"][b] for f in task["features"]) for a, b in result["pairs"])
    else:
        assert status == "unsupported" and policy == "greedy" and result["reason"] == "greedy reached a budget dead end"
    return best


def adversarial_checks(controls, outputs):
    original = controls["tied-feasible"]
    positive = outputs["tied-feasible"]
    assert check_repair(original, positive)
    blank = {**positive, "selected": [], "cost": 0, "report": reports(original, [])}
    constant = {**positive, "selected": ["constant"], "cost": 1, "report": reports(original, ["constant"])}
    narrowed = {**original, "cases": original["cases"][:3], "base": original["base"][:3],
                "need": original["need"][:3], "features": [{**f, "bits": f["bits"][:3]} for f in original["features"]]}
    narrowed_repair = {**positive, "selected": ["first-pair"], "cost": 1, "report": reports(narrowed, ["first-pair"])}
    assert check_repair(narrowed, narrowed_repair)
    altered = {**original, "need": [0] * len(original["cases"])}
    assert check_repair(altered, blank)
    flat = controls["constant-demand"]
    collapse = {**outputs["constant-demand"], "report": [{"base": 0, "bits": []} for _ in flat["cases"]]}
    assert adequate(flat, collapse["report"])
    cases = {"unchanged": (original, blank), "constantFeature": (original, constant),
             "constantCollapse": (flat, collapse), "withdrawnDemand": (original, blank),
             "removedCase": (original, narrowed_repair), "undercharged": (original, {**positive, "cost": 0}),
             "wrongTask": (original, {**positive, "task": "someone-elses-task"})}
    for name, (task, receipt) in cases.items():
        assert not check_repair(task, receipt), name
    return sorted(cases)


def run_process(lean, environment, fixture, policy, repeats, directory):
    output = directory / f"{policy}.jsonl"
    error = directory / f"{policy}.log"
    with output.open("w") as stream, error.open("w") as log:
        proc = subprocess.Popen([str(lean), "--run", str(DATA / "Benchmark.lean"), policy, str(fixture), str(repeats)],
                                env=environment, cwd=PROJECT, stdout=stream, stderr=log)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise RuntimeError(f"{policy} exited {proc.returncode}: {error.read_text()} {output.read_text()[:2400]}")
    return [json.loads(line) for line in output.read_text().splitlines()], usage.ru_maxrss


def run_suite(lean, environment, repeats, hashes):
    inputs = json.loads((DATA / "tasks.json").read_text())
    protocol = json.loads((DATA / "protocol.json").read_text())
    assert sha(inputs["controls"]) == protocol["controls"]["canonicalTaskSHA256"]
    assert sha(inputs["heldout"]) == protocol["holdout"]["canonicalTaskSHA256"]
    cases = inputs["controls"] + inputs["heldout"]
    split = len(inputs["controls"])
    control_table = {task["id"]: task for task in inputs["controls"]}
    summary = {}
    records = {}
    control_evidence = {}
    with tempfile.TemporaryDirectory(prefix="aleph-feature-benchmark-") as workdir:
        directory = pathlib.Path(workdir)
        fixture = directory / "input.json"
        fixture.write_text(json.dumps(cases, ensure_ascii=False))
        for policy in POLICIES:
            outcomes, rss = run_process(lean, environment, fixture, policy, repeats, directory)
            assert len(outcomes) == len(cases)
            entries = []
            for task, result in zip(cases, outcomes, strict=True):
                best = inspect(task, result, policy)
                entries.append({"task": task["id"], "outcome": result["outcome"], "price": result.get("cost"),
                                "minimumWithinBudget": best, "subsetEvaluations": result.get("subsetEvaluations"),
                                "distinctSubsets": result.get("distinctSubsets"), "instrumentReads": result.get("instrumentReads"),
                                "peakPending": result.get("peakPending"),
                                "searchMedianNs": int(statistics.median(result["searchNs"])) if "searchNs" in result else None,
                                "replayMedianNs": int(statistics.median(result["replayNs"])) if "replayNs" in result else None})
            records[policy] = entries
            bounded = entries[split:]
            outcomes_by_id = {row["task"]: row for row in outcomes[:split]}
            control_evidence[policy] = [{key: value for key, value in row.items()
                                         if key not in {"searchNs", "replayNs"}} for row in outcomes[:split]]
            mutations = adversarial_checks(control_table, outcomes_by_id)
            assert outcomes_by_id["off-image"]["totalDecoder"] is False
            assert outcomes_by_id["greedy-gap"]["cost"] == (3 if policy == "greedy" else 2)
            assert outcomes_by_id["greedy-stuck"]["outcome"] == ("unsupported" if policy == "greedy" else "repaired")
            summary[policy] = {"heldOutStatuses": dict(sorted(Counter(row["outcome"] for row in bounded).items())),
                               "heldOutSubsetsExamined": sum(row["subsetEvaluations"] for row in bounded),
                               "heldOutDistinctSubsetsExamined": sum(row["distinctSubsets"] for row in bounded),
                               "heldOutInstrumentReads": sum(row["instrumentReads"] for row in bounded),
                               "heldOutSearchMedianNs": int(statistics.median(row["searchMedianNs"] for row in bounded)),
                               "heldOutReplayMedianNs": int(statistics.median(row["replayMedianNs"] for row in bounded)),
                               "successfulAboveOptimum": sum(row["price"] is not None and row["price"] > row["minimumWithinBudget"] for row in bounded),
                               "missedFeasibleTasks": sum(row["price"] is None and row["minimumWithinBudget"] is not None for row in bounded),
                               "wholeProcessPeakRssKiB": rss, "mutantsRejected": mutations}
    return {"schema": "aleph-priced-feature-benchmark-v1", "lean": subprocess.check_output([str(lean), "--version"], text=True).strip(),
            "platform": platform.system() + " " + platform.machine(), "repeats": repeats, "sourceSHA256": hashes,
            "controls": split, "heldout": len(cases)-split, "summary": summary, "controlEvidence": control_evidence, "cases": records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat", type=int, default=7, help="search and replay repetitions per case")
    parser.add_argument("--output", type=pathlib.Path, help="write complete machine-specific evidence")
    args = parser.parse_args()
    if not 1 <= args.repeat <= 100:
        parser.error("repeat must be between 1 and 100")
    if platform.system() != "Linux":
        parser.error("the recorded ru_maxrss unit is KiB on Linux")
    hashes = source_hashes(source_paths())
    subprocess.run(["lake", "build", "+" + MODULE], cwd=PROJECT, check=True)
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=PROJECT, text=True).strip()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT, text=True).strip()
    evidence = run_suite(pathlib.Path(prefix) / "bin/lean", {**os.environ, "LEAN_PATH": lean_path}, args.repeat, hashes)
    if hashes != source_hashes(source_paths()):
        raise RuntimeError("Benchmark inputs changed during the run")
    if args.output:
        args.output.write_text(json.dumps(evidence, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps(evidence["summary"], indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
