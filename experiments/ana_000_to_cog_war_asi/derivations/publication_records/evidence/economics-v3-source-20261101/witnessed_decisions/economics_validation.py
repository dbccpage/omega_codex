"""Replay benchmark design, evidence, accounts and answers without timing again."""

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import statistics

from .core import digest
from .institution import reserve_request, observation
from .institution_checker import check
from .proofs import check_proof

COUNTS = (
    "acquisition_reads",
    "acquired_json_bytes",
    "repair_requests",
    "message_count",
    "transmitted_json_bytes",
    "review_material_json_bytes",
    "retained_jsonl_bytes",
)


def same(actual, expected, label):
    from .economics_benchmark import encoded

    if encoded(actual) != encoded(expected):
        raise ValueError(label)


def nonnegative_int(value):
    if type(value) is not int or value < 0:
        raise ValueError("nonnegative exact integer required")


def summarize(rows):
    from .economics_benchmark import METHODS, PAYERS

    result = {}
    for method in METHODS:
        group = [r for r in rows if r["method"] == method]
        result[method] = {
            "cases": len(group),
            "correct": sum(r["correct"] for r in group),
        }
        result[method].update({key: sum(r[key] for r in group) for key in COUNTS})
        result[method]["costs"] = {
            phase: {
                **{
                    metric: sum(r["costs"][phase][metric] for r in group)
                    for metric in ("wall_ns", "cpu_ns", "calls")
                },
                "median_wall_ns": statistics.median(
                    r["costs"][phase]["wall_ns"] for r in group
                ),
            }
            for phase in PAYERS
        }
    return result


def validate_records(summary, rows, lines):
    from .economics_benchmark import METHODS, PAYERS, audit, design, encoded

    if summary["schema"] != "controlled-economics/3":
        raise ValueError("unsupported benchmark schema")
    schedule = list(
        design(summary["repetitions"], summary["seed"], summary["state_indices"])
    )
    same(summary["state_count"], len(summary["state_indices"]), "state count")
    same(summary["payer_allocation_stipulated"], PAYERS, "payers")
    if len(rows) != len(schedule) or len(lines) != len(schedule):
        raise ValueError("design coverage")
    for index, (row, line, cell) in enumerate(zip(rows, lines, schedule)):
        a, rep, position, method, source = cell
        for key, value in {
            "artifact_line": index + 1,
            "state_index": a,
            "repetition": rep,
            "position": position,
            "method": method,
        }.items():
            same(row[key], value, "design binding: " + key)
        same(row["artifact_sha256"], hashlib.sha256(line).hexdigest(), "artifact hash")
        artifact = json.loads(line)
        same(
            sorted(artifact),
            sorted(("method", "request", "initial", "output", "messages")),
            "artifact schema",
        )
        same(artifact["method"], method, "method binding")
        r = reserve_request()
        r["scope"]["snapshot"] = source["snapshot"]
        raw = [observation(r, field, field, source[field]) for field in ("total", "b")]
        full = method == METHODS[0]
        initial_request = deepcopy(r)
        initial_request["observations"] = [raw[0]]
        bit = observation(r, "repair", "b_nonnegative", source["b"] >= 0)
        r["observations"] = raw if full else [raw[0], bit]
        same(artifact["request"], r, "public request/evidence")
        messages = [
            {
                "from": "collector",
                "to": "operator",
                "observations": raw if full else [raw[0]],
            }
        ]
        if not full:
            messages.extend(
                [
                    {
                        "from": "operator",
                        "to": "collector",
                        "request": "b_nonnegative",
                        "scope": r["scope"],
                    },
                    {"from": "collector", "to": "operator", "observations": [bit]},
                ]
            )
        same(artifact["messages"], messages, "transcript")
        output, initial = artifact["output"], artifact["initial"]
        if not audit(r, output):
            raise ValueError("final answer audit")
        if full:
            same(initial, None, "unexpected initial answer")
        elif not audit(initial_request, initial):
            raise ValueError("initial answer audit")
        if method == METHODS[2] and not (
            check(r, output) and check(initial_request, initial)
        ):
            raise ValueError("receipt audit")
        review = [{"request": r, "output": output}]
        if not full:
            review.append({"request": initial_request, "output": initial})
        expected = "supported" if a <= 100 else "refuted"
        auth = "authorized_simulation" if a <= 100 else "denied"
        expected_fields = {
            "source_sha256": digest(source),
            "acquired_sha256": digest(raw),
            "acquisition_reads": 2,
            "acquired_json_bytes": len(encoded(raw)),
            "repair_requests": int(not full),
            "message_count": len(messages),
            "transmitted_json_bytes": sum(len(encoded(m)) for m in messages),
            "review_material_json_bytes": sum(len(encoded(m)) for m in review),
            "retained_jsonl_bytes": len(line),
            "initial_verdict": None if full else "underdetermined",
            "verdict": expected,
            "authorization": auth,
            "expected": expected,
            "expected_authorization": auth,
            "correct": True,
        }
        for key, value in expected_fields.items():
            same(row[key], value, "account binding: " + key)
        same(sorted(row["costs"]), sorted(PAYERS), "cost phases")
        calls = {
            "acquisition": 2,
            "representation": 1 if full else 2,
            "initial_decision": int(not full),
            "repair": int(not full),
            "final_decision": 1,
            "verification_common": 1 if full else 2,
            "verification_receipt": 2 if method == METHODS[2] else 0,
            "serialization": 1,
        }
        for phase, count in calls.items():
            cost = row["costs"][phase]
            same(sorted(cost), ["calls", "cpu_ns", "wall_ns"], "cost schema")
            same(cost["calls"], count, "phase call count")
            for metric in ("wall_ns", "cpu_ns"):
                nonnegative_int(cost[metric])
                if count == 0 and cost[metric] != 0:
                    raise ValueError("uncharged phase time")
    same(summary["summary"], summarize(rows), "summary reconciliation")
    prep = summary["shared_proof_preparation"]
    nonnegative_int(prep["wall_ns"])
    nonnegative_int(prep["cpu_ns"])
    same(
        prep["proof"],
        check_proof({"theorem": "total_threshold", "premises": []}),
        "proof preparation",
    )
    return {
        "replayed_artifacts": len(rows),
        "design_and_accounts": "checked",
        "timings": "retained measurements reconciled, not rerun",
    }


def validate_run(directory):
    root = Path(__file__).resolve().parents[1]
    manifest = json.loads((directory / "manifest.json").read_bytes())
    expected_sources = {
        p.relative_to(root).as_posix()
        for folder in ("witnessed_decisions", "tests", "lean")
        for p in (root / folder).rglob("*")
        if p.suffix in (".py", ".lean")
    }
    expected_sources.add("docs/economics_protocol.md")
    same(
        sorted(manifest["source_sha256"]), sorted(expected_sources), "source inventory"
    )
    same(
        sorted(manifest["output_sha256"]),
        ["artifacts.jsonl", "rows.jsonl", "summary.json"],
        "output inventory",
    )
    for name, sha in manifest["source_sha256"].items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != sha:
            raise ValueError("source drift: " + name)
    for name, sha in manifest["output_sha256"].items():
        if hashlib.sha256((directory / name).read_bytes()).hexdigest() != sha:
            raise ValueError("output tampering: " + name)
    rows = [
        json.loads(line)
        for line in (directory / "rows.jsonl").read_bytes().splitlines()
    ]
    lines = (directory / "artifacts.jsonl").read_bytes().splitlines(keepends=True)
    summary = json.loads((directory / "summary.json").read_bytes())
    return validate_records(summary, rows, lines)
