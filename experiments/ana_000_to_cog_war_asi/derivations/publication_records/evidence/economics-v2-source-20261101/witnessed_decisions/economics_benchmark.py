"""Paired local accounting experiment; see docs/economics_protocol.md."""

import argparse
from copy import deepcopy
import hashlib
import itertools
import json
from pathlib import Path
import platform
import random
import statistics
import sys
import time

from .comparison import checklist
from .core import digest
from .institution import reserve_request, observation, evaluate, validate_request
from .institution_checker import check
from .proofs import check_proof

METHODS = ("full_information", "compressed_with_repair", "executable_obligations")
PAYERS = {
    "acquisition": "collector",
    "representation": "collector",
    "initial_decision": "operator",
    "repair": "operator",
    "final_decision": "operator",
    "verification_common": "reviewer",
    "verification_receipt": "reviewer",
    "serialization": "institution",
}


def encoded(value):
    return json.dumps(
        value,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


class Meter:
    def __init__(self):
        self.costs = {k: {"wall_ns": 0, "cpu_ns": 0, "calls": 0} for k in PAYERS}

    def call(self, phase, fn, *args):
        wall, cpu = time.perf_counter_ns(), time.process_time_ns()
        out = fn(*args)
        cost = self.costs[phase]
        cost["wall_ns"] += time.perf_counter_ns() - wall
        cost["cpu_ns"] += time.process_time_ns() - cpu
        cost["calls"] += 1
        return out


def answer(request, method):
    if method == "executable_obligations":
        return evaluate(request)
    verdict = checklist(request)
    p = request["policy"]
    authorized = (
        verdict == "supported"
        and p["enabled"]
        and p["roles"].get(p["actor"]) == p["required_role"]
        and p["action"] == "simulate_release"
    )
    return {
        "request_sha256": digest(request),
        "result": {
            "verdict": verdict,
            "authorization": "authorized_simulation" if authorized else "denied",
        },
    }


def audit(request, output):
    """Common independent finite audit, without hidden state or expected labels.

    Does not call checklist/evaluate. Receipt replay is charged separately.
    """
    try:
        validate_request(request)
        if (
            output["request_sha256"] != digest(request)
            or check_proof(request["proof"])["status"] != "checked"
            or request["claim"]["predicate"] != "both_nonnegative"
            or len(request["model"]["states"]) > request["compute_limit"]
        ):
            return False
        truth = set()
        for a, b in request["model"]["states"]:
            values = {"total": a + b, "b": b, "b_nonnegative": b >= 0}
            if all(
                o["scope"] == request["scope"] and values[o["field"]] == o["value"]
                for o in request["observations"]
            ):
                truth.add(a >= 0 and b >= 0)
        verdict = (
            "inconsistent_evidence_or_model"
            if not truth
            else "underdetermined"
            if len(truth) == 2
            else "supported"
            if True in truth
            else "refuted"
        )
        p = request["policy"]
        authorized = (
            verdict == "supported"
            and p["enabled"]
            and p["roles"].get(p["actor"]) == p["required_role"]
            and p["action"] == "simulate_release"
        )
        return output["result"]["verdict"] == verdict and output["result"][
            "authorization"
        ] == ("authorized_simulation" if authorized else "denied")
    except (ValueError, KeyError, TypeError):
        return False


def trial(source, method):
    """Collector sees source; decision/check functions see only presentations."""
    if method not in METHODS:
        raise ValueError("unknown workflow")
    meter = Meter()
    request = reserve_request()
    request["scope"]["snapshot"] = source["snapshot"]
    raw = [
        meter.call("acquisition", observation, request, field, field, source[field])
        for field in ("total", "b")
    ]
    messages, initial = [], None
    request["observations"] = meter.call(
        "representation", deepcopy, raw if method == "full_information" else raw[:1]
    )
    messages.append(
        {
            "from": "collector",
            "to": "operator",
            "observations": deepcopy(request["observations"]),
        }
    )
    if method != "full_information":
        initial = meter.call("initial_decision", answer, request, method)
        if initial["result"]["verdict"] != "underdetermined":
            raise RuntimeError("unexpected initial verdict")
        if not meter.call("verification_common", audit, request, initial):
            raise RuntimeError("initial audit failed")
        if method == "executable_obligations" and not meter.call(
            "verification_receipt", check, request, initial
        ):
            raise RuntimeError("initial receipt failed")

        def repair():
            if method == "executable_obligations":
                if initial["result"]["obligations"][0]["state"] != "open":
                    raise RuntimeError("missing evidence obligation")
            return {
                "from": "operator",
                "to": "collector",
                "request": "b_nonnegative",
                "scope": deepcopy(request["scope"]),
            }

        messages.append(meter.call("repair", repair))
        bit = meter.call(
            "representation",
            observation,
            request,
            "repair",
            "b_nonnegative",
            raw[1]["value"] >= 0,
        )
        request["observations"].append(bit)
        messages.append({"from": "collector", "to": "operator", "observations": [bit]})
    output = meter.call("final_decision", answer, request, method)
    if not meter.call("verification_common", audit, request, output):
        raise RuntimeError("final audit failed")
    if method == "executable_obligations" and not meter.call(
        "verification_receipt", check, request, output
    ):
        raise RuntimeError("final receipt failed")
    artifact = {
        "method": method,
        "request": request,
        "initial": initial,
        "output": output,
        "messages": messages,
    }

    def serialize():
        review = [{"request": request, "output": output}]
        if initial:
            initial_request = deepcopy(request)
            initial_request["observations"] = initial_request["observations"][:1]
            review.append({"request": initial_request, "output": initial})
        return (
            encoded(artifact) + b"\n",
            sum(len(encoded(m)) for m in messages),
            sum(len(encoded(item)) for item in review),
        )

    retained, wire_bytes, review_bytes = meter.call("serialization", serialize)
    return {
        "method": method,
        "source_sha256": digest(source),
        "acquired_sha256": digest(raw),
        "acquisition_reads": len(raw),
        "acquired_json_bytes": len(encoded(raw)),
        "repair_requests": int(initial is not None),
        "message_count": len(messages),
        "transmitted_json_bytes": wire_bytes,
        "review_material_json_bytes": review_bytes,
        "retained_jsonl_bytes": len(retained),
        "artifact_sha256": hashlib.sha256(retained).hexdigest(),
        "initial_verdict": initial["result"]["verdict"] if initial else None,
        "verdict": output["result"]["verdict"],
        "authorization": output["result"]["authorization"],
        "costs": meter.costs,
    }, retained


def run(repetitions=1, seed=731, states=None, retain=None):
    if type(repetitions) is not int or not 1 <= repetitions <= 60:
        raise ValueError("repetitions must be 1..60")
    indices = list(range(121)) if states is None else list(states)
    if not indices or any(type(a) is not int or not 0 <= a <= 120 for a in indices):
        raise ValueError("state indices must lie in 0..120")
    wall, cpu = time.perf_counter_ns(), time.process_time_ns()
    proof = check_proof({"theorem": "total_threshold", "premises": []})
    if proof["status"] != "checked":
        raise RuntimeError("shared proof preparation unavailable")
    preparation = {
        "wall_ns": time.perf_counter_ns() - wall,
        "cpu_ns": time.process_time_ns() - cpu,
        "proof": proof,
    }
    rng, rows = random.Random(seed), []
    orders = list(itertools.permutations(METHODS))
    for a in indices:
        rng.shuffle(orders)
        source = {
            "snapshot": f"synthetic-economics-{a:03d}",
            "total": 100,
            "b": 100 - a,
        }
        for repetition in range(repetitions):
            acquired = set()
            for position, method in enumerate(orders[repetition % 6]):
                row, artifact = trial(source, method)
                acquired.add(row["acquired_sha256"])
                expected = "supported" if a <= 100 else "refuted"
                expected_auth = "authorized_simulation" if a <= 100 else "denied"
                row.update(
                    state_index=a,
                    repetition=repetition,
                    position=position,
                    expected=expected,
                    expected_authorization=expected_auth,
                    correct=row["verdict"] == expected
                    and row["authorization"] == expected_auth,
                )
                if not row["correct"]:
                    raise RuntimeError("incorrect workflow result")
                row["artifact_line"] = len(rows) + 1
                if retain:
                    retain(artifact)
                rows.append(row)
            if len(acquired) != 1:
                raise RuntimeError("unequal acquired inputs")
    summary = {}
    for method in METHODS:
        group = [r for r in rows if r["method"] == method]
        summary[method] = {
            "cases": len(group),
            "correct": sum(r["correct"] for r in group),
        }
        for name in (
            "acquisition_reads",
            "acquired_json_bytes",
            "repair_requests",
            "message_count",
            "transmitted_json_bytes",
            "review_material_json_bytes",
            "retained_jsonl_bytes",
        ):
            summary[method][name] = sum(r[name] for r in group)
        summary[method]["costs"] = {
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
    return {
        "schema": "controlled-economics/2",
        "seed": seed,
        "repetitions": repetitions,
        "state_count": len(indices),
        "python": sys.version,
        "platform": platform.platform(),
        "processor": platform.processor(),
        "shared_proof_preparation": preparation,
        "payer_allocation_stipulated": PAYERS,
        "summary": summary,
        "rows": rows,
    }


def replay(directory):
    """Check retained answers independently; timing measurements are not rerun."""
    directory = Path(directory)
    manifest = json.loads((directory / "manifest.json").read_bytes())
    root = Path(__file__).resolve().parents[1]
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
    artifacts = (directory / "artifacts.jsonl").read_bytes().splitlines(keepends=True)
    if len(rows) != len(artifacts):
        raise ValueError("artifact count")
    for row, line in zip(rows, artifacts):
        if (
            hashlib.sha256(line).hexdigest() != row["artifact_sha256"]
            or len(line) != row["retained_jsonl_bytes"]
        ):
            raise ValueError("artifact binding")
        artifact = json.loads(line)
        r, output = artifact["request"], artifact["output"]
        if (
            artifact["method"] != row["method"]
            or row["verdict"] != output["result"]["verdict"]
            or row["authorization"] != output["result"]["authorization"]
        ):
            raise ValueError("row binding")
        if not audit(r, output):
            raise ValueError("answer audit")
        if row["method"] == "executable_obligations" and not check(r, output):
            raise ValueError("receipt audit")
        if artifact["initial"]:
            r = deepcopy(r)
            r["observations"] = r["observations"][:1]
            if not audit(r, artifact["initial"]):
                raise ValueError("initial audit")
            if row["method"] == "executable_obligations" and not check(
                r, artifact["initial"]
            ):
                raise ValueError("initial receipt audit")
    return {
        "replayed_artifacts": len(rows),
        "timings": "retained measurements, not rerun",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repetitions", type=int, default=1)
    parser.add_argument("--seed", type=int, default=731)
    parser.add_argument("--output", type=Path, help="new immutable result directory")
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    if args.replay:
        print(json.dumps(replay(args.replay), indent=2))
        return
    if args.output is None:
        print(json.dumps(run(args.repetitions, args.seed), indent=2, sort_keys=True))
        return
    args.output.mkdir(parents=True, exist_ok=False)
    with (args.output / "artifacts.jsonl").open("wb") as artifacts:
        result = run(args.repetitions, args.seed, retain=artifacts.write)
    rows = result.pop("rows")
    (args.output / "rows.jsonl").write_bytes(
        b"".join(encoded(row) + b"\n" for row in rows)
    )
    (args.output / "summary.json").write_bytes(encoded(result) + b"\n")
    root = Path(__file__).resolve().parents[1]
    sources = [
        p
        for folder in ("witnessed_decisions", "tests", "lean")
        for p in (root / folder).rglob("*")
        if p.suffix in (".py", ".lean")
    ]
    sources.append(root / "docs/economics_protocol.md")
    manifest = {
        "command": sys.argv,
        "source_sha256": {
            p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources)
        },
        "output_sha256": {
            p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in args.output.iterdir()
            if p.is_file()
        },
    }
    (args.output / "manifest.json").write_bytes(encoded(manifest) + b"\n")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    main()
