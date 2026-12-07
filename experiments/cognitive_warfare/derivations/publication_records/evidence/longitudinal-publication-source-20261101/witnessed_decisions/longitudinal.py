"""A bounded experiment in retained query determination, loss and repair."""

import argparse
from copy import deepcopy
from itertools import combinations, product
import hashlib
import json
from pathlib import Path
import random
import sys
import time

from .core import digest, query_sufficient, solve
from .checker import check, replay as replay_plan
from .institution import Ledger, reserve_request

ROOT = Path(__file__).resolve().parents[1]
WORLDS = ["".join(w) for w in product("01", repeat=3)]
QUERIES = ("x", "y", "z", "xy", "xz", "yz", "xyz")
ASK = ("x", "xy", "z", "x", "yz", "xy", "xyz", "y", "xyz", "x")
METHODS = ("checklist", "ledger", "answer_only")
CONDITIONS = (
    "clean",
    "correspondence_loss",
    "withdrawal",
    "untrusted_report",
    "trusted_misreport",
)
OFFERS = {0: "x", 1: "y", 2: "z", 5: "x", 7: "y"}


def encoded(value):
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode()


def value(query, world):
    return sum(int(world["xyz".index(field)]) for field in query) % 2


def registry(condition, round_index):
    reg = {
        s: {"field": f, "active": round_index >= start, "linked": True}
        for s, f, start in (
            ("A1", "x", 0),
            ("B1", "y", 1),
            ("C1", "z", 2),
            ("B2", "y", 7),
        )
    }
    reg["A2"] = {
        "field": "x",
        "active": condition == "trusted_misreport" and 5 <= round_index < 7,
        "linked": True,
    }
    reg["A3"] = {
        "field": "x",
        "active": condition == "trusted_misreport" and round_index >= 7,
        "linked": True,
    }
    if condition == "correspondence_loss" and 5 <= round_index < 7:
        reg["A1"]["linked"] = False
    if condition == "withdrawal" and round_index >= 5:
        reg["B1"]["active"] = False
    if condition == "trusted_misreport" and round_index >= 5:
        reg["A1"]["active"] = False
    return reg


def channels(reg):
    # Prefer the newest admitted source, never relabel an old source's evidence.
    out = {}
    for source in ("A1", "B1", "C1", "A2", "B2", "A3"):
        if reg[source]["active"] and reg[source]["linked"]:
            out[reg[source]["field"]] = source
    return out


def packet(scope, source, field, bit, round_index, ordinal):
    body = {
        "scope": scope,
        "source": source,
        "field": field,
        "value": bit,
        "round": round_index,
        "id": f"{source}-{round_index}-{ordinal}",
        "units": "bit",
        "adapter": "bit-view/1",
    }
    return {**body, "sha256": digest(body)}


def admitted(p, reg, scope, round_index):
    try:
        return (
            type(p) is dict
            and set(p)
            == {
                "scope",
                "source",
                "field",
                "value",
                "round",
                "id",
                "units",
                "adapter",
                "sha256",
            }
            and p["scope"] == scope
            and p["units"] == "bit"
            and p["adapter"] == "bit-view/1"
            and type(p["value"]) is int
            and p["value"] in (0, 1)
            and type(p["round"]) is int
            and 0 <= p["round"] <= round_index
            and type(p["id"]) is str
            and bool(p["id"])
            and p["source"] in reg
            and reg[p["source"]]["active"] is True
            and reg[p["source"]]["linked"] is True
            and reg[p["source"]]["field"] == p["field"]
            and p["sha256"] == digest({k: v for k, v in p.items() if k != "sha256"})
        )
    except (KeyError, TypeError, ValueError):
        return False


def presentations(memory, reg, scope, round_index):
    out = []
    for item in memory:
        if item["kind"] == "raw":
            p = item["packet"]
            if admitted(p, reg, scope, round_index):
                out.append(
                    {
                        "query": p["field"],
                        "value": p["value"],
                        "dependencies": [p["source"]],
                    }
                )
        elif (
            item["kind"] == "answer"
            and item["scope"] == scope
            and item["query"] in QUERIES
            and type(item["value"]) is int
            and item["value"] in (0, 1)
            and item["dependencies"]
            and all(
                s in reg and reg[s]["active"] and reg[s]["linked"]
                for s in item["dependencies"]
            )
        ):
            out.append({k: item[k] for k in ("query", "value", "dependencies")})
    return out


def compatible(presented):
    return [
        w for w in WORLDS if all(value(p["query"], w) == p["value"] for p in presented)
    ]


def assess(memory, reg, scope, round_index):
    ps = presentations(memory, reg, scope, round_index)
    worlds = compatible(ps)
    known, unknown = {}, {}
    if worlds:
        for q in QUERIES:
            if query_sufficient(
                {w: 0 for w in worlds}, {w: value(q, w) for w in worlds}
            ):
                known[q] = value(q, worlds[0])
            else:
                unknown[q] = [
                    next(w for w in worlds if value(q, w) == bit) for bit in (0, 1)
                ]
    return {
        "presentations": ps,
        "compatible": worlds,
        "known": known,
        "unknown": unknown,
        "status": "consistent" if worlds else "inconsistent_evidence",
    }


def fixture(assessment, query, available, scope):
    worlds = assessment["compatible"]
    return {
        "models": worlds,
        "actions": {w: ["answer-" + str(value(query, w))] for w in worlds},
        "tests": {
            f: {"cost": 1, "outcomes": {w: str(value(f, w)) for w in worlds}}
            for f in sorted(available)
        },
        "assumptions": [
            "fixed synthetic three-bit world",
            "admitted source relations are truthful",
            "current source correspondence and cached derivations admitted",
        ],
        "context": {
            "scope": scope,
            "query": query,
            "presentation_sha256": digest(assessment["presentations"]),
        },
    }


class Oracle:
    def __init__(self, world, condition, scope, round_index, budget):
        if (
            world not in WORLDS
            or condition not in CONDITIONS
            or type(budget) is not int
            or not 0 <= budget <= 2
            or type(round_index) is not int
            or not 0 <= round_index < 10
            or type(scope) is not str
            or not scope
        ):
            raise ValueError("oracle domain/budget")
        self._world, self._condition = world, condition
        self.scope, self.round, self.budget = scope, round_index, budget
        self.spent, self.reads = 0, []

    def read(self, field):
        source = channels(registry(self._condition, self.round)).get(field)
        if source is None:
            raise ValueError("no admitted correspondence/source")
        if self.spent + 1 > self.budget:
            raise ValueError("unpaid observation refused")
        self.spent += 1
        bit = value(field, self._world)
        if source == "A2":
            bit = 1 - bit  # Deliberate violation of the declared observation relation.
        p = packet(self.scope, source, field, bit, self.round, len(self.reads))
        self.reads.append(p)
        return p


def retain_answer(previous, assessment, query, scope):
    if query not in assessment["known"]:
        return deepcopy(previous)
    ps = assessment["presentations"]
    for size in range(len(ps) + 1):
        for basis in combinations(ps, size):
            worlds = compatible(basis)
            if worlds and len({value(query, w) for w in worlds}) == 1:
                return [
                    {
                        "kind": "answer",
                        "query": query,
                        "value": assessment["known"][query],
                        "scope": scope,
                        "dependencies": sorted(
                            {s for p in basis for s in p["dependencies"]}
                        ),
                    }
                ]
    raise RuntimeError("determined query lacks a finite basis")


def round_step(memory, reg, scope, round_index, method, budget, oracle, journal=None):
    if (
        method not in METHODS
        or type(budget) is not int
        or not 0 <= budget <= 2
        or oracle.budget != budget
        or type(round_index) is not int
        or not 0 <= round_index < 10
        or oracle.round != round_index
        or oracle.scope != scope
        or oracle.spent != 0
    ):
        raise ValueError("round method/budget")
    start, cpu = time.perf_counter_ns(), time.process_time_ns()
    working = deepcopy(memory)
    event_start = len(journal.events) if journal else 0
    previous_head = (
        (journal.events[-1]["sha256"] if event_start else digest(journal.request))
        if journal
        else None
    )

    def record(kind, data):
        if journal:
            journal.append(kind, data)

    def add(p):
        if not admitted(p, reg, scope, round_index):
            raise ValueError("paid packet failed admission")
        if method == "answer_only":
            working.append({"kind": "raw", "packet": p})
        else:
            working[:] = [i for i in working if i["packet"]["field"] != p["field"]] + [
                {"kind": "raw", "packet": p}
            ]
        if len(working) > 3:
            raise RuntimeError("working presentation cap")
        record("testimony", {"operation": "paid_observation", "packet": p})

    record(
        "testimony",
        {"operation": "admission_state", "round": round_index, "registry": reg},
    )
    after_event = assess(working, reg, scope, round_index)
    query = ASK[round_index]
    rejected = []
    # Unsolicited reports have their own account, not a paid read or a truth label.
    if round_index == 5 and "unregistered_report" in reg:
        report = reg["unregistered_report"]
        if not admitted(report, reg, scope, round_index):
            rejected.append(report)
            record("testimony", {"operation": "rejected_report", "packet": report})
    offered_reads = 0
    offer = OFFERS.get(round_index)
    if (
        offer in channels(reg)
        and offer not in after_event["known"]
        and oracle.spent < budget
    ):
        add(oracle.read(offer))
        offered_reads = 1
    before_repair = assess(working, reg, scope, round_index)
    repair = None
    repair_journal = []
    if query not in before_repair["known"] and before_repair["compatible"]:
        f = fixture(before_repair, query, channels(reg), scope)
        remaining = budget - oracle.spent
        plan = solve(f, remaining)
        check(f, plan, remaining)
        repair = {"fixture": f, "receipt": plan, "budget": remaining}
        if plan["status"] == "certified":
            node = plan["tree"]
            while "test" in node:
                p = oracle.read(node["test"])
                add(p)
                repair_journal.append(
                    {
                        "test": p["field"],
                        "outcome": str(p["value"]),
                        "context": f["context"],
                        "source": "synthetic-oracle-v1",
                    }
                )
                node = node["children"][str(p["value"])]
            replay_plan(f, plan, repair_journal, [], remaining)
    after_acquisition = assess(working, reg, scope, round_index)
    certificate = None
    if query in after_acquisition["known"]:
        f = fixture(after_acquisition, query, {}, scope)
        receipt = solve(f, 0)
        check(f, receipt, 0)
        certificate = {"fixture": f, "receipt": receipt}
    retained = (
        retain_answer(memory, after_acquisition, query, scope)
        if method == "answer_only"
        else working
    )
    after_retention = assess(retained, reg, scope, round_index)
    record(
        "interpretation",
        {
            "operation": "round_answer",
            "round": round_index,
            "query": query,
            "answer": after_acquisition["known"].get(query),
            "certificate": certificate,
        },
    )
    events = journal.events[event_start:] if journal else []
    return {
        "round": round_index,
        "query": query,
        "method": method,
        "budget": budget,
        "scope": scope,
        "registry": reg,
        "memory_before": memory,
        "memory_after": retained,
        "after_event": after_event,
        "before_repair": before_repair,
        "after_acquisition": after_acquisition,
        "after_retention": after_retention,
        "certificate": certificate,
        "repair": repair,
        "repair_journal": repair_journal,
        "reads": deepcopy(oracle.reads),
        "rejected_reports": rejected,
        "observation_units": oracle.spent,
        "offered_reads": offered_reads,
        "repair_reads": len(oracle.reads) - offered_reads,
        "retained_state_bytes": len(encoded(retained)),
        "journal_events": events,
        "journal_delta_bytes": sum(len(encoded(e)) + 1 for e in events),
        "journal_head": events[-1]["sha256"] if events else None,
        "journal_previous_head": previous_head,
        "policy_wall_ns": time.perf_counter_ns() - start,
        "policy_cpu_ns": time.process_time_ns() - cpu,
    }


def design():
    rng = random.Random(1907)
    case = 0
    for world in WORLDS:
        for condition in CONDITIONS:
            for budget in (0, 1, 2):
                scope = f"episode-{rng.getrandbits(128):032x}"
                for method in METHODS[case % 3 :] + METHODS[: case % 3]:
                    yield scope, world, condition, budget, method
                case += 1


def genesis(scope):
    r = reserve_request()
    r["institution"] = "longitudinal-custody-only"
    r["scope"]["snapshot"] = scope
    r["policy"]["enabled"] = False
    return r


def score(row, world, previous):
    stages = {}
    for name in (
        "after_event",
        "before_repair",
        "after_acquisition",
        "after_retention",
    ):
        a = row[name]
        correct = [q for q, v in a["known"].items() if v == value(q, world)]
        stages[name] = {
            "correct": correct,
            "wrong": [q for q in a["known"] if q not in correct],
            "truth_in_family": world in a["compatible"],
        }
    retained = set(stages["after_retention"]["correct"])
    acquired = set(stages["after_acquisition"]["correct"])
    answer = row["after_acquisition"]["known"].get(row["query"])
    return {
        "stages": stages,
        "new_correct": sorted(retained - set(previous)),
        "lost_correct": sorted(set(previous) - retained),
        "compaction_lost_correct": sorted(acquired - retained),
        "target_outcome": "unresolved"
        if answer is None
        else "correct"
        if answer == value(row["query"], world)
        else "wrong",
    }


def episode(scope, world, condition, budget, method):
    from .longitudinal_checker import check_round, check_truth

    memory, rows, labels, previous = [], [], [], []
    initial = genesis(scope) if method == "ledger" else None
    journal = Ledger(initial) if initial else None
    for r in range(10):
        reg = registry(condition, r)
        if condition == "untrusted_report" and r == 5:
            reg["unregistered_report"] = packet(
                scope, "unregistered", "x", 1 - value("x", world), r, 0
            )
        oracle = Oracle(world, condition, scope, r, budget)
        row = round_step(memory, reg, scope, r, method, budget, oracle, journal)
        started = time.perf_counter_ns()
        if not check_round(row):
            raise RuntimeError("independent longitudinal check failed")
        row["independent_check_wall_ns"] = time.perf_counter_ns() - started
        truth = score(row, world, previous)
        if not check_truth(row, truth, world, previous):
            raise RuntimeError("independent truth adjudication failed")
        previous = truth["stages"]["after_retention"]["correct"]
        rows.append(row)
        labels.append(truth)
        memory = deepcopy(row["memory_after"])
    if journal:
        Ledger.replay(initial, journal.events, journal.events[-1]["sha256"])
    return rows, labels, initial


def summarize(rows, labels):
    out = {}
    for condition in CONDITIONS:
        for budget in (0, 1, 2):
            for method in METHODS:
                group = [
                    (r, l)
                    for r, l in zip(rows, labels)
                    if r["condition"] == condition
                    and r["budget"] == budget
                    and r["method"] == method
                ]
                out[f"{condition}/{budget}/{method}"] = {
                    "rounds": len(group),
                    "correct_targets": sum(
                        l["target_outcome"] == "correct" for r, l in group
                    ),
                    "wrong_targets": sum(
                        l["target_outcome"] == "wrong" for r, l in group
                    ),
                    "unresolved_targets": sum(
                        l["target_outcome"] == "unresolved" for r, l in group
                    ),
                    "retained_correct_query_rounds": sum(
                        len(l["stages"]["after_retention"]["correct"]) for r, l in group
                    ),
                    "retained_wrong_query_rounds": sum(
                        len(l["stages"]["after_retention"]["wrong"]) for r, l in group
                    ),
                    "compaction_lost_correct": sum(
                        len(l["compaction_lost_correct"]) for r, l in group
                    ),
                    "new_correct": sum(len(l["new_correct"]) for r, l in group),
                    "lost_correct": sum(len(l["lost_correct"]) for r, l in group),
                    "rejected_reports": sum(
                        len(r["rejected_reports"]) for r, l in group
                    ),
                    **{
                        k: sum(r[k] for r, l in group)
                        for k in (
                            "observation_units",
                            "repair_reads",
                            "offered_reads",
                            "policy_wall_ns",
                            "policy_cpu_ns",
                            "independent_check_wall_ns",
                            "retained_state_bytes",
                            "journal_delta_bytes",
                        )
                    },
                    "retained_correct_by_round": [
                        sum(
                            len(l["stages"]["after_retention"]["correct"])
                            for r, l in group
                            if r["round"] == t
                        )
                        for t in range(10)
                    ],
                }
    return out


def sources():
    return [
        ROOT / p
        for p in (
            "witnessed_decisions/__init__.py",
            "witnessed_decisions/longitudinal.py",
            "witnessed_decisions/longitudinal_checker.py",
            "witnessed_decisions/core.py",
            "witnessed_decisions/checker.py",
            "witnessed_decisions/institution.py",
            "witnessed_decisions/institution_checker.py",
            "witnessed_decisions/proofs.py",
            "tests/test_longitudinal.py",
            "docs/longitudinal_protocol.md",
            "docs/research_programme.md",
        )
    ]


def campaign(path):
    path.mkdir(parents=True, exist_ok=False)
    rows, labels, headers = [], [], []
    with (
        (path / "rounds.jsonl").open("wb") as raw,
        (path / "truth.jsonl").open("wb") as truth,
    ):
        for index, (scope, world, condition, budget, method) in enumerate(design()):
            rr, ll, initial = episode(scope, world, condition, budget, method)
            headers.append(
                {
                    "episode": index,
                    "scope": scope,
                    "condition": condition,
                    "budget": budget,
                    "method": method,
                    "ledger_genesis": initial,
                }
            )
            for row, label in zip(rr, ll):
                row.update(episode=index, condition=condition)
                label.update(episode=index, round=row["round"], world=world)
                raw.write(encoded(row) + b"\n")
                truth.write(encoded(label) + b"\n")
                rows.append(row)
                labels.append(label)
    (path / "episodes.json").write_bytes(encoded(headers) + b"\n")
    report = {
        "schema": "institutional-learning/2",
        "python": sys.version,
        "episodes": len(headers),
        "rounds": len(rows),
        "summary": summarize(rows, labels),
        "units": "declared observation reads; clocks in nanoseconds; storage in UTF-8 bytes",
    }
    (path / "summary.json").write_bytes(encoded(report) + b"\n")
    manifest = {
        "command": [sys.executable, *sys.argv],
        "source_sha256": {
            p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sources()
        },
        "output_sha256": {
            p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in path.iterdir()
        },
    }
    (path / "manifest.json").write_bytes(encoded(manifest) + b"\n")
    return {"episodes": len(headers), "rounds": len(rows)}


def replay(path):
    from .longitudinal_checker import check_episode, check_round, check_coverage

    manifest = json.loads((path / "manifest.json").read_bytes())
    if set(manifest["source_sha256"]) != {
        p.relative_to(ROOT).as_posix() for p in sources()
    } or set(manifest["output_sha256"]) != {
        "episodes.json",
        "rounds.jsonl",
        "truth.jsonl",
        "summary.json",
    }:
        raise ValueError("manifest inventory")
    for inventory, base in (("source_sha256", ROOT), ("output_sha256", path)):
        for name, sha in manifest[inventory].items():
            if hashlib.sha256((base / name).read_bytes()).hexdigest() != sha:
                raise ValueError("source/output drift: " + name)
    rows = [json.loads(l) for l in (path / "rounds.jsonl").read_bytes().splitlines()]
    labels = [json.loads(l) for l in (path / "truth.jsonl").read_bytes().splitlines()]
    headers = json.loads((path / "episodes.json").read_bytes())
    schedule = list(design())
    if len(rows) != 3600 or len(labels) != 3600 or len(headers) != len(schedule):
        raise ValueError("coverage")
    if not check_coverage(headers, [l["world"] for l in labels[::10]]):
        raise ValueError("independent factorial coverage")
    for index, (scope, world, condition, budget, method) in enumerate(schedule):
        expected_rows, expected_labels, initial = episode(
            scope, world, condition, budget, method
        )
        expected_header = {
            "episode": index,
            "scope": scope,
            "condition": condition,
            "budget": budget,
            "method": method,
            "ledger_genesis": initial,
        }
        if encoded(headers[index]) != encoded(expected_header):
            raise ValueError("episode design")
        if not check_episode(
            rows[index * 10 : index * 10 + 10],
            labels[index * 10 : index * 10 + 10],
            headers[index],
            world,
        ):
            raise ValueError("independent longitudinal history/truth check")
        for r, (expected, label) in enumerate(zip(expected_rows, expected_labels)):
            row = rows[index * 10 + r]
            expected.update(episode=index, condition=condition)
            label.update(episode=index, round=r, world=world)
            if set(row) != set(expected):
                raise ValueError("round inventory")
            if not check_round(row) or encoded(labels[index * 10 + r]) != encoded(
                label
            ):
                raise ValueError("assessment/truth scores")
            for key in expected:
                if key in (
                    "policy_wall_ns",
                    "policy_cpu_ns",
                    "independent_check_wall_ns",
                ):
                    if type(row[key]) is not int or row[key] < 0:
                        raise ValueError("clock")
                elif encoded(row[key]) != encoded(expected[key]):
                    raise ValueError("transition/account mismatch: " + key)
    report = json.loads((path / "summary.json").read_bytes())
    if (
        set(report) != {"schema", "python", "episodes", "rounds", "summary", "units"}
        or report["schema"] != "institutional-learning/2"
        or type(report["episodes"]) is not int
        or report["episodes"] != len(headers)
        or type(report["rounds"]) is not int
        or report["rounds"] != len(rows)
        or report["units"]
        != "declared observation reads; clocks in nanoseconds; storage in UTF-8 bytes"
        or type(report["python"]) is not str
        or encoded(report["summary"]) != encoded(summarize(rows, labels))
    ):
        raise ValueError("summary")
    return {
        "episodes": len(headers),
        "rounds": len(rows),
        "transitions_queries_costs_and_custody": "checked",
        "independent_history_interventions_and_truth": "checked",
        "clocks": "retained, not reproduced",
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--output", type=Path)
    g.add_argument("--replay", type=Path)
    args = p.parse_args()
    print(
        json.dumps(
            replay(args.replay) if args.replay else campaign(args.output), indent=2
        )
    )
