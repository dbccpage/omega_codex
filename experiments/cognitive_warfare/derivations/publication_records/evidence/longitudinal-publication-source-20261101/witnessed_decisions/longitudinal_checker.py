"""Independent bit-profile assessment and retention check; no policy/assess calls."""

from copy import deepcopy
from itertools import combinations, product
import json

from .core import digest
from .checker import check, replay

WORLD = ["".join(w) for w in product("01", repeat=3)]
QUESTIONS = ("x", "y", "z", "xy", "xz", "yz", "xyz")
SOURCES = {"A1": "x", "B1": "y", "C1": "z", "B2": "y", "A2": "x", "A3": "x"}
ASKED = ("x", "xy", "z", "x", "yz", "xy", "xyz", "y", "xyz", "x")
CONDITIONS = {
    "clean",
    "correspondence_loss",
    "withdrawal",
    "untrusted_report",
    "trusted_misreport",
}


def enc(v):
    return json.dumps(
        v, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode()


def parity(q, w):
    return sum(int(w[i]) for i, f in enumerate("xyz") if f in q) % 2


def usable(memory, reg, scope, t):
    out = []
    for item in memory:
        if item["kind"] == "raw":
            if set(item) != {"kind", "packet"}:
                raise ValueError("raw presentation envelope")
            p = item["packet"]
            if set(p) != {
                "scope",
                "source",
                "field",
                "value",
                "round",
                "id",
                "units",
                "adapter",
                "sha256",
            }:
                continue
            source = reg.get(p["source"], {})
            valid = (
                source.get("active") is True
                and source.get("linked") is True
                and source.get("field") == p["field"]
                and p["field"] in "xyz"
                and len(p["field"]) == 1
                and p["scope"] == scope
                and p["units"] == "bit"
                and p["adapter"] == "bit-view/1"
                and type(p["value"]) is int
                and p["value"] in (0, 1)
                and type(p["round"]) is int
                and 0 <= p["round"] <= t
                and type(p["id"]) is str
                and bool(p["id"])
                and digest({k: v for k, v in p.items() if k != "sha256"}) == p["sha256"]
            )
            if valid:
                out.append(
                    {
                        "query": p["field"],
                        "value": p["value"],
                        "dependencies": [p["source"]],
                    }
                )
        elif item["kind"] == "answer":
            if (
                set(item) != {"kind", "query", "value", "scope", "dependencies"}
                or item["query"] not in QUESTIONS
                or item["scope"] != scope
                or type(item["value"]) is not int
                or item["value"] not in (0, 1)
            ):
                raise ValueError("answer presentation")
            deps = item["dependencies"]
            if type(deps) is not list or not deps or deps != sorted(set(deps)):
                raise ValueError("dependencies")
            if all(
                s in reg
                and reg[s].get("active") is True
                and reg[s].get("linked") is True
                for s in deps
            ):
                out.append({k: item[k] for k in ("query", "value", "dependencies")})
        else:
            raise ValueError("presentation kind")
    return out


def worlds(ps):
    return [w for w in WORLD if all(parity(p["query"], w) == p["value"] for p in ps)]


def verify_assessment(a, memory, reg, scope, t):
    ps = usable(memory, reg, scope, t)
    possible = worlds(ps)
    if enc(a["presentations"]) != enc(ps) or enc(a["compatible"]) != enc(possible):
        raise ValueError("compatible family")
    known, unknown = {}, {}
    if possible:
        for q in QUESTIONS:
            zeros = [w for w in possible if parity(q, w) == 0]
            ones = [w for w in possible if parity(q, w) == 1]
            if not zeros or not ones:
                known[q] = int(bool(ones))
            else:
                unknown[q] = [zeros[0], ones[0]]
    expected = {
        "presentations": ps,
        "compatible": possible,
        "known": known,
        "unknown": unknown,
        "status": "consistent" if possible else "inconsistent_evidence",
    }
    if enc(a) != enc(expected):
        raise ValueError("query determination/counterexample")


def make_fixture(a, q, available, scope):
    possible = a["compatible"]
    return {
        "models": possible,
        "actions": {w: ["answer-" + str(parity(q, w))] for w in possible},
        "tests": {
            f: {"cost": 1, "outcomes": {w: str(parity(f, w)) for w in possible}}
            for f in sorted(available)
        },
        "assumptions": [
            "fixed synthetic three-bit world",
            "admitted source relations are truthful",
            "current source correspondence and cached derivations admitted",
        ],
        "context": {
            "scope": scope,
            "query": q,
            "presentation_sha256": digest(a["presentations"]),
        },
    }


def checked_plan(fixture, receipt, budget):
    """Reject coerced numeric types and unregistered receipt fields before replay."""
    if type(receipt["version"]) is not int or type(receipt["budget"]) is not int:
        raise ValueError("plan scalar types")
    required = {
        "version",
        "fixture_sha256",
        "assumptions",
        "target",
        "budget",
        "replay",
        "status",
    }
    if receipt["status"] == "impossible":
        required.add("certificate")
    else:
        required |= {"tree", "worst_cost"}
        if type(receipt["worst_cost"]) is not int:
            raise ValueError("plan cost type")

        def shape(node, depth=0):
            if depth > 3:
                raise ValueError("bit-profile tree depth")
            if "test" in node:
                if (
                    set(node) != {"test", "children"}
                    or type(node["children"]) is not dict
                ):
                    raise ValueError("plan branch envelope")
                for child in node["children"].values():
                    shape(child, depth + 1)
            elif set(node) != {"models", "action"}:
                raise ValueError("plan leaf envelope")

        shape(receipt["tree"])
    if set(receipt) != required:
        raise ValueError("plan envelope")
    check(fixture, receipt, budget)


def check_round(row):
    try:
        _check_round(row)
        return True
    except (
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        AttributeError,
        AssertionError,
    ):
        return False


def _check_round(row):
    def need(condition):
        if not condition:
            raise ValueError("round check")

    required = {
        "round",
        "query",
        "method",
        "budget",
        "scope",
        "registry",
        "memory_before",
        "memory_after",
        "after_event",
        "before_repair",
        "after_acquisition",
        "after_retention",
        "certificate",
        "repair",
        "repair_journal",
        "reads",
        "rejected_reports",
        "observation_units",
        "offered_reads",
        "repair_reads",
        "retained_state_bytes",
        "journal_events",
        "journal_delta_bytes",
        "journal_head",
        "journal_previous_head",
        "policy_wall_ns",
        "policy_cpu_ns",
    }
    need(
        required
        <= set(row)
        <= required | {"independent_check_wall_ns", "episode", "condition"}
    )
    need(("episode" in row) == ("condition" in row))
    if "independent_check_wall_ns" in row:
        need(
            type(row["independent_check_wall_ns"]) is int
            and row["independent_check_wall_ns"] >= 0
        )
    t, budget, scope, method = row["round"], row["budget"], row["scope"], row["method"]
    need(type(t) is int and 0 <= t < 10 and type(budget) is int and 0 <= budget <= 2)
    need(
        type(scope) is str
        and bool(scope)
        and method in ("ledger", "checklist", "answer_only")
    )
    for k in (
        "observation_units",
        "offered_reads",
        "repair_reads",
        "retained_state_bytes",
        "journal_delta_bytes",
        "policy_wall_ns",
        "policy_cpu_ns",
    ):
        need(type(row[k]) is int and row[k] >= 0)
    reg = row["registry"]
    need(set(reg) in (set(SOURCES), set(SOURCES) | {"unregistered_report"}))
    for source, field in SOURCES.items():
        need(set(reg[source]) == {"field", "active", "linked"})
        need(reg[source]["field"] == field)
        need(
            type(reg[source]["active"]) is bool and type(reg[source]["linked"]) is bool
        )
    memory = deepcopy(row["memory_before"])
    need(type(memory) is list and len(memory) <= 3)
    if method == "answer_only":
        need(len(memory) <= 1 and all(i["kind"] == "answer" for i in memory))
    else:
        need(all(i["kind"] == "raw" for i in memory))
        need(len({i["packet"]["field"] for i in memory}) == len(memory))
    verify_assessment(row["after_event"], memory, reg, scope, t)
    available = {}
    for source in ("A1", "B1", "C1", "A2", "B2", "A3"):
        if reg[source]["active"] and reg[source]["linked"]:
            available[reg[source]["field"]] = source
    reads = row["reads"]
    need(type(reads) is list and len(reads) == row["observation_units"] <= budget)
    need(
        row["offered_reads"] in (0, 1)
        and row["repair_reads"] + row["offered_reads"] == len(reads)
    )
    offer = {0: "x", 1: "y", 2: "z", 5: "x", 7: "y"}.get(t)
    need(
        row["offered_reads"]
        == int(
            offer in available
            and offer not in row["after_event"]["known"]
            and budget > 0
        )
    )

    def add(p):
        need(p["source"] == available.get(p["field"]))
        singleton = [{"kind": "raw", "packet": p}]
        need(len(usable(singleton, reg, scope, t)) == 1)
        if method == "answer_only":
            memory.extend(singleton)
        else:
            memory[:] = [
                i for i in memory if i["packet"]["field"] != p["field"]
            ] + singleton
        need(len(memory) <= 3)

    for i, p in enumerate(reads):
        need(p["round"] == t and p["id"] == f"{p['source']}-{t}-{i}")
    for p in reads[: row["offered_reads"]]:
        need(p["field"] == {0: "x", 1: "y", 2: "z", 5: "x", 7: "y"}.get(t))
        add(p)
    verify_assessment(row["before_repair"], memory, reg, scope, t)
    repair_reads = reads[row["offered_reads"] :]
    repair = row["repair"]
    need(
        (repair is not None)
        == (
            row["query"] not in row["before_repair"]["known"]
            and bool(row["before_repair"]["compatible"])
        )
    )
    if repair is None:
        need(not repair_reads and not row["repair_journal"])
    else:
        f = make_fixture(row["before_repair"], row["query"], available, scope)
        need(
            enc(repair["fixture"]) == enc(f)
            and type(repair["budget"]) is int
            and repair["budget"] == budget - row["offered_reads"]
        )
        checked_plan(f, repair["receipt"], repair["budget"])
        if repair["receipt"]["status"] == "certified":
            expected = [
                {
                    "test": p["field"],
                    "outcome": str(p["value"]),
                    "context": f["context"],
                    "source": "synthetic-oracle-v1",
                }
                for p in repair_reads
            ]
            need(enc(expected) == enc(row["repair_journal"]))
            result = replay(f, repair["receipt"], expected, [], repair["budget"])
            need(result["status"] == "no_action_mandate")
            need(result["spent"] == len(repair_reads))
        else:
            need(not repair_reads and not row["repair_journal"])
    for p in repair_reads:
        add(p)
    verify_assessment(row["after_acquisition"], memory, reg, scope, t)
    a = row["after_acquisition"]
    q = row["query"]
    need(q == ASKED[t])
    if q in a["known"]:
        f = make_fixture(a, q, {}, scope)
        need(enc(row["certificate"]["fixture"]) == enc(f))
        checked_plan(f, row["certificate"]["receipt"], 0)
        need(row["certificate"]["receipt"]["status"] == "certified")
    else:
        need(row["certificate"] is None)
    expected = memory
    if method == "answer_only":
        expected = deepcopy(row["memory_before"])
        if q in a["known"]:
            found = False
            ps = usable(memory, reg, scope, t)
            for size in range(len(ps) + 1):
                for basis in combinations(ps, size):
                    possible = worlds(basis)
                    if possible and len({parity(q, w) for w in possible}) == 1:
                        expected = [
                            {
                                "kind": "answer",
                                "query": q,
                                "value": a["known"][q],
                                "scope": scope,
                                "dependencies": sorted(
                                    {s for p in basis for s in p["dependencies"]}
                                ),
                            }
                        ]
                        found = True
                        break
                if found:
                    break
            need(found)
    need(
        enc(row["memory_after"]) == enc(expected)
        and row["retained_state_bytes"] == len(enc(expected))
    )
    verify_assessment(row["after_retention"], expected, reg, scope, t)
    events = row["journal_events"]
    rejected = []
    if t == 5 and "unregistered_report" in reg:
        p = reg["unregistered_report"]
        need(not usable([{"kind": "raw", "packet": p}], reg, scope, t))
        rejected.append(p)
    need(enc(row["rejected_reports"]) == enc(rejected))
    need(row["journal_delta_bytes"] == sum(len(enc(e)) + 1 for e in events))
    if method == "ledger":
        expected_events = [
            ("testimony", {"operation": "admission_state", "round": t, "registry": reg})
        ]
        expected_events += [
            ("testimony", {"operation": "rejected_report", "packet": p})
            for p in rejected
        ]
        expected_events += [
            ("testimony", {"operation": "paid_observation", "packet": p}) for p in reads
        ]
        expected_events.append(
            (
                "interpretation",
                {
                    "operation": "round_answer",
                    "round": t,
                    "query": q,
                    "answer": a["known"].get(q),
                    "certificate": row["certificate"],
                },
            )
        )
        need(len(events) == len(expected_events))
        previous = row["journal_previous_head"]
        for event, (kind, data) in zip(events, expected_events):
            need(set(event) == {"sequence", "previous", "kind", "data", "sha256"})
            need(event["kind"] == kind and enc(event["data"]) == enc(data))
            need(
                type(event["sequence"]) is int
                and event["sequence"] >= 0
                and event["previous"] == previous
            )
            need(
                event["sha256"]
                == digest({k: v for k, v in event.items() if k != "sha256"})
            )
            previous = event["sha256"]
        need(previous == row["journal_head"])
    else:
        need(
            not events
            and row["journal_head"] is None
            and row["journal_previous_head"] is None
        )


def check_truth(row, label, world, previous):
    """Independent post-policy truth scoring; never called by the actor policy."""
    try:
        if world not in WORLD:
            return False
        stages = {}
        for stage in (
            "after_event",
            "before_repair",
            "after_acquisition",
            "after_retention",
        ):
            a = row[stage]
            correct = [
                q
                for q in QUESTIONS
                if q in a["known"] and a["known"][q] == parity(q, world)
            ]
            stages[stage] = {
                "correct": correct,
                "wrong": [q for q in QUESTIONS if q in a["known"] and q not in correct],
                "truth_in_family": world in a["compatible"],
            }
        kept, acquired = (
            set(stages[s]["correct"]) for s in ("after_retention", "after_acquisition")
        )
        q = row["query"]
        outcome = (
            "unresolved"
            if q not in row["after_acquisition"]["known"]
            else (
                "correct"
                if row["after_acquisition"]["known"][q] == parity(q, world)
                else "wrong"
            )
        )
        expected = {
            "stages": stages,
            "new_correct": sorted(kept - set(previous)),
            "lost_correct": sorted(set(previous) - kept),
            "compaction_lost_correct": sorted(acquired - kept),
            "target_outcome": outcome,
        }
        if "episode" in row:
            expected.update(episode=row["episode"], round=row["round"], world=world)
        return enc(label) == enc(expected)
    except (ValueError, TypeError, KeyError, IndexError):
        return False


def check_coverage(headers, worlds):
    """Require the full factorial independently of the producer's design iterator."""
    try:
        methods = ("checklist", "ledger", "answer_only")
        expected = set(product(WORLD, CONDITIONS, (0, 1, 2), methods))
        if len(headers) != len(expected) or len(worlds) != len(headers):
            return False
        cases, scopes = set(), {}
        for i, (header, world) in enumerate(zip(headers, worlds)):
            if type(header["episode"]) is not int or header["episode"] != i:
                return False
            if type(header["budget"]) is not int:
                return False
            group = (world, header["condition"], header["budget"])
            cases.add((*group, header["method"]))
            scopes.setdefault(group, set()).add(header["scope"])
        return (
            cases == expected
            and all(len(s) == 1 for s in scopes.values())
            and (len({scope for s in scopes.values() for scope in s}) == len(scopes))
        )
    except (ValueError, TypeError, KeyError):
        return False


def check_episode(rows, labels, header, world):
    """Bind independently checked rounds to history and the declared intervention."""
    try:
        condition, method = header["condition"], header["method"]
        if (
            condition not in CONDITIONS
            or world not in WORLD
            or len(rows) != 10
            or len(labels) != 10
        ):
            return False
        memory, previous, sequence = [], [], 0
        head = digest(header["ledger_genesis"]) if method == "ledger" else None
        for t, (row, label) in enumerate(zip(rows, labels)):
            if not check_round(row) or row["round"] != t:
                return False
            for k in ("scope", "method", "budget", "condition", "episode"):
                if enc(row[k]) != enc(header[k]):
                    return False
            if enc(row["memory_before"]) != enc(memory):
                return False
            active = {
                s
                for s, start in {"A1": 0, "B1": 1, "C1": 2, "B2": 7}.items()
                if t >= start
            }
            if condition == "trusted_misreport":
                active |= {"A2"} if 5 <= t < 7 else {"A3"} if t >= 7 else set()
            reg = {
                s: {
                    "field": f,
                    "active": s in active,
                    "linked": not (
                        s == "A1" and condition == "correspondence_loss" and 5 <= t < 7
                    ),
                }
                for s, f in SOURCES.items()
            }
            if condition == "withdrawal" and t >= 5:
                reg["B1"]["active"] = False
            if condition == "trusted_misreport" and t >= 5:
                reg["A1"]["active"] = False
            if condition == "untrusted_report" and t == 5:
                body = {
                    "scope": header["scope"],
                    "source": "unregistered",
                    "field": "x",
                    "value": 1 - int(world[0]),
                    "round": 5,
                    "id": "unregistered-5-0",
                    "units": "bit",
                    "adapter": "bit-view/1",
                }
                reg["unregistered_report"] = {**body, "sha256": digest(body)}
            if enc(row["registry"]) != enc(reg):
                return False
            for observation in row["reads"]:
                bit = int(world["xyz".index(observation["field"])])
                if observation["value"] != (
                    1 - bit if observation["source"] == "A2" else bit
                ):
                    return False
            if not check_truth(row, label, world, previous):
                return False
            if method == "ledger":
                if row["journal_previous_head"] != head:
                    return False
                for event in row["journal_events"]:
                    if (
                        type(event["sequence"]) is not int
                        or event["sequence"] != sequence
                    ):
                        return False
                    sequence += 1
                head = row["journal_head"]
            previous = label["stages"]["after_retention"]["correct"]
            memory = row["memory_after"]
        return True
    except (ValueError, TypeError, KeyError, IndexError, AttributeError):
        return False
