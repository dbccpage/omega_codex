"""Independent bit-profile assessment and retention check; no policy/assess calls."""

from copy import deepcopy
from itertools import combinations, product
import json

from .core import digest
from .checker import check, replay

WORLD = ["".join(w) for w in product("01", repeat=3)]
QUESTIONS = ("x", "y", "z", "xy", "xz", "yz", "xyz")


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


def check_round(row):
    try:
        _check_round(row)
        return True
    except (ValueError, TypeError, KeyError, IndexError, AssertionError):
        return False


def _check_round(row):
    def need(condition):
        if not condition:
            raise ValueError("round check")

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
    memory = deepcopy(row["memory_before"])
    need(type(memory) is list and len(memory) <= 3)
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
    if repair is None:
        need(not repair_reads and not row["repair_journal"])
    else:
        f = make_fixture(row["before_repair"], row["query"], available, scope)
        need(
            enc(repair["fixture"]) == enc(f)
            and type(repair["budget"]) is int
            and repair["budget"] == budget - row["offered_reads"]
        )
        check(f, repair["receipt"], repair["budget"])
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
            replay(f, repair["receipt"], expected, [], repair["budget"])
        else:
            need(not repair_reads and not row["repair_journal"])
    for p in repair_reads:
        add(p)
    verify_assessment(row["after_acquisition"], memory, reg, scope, t)
    a = row["after_acquisition"]
    q = row["query"]
    need(q == ("x", "xy", "z", "x", "yz", "xy", "xyz", "y", "xyz", "x")[t])
    if q in a["known"]:
        f = make_fixture(a, q, {}, scope)
        need(enc(row["certificate"]["fixture"]) == enc(f))
        check(f, row["certificate"]["receipt"], 0)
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
    need(row["journal_delta_bytes"] == sum(len(enc(e)) + 1 for e in events))
    if method == "ledger":
        need(bool(events))
        previous = row["journal_previous_head"]
        for event in events:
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
    for p in row["rejected_reports"]:
        need(not usable([{"kind": "raw", "packet": p}], reg, scope, t))
