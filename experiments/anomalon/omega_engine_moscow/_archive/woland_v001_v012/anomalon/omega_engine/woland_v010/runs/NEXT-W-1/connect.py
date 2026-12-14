"""Verify adjacent collapse and independently reconstruct the historical v001 mining rows."""
import json
from itertools import groupby
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
sys.path.insert(0, str(ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1"))
from replay import Case, refused, run, sha, success, wire

VERSION = "v010"
RECORDED = [
    "op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e",
    "op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9",
    "op_97f2f4a6ee01dd786c7ea39c686b3043efd36dfb513b732e8cd3356c50cad546",
]
IDENTITY_FIELDS = ("arity", "input_colours", "output_colour", "stage_sequence")
TRACE_PATH = ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json"


def identity(row):
    return {key: row[key] for key in IDENTITY_FIELDS}


def historical_case():
    body = json.loads(TRACE_PATH.read_text(encoding="utf-8"))
    groups = {}
    for trace in body["traces"]:
        fields = identity(trace)
        material = wire(fields, sort=True)
        if material not in groups:
            groups[material] = {**fields, "operad_id":"op_" + sha(material),
                                "trace_ids":[], "outcome_count":0, "residual_note":""}
        row = groups[material]
        row["trace_ids"].append(trace["trace_id"])
        row["outcome_count"] += int(trace["check_passed"] is True)
    rows = list(groups.values())
    if [r["operad_id"] for r in rows] != RECORDED:
        raise ValueError("historical input no longer reconstructs the prescribed ids in order")
    return Case("historical_mine", "v001", "mine-operads", body, {"ok": True, "operads":rows})


def cases(_profile):
    rows = [Case("older_command", "v009", "collapse", ["A"],
                 {**refused("unknown command: collapse"), "authorized_by":None}, 1)]
    for label, labels in [
        ("single", ["A"]), ("identical", ["A","A"]), ("triple", ["A","A","A"]),
        ("prefix_run", ["A","A","B"]), ("distinct", ["A","B"]), ("separated", ["A","B","A"]),
        ("several_runs", ["B","B","A","A","B","B"]), ("unicode", ["é","e\u0301","é"]),
        ("spaces_are_data", [" "," ","  "])
    ]:
        collapsed = [name for name, _ in groupby(labels)]
        rows.append(Case(label,VERSION,"collapse",labels,success({"labels":collapsed})))
    for label, body, error in [("empty", [], "EMPTY_LABEL_LIST"),
                               ("bad_tail", ["A",""], "NONEMPTY_LABEL_REQUIRED"),
                               ("number", ["A",1.0], "NONEMPTY_LABEL_REQUIRED"),
                               ("wrapped", {"op":"labels","labels":["A"]}, "body must be an array")]:
        rows.append(Case(label,VERSION,"collapse",body,refused(error),1))
    rows.append(historical_case())
    return rows


def validate(case, payload):
    if case.version != "v001":
        return []
    rows = payload.get("operads")
    if not isinstance(rows, list) or any(not isinstance(row, dict) for row in rows):
        return ["historical miner omitted an operad record"]
    if [r.get("operad_id") for r in rows] != RECORDED:
        return ["historical ids or order changed"]
    for row in rows:
        if not all(key in row for key in IDENTITY_FIELDS):
            return ["historical identity field is missing"]
        if "op_" + sha(wire(identity(row), sort=True)) != row["operad_id"]:
            return ["historical id disagrees with the returned row"]
    return []


def self_cases():
    rows = cases("offline")
    good = next(c for c in rows if c.label == "distinct")
    bad = next(c for c in rows if c.label == "empty")
    return good, bad, lambda reply: reply["row"].update(labels=["A"])


if __name__ == "__main__":
    run(__file__, VERSION, cases, validate, self_cases)
