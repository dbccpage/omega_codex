#!/usr/bin/env python3
"""Replay the Anomalon corpus analysis with a disposable in-memory index."""
import argparse
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def records_from(path):
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream if line.strip()]


def mine(repo, trees, pilot):
    package = repo / "omega_engine" / "alephir"
    if not (package / "aleph_ir").is_dir():
        raise ValueError("Pass --repo pointing at an omega_codex checkout with omega_engine/alephir")
    sys.path.insert(0, str(package))
    from aleph_ir.domain import ir
    from aleph_ir.infrastructure import corpus, index_builds, index_schema

    records = records_from(trees)
    by_name = {r["name"]: r for r in records}

    result = {"export_records": len(records)}

    # ---- 1. The three law trees through the repo's factor/restore -----------
    law_trees = {
        "addLaw(type_tree)": by_name["addLaw"]["type_tree"],
        "maxLaw(type_tree)": by_name["maxLaw"]["type_tree"],
        "mulLaw(body_tree)": by_name["mulLaw"]["body_tree"],
    }
    facts = {}
    for label, tree in law_trees.items():
        pattern, names = corpus.factor(tree)
        round_trip = corpus.wire(corpus.restore(pattern, names)) == corpus.wire(tree)
        facts[label] = dict(pattern=pattern, names=names, round_trip=round_trip)

    patterns_equal = (
        facts["addLaw(type_tree)"]["pattern"] == facts["maxLaw(type_tree)"]["pattern"]
        == facts["mulLaw(body_tree)"]["pattern"]
    )
    all_round_trip = all(f["round_trip"] for f in facts.values())
    result["law_trees"] = {
        "one_shared_pattern": patterns_equal,
        "all_restore_exact": all_round_trip,
        "names": {label: f["names"] for label, f in facts.items()},
    }
    # The varying slot across the three residual name lists.
    name_lists = [f["names"] for f in facts.values()]
    varying = [] if not patterns_equal else [
        i for i in range(len(name_lists[0]))
        if len({json.dumps(nl[i]) for nl in name_lists}) > 1
    ]
    result["law_trees"]["varying_slots"] = varying

    # The refutation wraps the law in `Not`, so its pattern differs.
    refuted_pattern, _ = corpus.factor(by_name["mulLawRefuted"]["type_tree"])
    result["law_trees"]["refutation_pattern_differs"] = (
        refuted_pattern != facts["addLaw(type_tree)"]["pattern"]
    )

    # ---- 2. Real ingest + mine over pilot corpus and this module ------------
    conn = index_schema.connect(":memory:")
    index_schema.init_db(conn)
    pilot_records = [ir.DeclRecord.from_json(r) for r in records_from(pilot)] if pilot else []
    stats_pilot = index_builds.ingest_records(conn, pilot_records, owner="pilot") if pilot else None
    tree_records = [ir.DeclRecord.from_json(r) for r in records]
    stats_trees = index_builds.ingest_records(conn, tree_records, owner="AnomalonTrees")
    result["ingest"] = {"pilot": stats_pilot, "anomalon_trees": stats_trees}

    mined = corpus.mine(conn, limit=2000)
    result["mine_summary"] = {
        "distinct_types": mined["distinct_types"],
        "refused": mined["refused"],
        "candidate_groups": len(mined["candidates"]),
    }

    # Locate the pattern groups that contain the Anomalon declarations.
    names_of_interest = {
        "addLaw", "maxLaw", "mulLaw", "addCarried", "maxCarried", "opITarget",
        "mulLawRefuted", "mulNotLeftId", "opINotLaw", "mulTargetRefuted",
    }
    ids = {}
    for decl_id, name in conn.execute(
            "SELECT id,name FROM declaration WHERE owner='AnomalonTrees'"):
        if name in names_of_interest:
            ids[name] = decl_id

    # Reconstruct group membership for the interesting declarations by
    # re-factoring their type trees directly (mine groups by pattern key).
    groups = {}
    for name, decl_id in ids.items():
        row = conn.execute(
            "SELECT record_json FROM declaration WHERE id=?", (decl_id,)).fetchone()
        rec = ir.DeclRecord.from_json(json.loads(row[0]))
        tree = rec.type_tree if rec.type_tree is not None else rec.body_tree
        if tree is None:
            continue
        pattern, names = corpus.factor(tree)
        if corpus.wire(corpus.restore(pattern, names)) != corpus.wire(tree):
            continue
        key = json.dumps([rec.universe_count, pattern], separators=(",", ":"))
        entry = groups.setdefault(key, {"members": [], "patterns": pattern})
        entry["members"].append({"name": name, "residual_names": names})

    interesting_groups = []
    for key, entry in groups.items():
        if len(entry["members"]) >= 2:
            varying_idx = []
            first = entry["members"][0]["residual_names"]
            for i in range(len(first)):
                if len({json.dumps(m["residual_names"][i]) for m in entry["members"]}) > 1:
                    varying_idx.append(i)
            interesting_groups.append({
                "members": sorted(m["name"] for m in entry["members"]),
                "size": len(entry["members"]),
                "varying_slot_indices": varying_idx,
                "varying_names": sorted(
                    {json.dumps(m["residual_names"][i]) for m in entry["members"] for i in varying_idx}
                ),
            })
    result["anomalon_pattern_groups"] = sorted(
        interesting_groups, key=lambda g: (-g["size"], g["members"]))

    conn.close()
    return result


def check_demands(repo):
    """Run the report's explicit truth table through the repo's Lean checker."""
    checker = repo / "fm/lean/AlephIR/DemandCheck.lean"
    carrier = ["Nat.add", "Nat.max", "Nat.mul", "opI"]
    target = {"name": "target", "values": [True, True, False, True]}
    law = {"name": "law", "values": [True, True, False, False]}
    cases = [
        ("pattern", ["law"] * 4, [target, law]),
        ("law_only", ["lawOK", "lawOK", "lawNO", "lawNO"], [target]),
        ("joint", ["A", "A", "B", "C"], [target, law]),
    ]
    results = {}
    for name, report, demands in cases:
        payload = dict(carrier=carrier, report=report, demands=demands, transitions=[])
        proc = subprocess.run(
            ["lean", "--run", str(checker)], cwd=checker.parents[1],
            input=json.dumps(payload), text=True, capture_output=True, timeout=120,
        )
        if proc.returncode not in (0, 10):
            raise ValueError(proc.stderr or proc.stdout or "Lean checker failed")
        receipt = json.loads(proc.stdout.strip().splitlines()[-1])
        if receipt.get("schema") != "aleph_ir.demand_check/v1":
            raise ValueError("Unexpected checker receipt")
        results[name] = receipt
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent.parent.parent)
    parser.add_argument("--trees", type=Path, default=HERE / "scratch/trees.jsonl")
    parser.add_argument("--pilot", type=Path, help="optional reference_pilot.jsonl")
    parser.add_argument("--demands", action="store_true", help="run the three Lean demand checks only")
    args = parser.parse_args()
    try:
        repo = args.repo.resolve()
        result = check_demands(repo) if args.demands else mine(repo, args.trees, args.pilot)
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except (ValueError, KeyError, OSError, ImportError, subprocess.TimeoutExpired) as exc:
        sys.exit(str(exc))
