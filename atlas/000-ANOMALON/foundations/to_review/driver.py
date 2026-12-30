#!/usr/bin/env python3
"""Anomalon carry corpus: run the repository's own corpus pipeline.

Uses the real code paths at omega_engine/alephir (factor, restore,
index.ingest_records, corpus.mine) on (a) the exported AnomalonTrees
module and (b) the substitution-compression pilot reference set, then
performs the residual-slot analysis that `mine` does not do.

AuthorityEffect: None. Every number printed comes from this run.
"""
import json
import sys
from pathlib import Path

REPO = Path("/home/z/my-project/omega_codex/omega_engine/alephir")
sys.path.insert(0, str(REPO))

from aleph_ir.infrastructure import corpus, index  # noqa: E402
from aleph_ir.domain import ir  # noqa: E402

SCRATCH = Path(__file__).resolve().parent / "scratch"
PILOT = REPO / "experiments/substitution_compression/results/reference_pilot.jsonl"

records = [json.loads(line) for line in open(SCRATCH / "trees.jsonl")]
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
varying = [
    i for i in range(len(name_lists[0]))
    if len({json.dumps(nl[i]) for nl in name_lists}) > 1
]
result["law_trees"]["varying_slots"] = varying

# The refutation wraps the law in `Not`, so its pattern differs.
refuted_pattern, refuted_names = corpus.factor(by_name["mulLawRefuted"]["type_tree"])
result["law_trees"]["refutation_pattern_differs"] = (
    refuted_pattern != facts["addLaw(type_tree)"]["pattern"]
)

# ---- 2. Real ingest + mine over pilot corpus and this module ------------
db_path = SCRATCH / "corpus.db"
if db_path.exists():
    db_path.unlink()
conn = index.connect(str(db_path))
index.init_db(conn)

pilot_records = [ir.DeclRecord.from_json(json.loads(line)) for line in open(PILOT)]
stats_pilot = index.ingest_records(conn, pilot_records, owner="pilot")
tree_records = [ir.DeclRecord.from_json(r) for r in records]
stats_trees = index.ingest_records(conn, tree_records, owner="AnomalonTrees")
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
for name, in conn.execute(
        "SELECT name FROM declaration WHERE owner='AnomalonTrees'"):
    pass
for decl_id, name in conn.execute(
        "SELECT id,name FROM declaration WHERE owner='AnomalonTrees'"):
    if name in names_of_interest:
        ids[name] = decl_id
id_to_name = {v: k for k, v in ids.items()}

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
    key = json.dumps(pattern, separators=(",", ":"))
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

print(json.dumps(result, ensure_ascii=False, indent=1, default=str))
