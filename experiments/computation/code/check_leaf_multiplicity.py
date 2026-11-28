"""Verify the decision/counting comparison and the consequence-directory reading register."""

import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_circuit_lengths import REVISION, paths_from
from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest, header

NOTE = "derivations/leaf_multiplicity.md"
RECORD = "derivations/leaf_multiplicity.json"
LEAN = "code/LeafMultiplicity.lean"
RUST = "code/leaf_multiplicity.rs"
PREFIX = "experiments/anthropic_math_ideas/eth/proof/consequences/"
ANCHORS = {
    "SplitCount.Defs": "engineBy",
    "SplitCount.Disjoint": "stDisjointLeaves",
    "SplitCount.Tree": "stStepTwo",
    "SplitCount.Sizes": "outW_eq",
    "SplitCount.StepOne": "stStepOneFor",
    "SplitCount.Leaf": "leaf_runs",
    "SplitCount.Cert": "stCert",
    "SplitCount.Suffices": "engineBy_runs",
    "SplitCount.Host": "counts_of_simulation",
    "SplitCount.Main": "endFrom",
    "SplitSat.Defs": "StImplication",
    "SplitSat.Cert": "stReduceCert",
    "SplitSat.Reader": "decides_of_decidesW",
    "SplitSat.Procedure": "stCore3",
    "SplitSat.Main": "eth_and_seth_false",
    "SplitSat.Simulate": "decidesTM_of_simulates",
    "SplitSat.Sizes": "length_le_of_nodup",
    "SplitSat.Walk": "reduceCore_decides",
    "WidthK.Decode": "decK_enc",
    "WidthK.Poly.Decode": "decK_polyT",
    "WidthK.Top.EndLemmas": "sTM_eq_zero_of",
    "WidthK.Top.Poly": "isPolyT_satMK",
    "WidthK.Top.Sat": "sat_correct"
}
ROUTES = {
    "CMP-008": [
        "SplitCount.Tree",
        "SplitCount.Disjoint",
        "SplitSat.Walk"
    ],
    "CMP-009": [
        "SplitCount.Disjoint",
        "SplitCount.StepOne",
        "WidthK.Decode"
    ],
    "CMP-013": [
        "SplitCount.Host",
        "SplitCount.Leaf",
        "SplitCount.Sizes",
        "SplitSat.Sizes",
        "SplitSat.Simulate",
        "WidthK.Decode",
        "WidthK.Poly.Decode"
    ],
    "CMP-016": [
        "SplitSat.Main",
        "SplitSat.Procedure",
        "SplitSat.Reader",
        "SplitSat.Walk",
        "SplitCount.Leaf",
        "SplitCount.Suffices"
    ],
    "CMP-018": [
        "SplitCount.Disjoint",
        "SplitCount.Tree",
        "SplitCount.Sizes",
        "SplitCount.StepOne",
        "SplitCount.Suffices",
        "WidthK.Decode"
    ]
}
ROUTES["CMP-029"] = list(ANCHORS)
ROOTS = {"Solution": 28, "SplitSat.Main": 41, "FromPrinted.Count": 47, "FromPrinted.Circuits": 101}
HOST = ["Quot.sound", "propext"]
AXIOMS = {"overlap_identity": HOST, "sum_exact_iff": ["Classical.choice", *HOST], "guarded_partition": HOST,
          "singleton_tests": HOST, "equal_totals_can_hide_a_missing_assignment": []}
TESTS = ["all_leaf_pairs_on_eight_assignments", "missed_and_doubled_assignments_cancel_in_one_total",
         "omitted_side_clause_and_unused_variable", "width_zero_hides_an_empty_clause"]


def reading(row, entry, name, upstream):
    raw = Path(row["location"]).read_bytes()
    path = row["path"].removeprefix("experiments/anthropic_math_ideas/")
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
    snap = row["git_snapshot"]
    require(row["size_bytes"] == len(raw) and row["sha256"] == digest(raw) and snap["blob"] == blob
            and snap["revision"] == REVISION and snap["path"] == path and row["id"] == entry["source_id"]
            and row["authority_effect"] == entry["authority_effect"] == "None", name)
    source = raw.decode("utf-8-sig")
    lines = source.splitlines()
    prelude, sites = header(source)
    require(row["review_status"] == "reviewed_in_full" and len(lines) == row["line_count"]
            and row["reviewed_ranges"] == [[1, len(lines)]] and NOTE in row["review_notes"]
            and row["leaf_multiplicity_reading"].strip() and entry["implicit_init"] == (not prelude)
            and sites == [(s["line"], s["qualifier"], s["module"]) for s in entry["imports"]]
            and all(s["target"] for s in entry["imports"]), name)
    decl = re.compile(r"^(?:@\[[^\]]+\]\s*)?(?:public )?(?:theorem|def|abbrev) " + re.escape(ANCHORS[name]) + r"(?:\s|:)")
    hits = [i for i, line in enumerate(lines, 1) if decl.match(line)]
    require(len(hits) == 1, (name, ANCHORS[name], hits))
    return {"id": row["id"], "lines": [1,len(lines)], "sha256": row["sha256"], "blob": blob, "path": path,
            "declaration": ANCHORS[name], "line": hits[0], "source_url": f"{upstream}/blob/{REVISION}/{path}#L{hits[0]}",
            "reading": row["leaf_multiplicity_reading"], "imports": entry["imports"], "implicit_init": not prelude}


def inputs(root, graph, sources):
    index = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / index["imports"]).read_bytes()
    require(index["revision"] == REVISION and digest(ledger) == index["imports_sha256"], "external import ledger")
    entries = {e["source_id"]: e for e in map(json.loads, ledger.splitlines()) if e["package"] == "eth"}
    directory = {r["id"]: r for r in sources if r["path"].startswith(PREFIX)}
    require(len(directory) == 151, "consequence source inventory")
    modules = {e["module"]: sid for sid,e in entries.items()}
    names = {entries[sid]["module"] for sid in directory}
    require(ANCHORS.keys() <= names and len(names) == len(directory), "consequence module identities")
    custody = {}
    for sid,r in directory.items():
        notes = [note for note in r["review_notes"] if note.startswith("derivations/")]
        require(r["review_status"] == "reviewed_in_full" and r["reviewed_ranges"] == [[1,r["line_count"]]]
                and notes and all((root/n.split("#")[0]).is_file() for n in notes), r["path"])
        custody[entries[sid]["module"]] = {"id":sid, "sha256":r["sha256"], "first_review_note":notes[0]}
    readings = {n: reading(directory[modules[n]], entries[modules[n]], n, index["upstream"]) for n in ANCHORS}
    closure = {}
    for entry, size in ROOTS.items():
        paths = paths_from(modules[entry], entries)
        closure[entry] = {n: paths[modules[n]] for n in sorted(names) if modules[n] in paths}
        require(len(closure[entry]) == size, entry)
    require("SplitCount.Disjoint" not in closure["FromPrinted.Count"] and "SplitCount.Tree" in closure["FromPrinted.Count"]
            and "SplitCount.Main" not in closure["Solution"] and "SplitSat.Main" not in closure["Solution"], "entry points")
    routes = {}
    for node in graph["nodes"]:
        key = node["id"]
        link = node.get("supplemental_evidence", {}).get("leaf_multiplicity")
        if key not in ROUTES:
            require(link is None, key)
            continue
        ids = sorted(modules[n] for n in ROUTES[key])
        require(link and link["authority_effect"] == "None" and link["scope"].strip() and link["source_refs"] == ids
                and link["receipt"] == RECORD and link["review_note"] == NOTE and NOTE in node["review_notes"]
                and set(ids) <= set(node["source_refs"]), key)
        routes[key] = link
    require(set(routes) == set(ROUTES) and graph["leaf_multiplicity"] == RECORD, "local routes")
    files = [NOTE, LEAN, RUST, "code/check_leaf_multiplicity.py", "code/check_circuit_lengths.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/check_lean_package.py", "code/external_imports.py"]
    return {"upstream": index["upstream"], "credit": index["credit"], "revision": REVISION, "imports_sha256": digest(ledger),
            "reviewed_modules": readings, "consequences": custody, "entry_point_paths": closure, "routes": routes,
            "local_sha256": {p: digest((root/p).read_bytes()) for p in files}}


def replay(root):
    axioms = declarations(root, LEAN, list(AXIOMS), "LeafMultiplicity")
    rust_controls(RUST, TESTS)
    return {"axioms": axioms, "rust_tests": TESTS, "lean_sha256": digest((root/LEAN).read_bytes()),
            "rust_sha256": digest((root/RUST).read_bytes()),
            "lean": subprocess.check_output(["lean","--version"], cwd=root.parents[1], encoding="utf8").strip(),
            "rust": subprocess.check_output(["rustc","--version"], encoding="utf8").strip()}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root/RECORD).read_bytes())
    observed = inputs(root, graph, sources)
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == observed, RECORD)
    native = receipt["native"]
    require(native["axioms"] == {"ComputationReview.LeafMultiplicity."+k:v for k,v in AXIOMS.items()}
            and native["rust_tests"] == TESTS and native["lean_sha256"] == observed["local_sha256"][LEAN]
            and native["rust_sha256"] == observed["local_sha256"][RUST] and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc "), "native leaf multiplicity receipt")


if __name__ == "__main__":
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    rows = list(map(json.loads,(ROOT/graph["source_inventory"]).read_bytes().splitlines()))
    validate(ROOT, graph, rows)
    require(replay(ROOT) == json.loads((ROOT/RECORD).read_bytes())["native"], "native replay differs")
    print("Verified 151 consequence readings, four entry points, five Lean theorems and four Rust tests.")
