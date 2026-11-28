"""Check the attributed VP/VNP readings, local dependency routes and finite replay."""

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


NOTE = "derivations/rooted_tours.md"
RECORD = "derivations/rooted_tours.json"
LEAN = "code/RootedTours.lean"
RUST = "code/rooted_tours.rs"
ANCHORS = {
    "Nc.Final.CClasses": "VNP",
    "Nc.Hc.Segments": "hcSum_weight",
    "Nc.Hc.Grid": "hcSum_grid",
    "Nc.Hc.Vnp": "genHC_eq_sum_wit",
    "Nc.CaseI.Multi": "dec_gate",
    "Nc.CaseI.Fkl": "cf_fkl",
    "Nc.CaseI.Geo": "norm_vvec",
    "Nc.CaseI.Cube": "dist_half_neg",
    "Nc.CaseI.Hub": "inner_hubDir",
    "Nc.CaseI.Lower": "lower_numbers",
    "Paper.Rate": "rate_of_projection",
    "Paper.Scales": "contracting_complete"
}
ROUTES = {
    "CMP-009": [
        "Nc.Hc.Vnp"
    ],
    "CMP-013": [
        "Nc.Final.CClasses",
        "Nc.Hc.Vnp",
        "Paper.Rate",
        "Paper.Scales"
    ],
    "CMP-018": [
        "Nc.Hc.Vnp",
        "Nc.Hc.Grid",
        "Nc.Hc.Segments"
    ],
    "CMP-028": []
}
ROUTES["CMP-028"] = list(ANCHORS)
AXIOMS = {"erase_start": [], "recover_cut": ["propext"], "recover_presentation": ["propext"],
          "start_bijection": ["Quot.sound", "propext"], "unused_bits": ["propext"]}
TESTS = ["cancellation_depends_on_the_coefficient_field", "directed_cycles_match_anchored_tables",
         "ten_port_pairs_determine_each_incident_weight"]


def inputs(root, graph, sources):
    index = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    raw_ledger = (root / index["imports"]).read_bytes()
    require(index["revision"] == REVISION and digest(raw_ledger) == index["imports_sha256"], "upstream ledger")
    entries = {e["source_id"]: e for e in map(json.loads, raw_ledger.splitlines()) if e["package"] == "vp-vnp"}
    modules = {e["module"]: sid for sid, e in entries.items()}
    by_id = {row["id"]: row for row in sources}
    readings = {}
    for name, decl in ANCHORS.items():
        sid = modules[name]
        row, entry = by_id[sid], entries[sid]
        path = "vp-vnp/" + name.replace(".", "/") + ".lean"
        data = Path(row["location"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + bytes([0]) + data).hexdigest()
        snap = row["git_snapshot"]
        source = data.decode("utf-8-sig")
        lines = source.splitlines()
        prelude, sites = header(source)
        require(snap["revision"] == REVISION and snap["path"] == path and snap["blob"] == blob
                and row["sha256"] == digest(data) and row["size_bytes"] == len(data)
                and row["path"] == "experiments/anthropic_math_ideas/" + path, name)
        require(sites == [(s["line"], s["qualifier"], s["module"]) for s in entry["imports"]]
                and all(s["target"] for s in entry["imports"]) and entry["implicit_init"] == (not prelude)
                and row["authority_effect"] == entry["authority_effect"] == "None", name)
        require(row["review_status"] == "reviewed_in_full" and row["line_count"] == len(lines)
                and row["reviewed_ranges"] == [[1,len(lines)]] and NOTE in row["review_notes"]
                and row["rooted_tours_reading"].strip(), name)
        pattern = re.compile(r"^(?:theorem|def) " + re.escape(decl) + r"(?:\s|:)")
        hits = [i for i, line in enumerate(lines, 1) if pattern.match(line)]
        require(len(hits) == 1, (name, decl, hits))
        readings[name] = {"id": sid, "lines": [1,len(lines)], "sha256": digest(data), "git_blob": blob,
                          "source_url": f"{index['upstream']}/blob/{REVISION}/{path}#L{hits[0]}",
                          "declaration": decl, "reading": row["rooted_tours_reading"], "imports": entry["imports"]}
    paths = {}
    for top in ["Solution","Paper.Fields","Paper.Rate","Nc.Hc.Vnp","Paper.HcGrid"]:
        route = paths_from(modules[top], entries)
        paths[top] = {m: route[modules[m]] for m in ANCHORS if modules[m] in route}
    require(set(paths["Solution"]) == set(ANCHORS) and "Nc.Hc.Vnp" in paths["Paper.Fields"]
            and "Nc.Hc.Grid" in paths["Paper.HcGrid"], "upstream import paths")
    routes = {}
    for node in graph["nodes"]:
        key = node["id"]
        link = node.get("supplemental_evidence", {}).get("rooted_tours")
        if key not in ROUTES:
            require(link is None, key)
            continue
        ids = sorted(modules[m] for m in ROUTES[key])
        require(link and link["source_refs"] == ids and set(ids) <= set(node["source_refs"])
                and link["review_note"] == NOTE and link["receipt"] == RECORD and NOTE in node["review_notes"]
                and link["authority_effect"] == "None" and link["scope"].strip(), key)
        routes[key] = link
    require(set(routes) == set(ROUTES) and graph["rooted_tours"] == RECORD, RECORD)
    files = [NOTE, LEAN, RUST, "code/check_rooted_tours.py", "code/check_circuit_lengths.py",
             "code/check_lean_package.py", "code/check_round_prediction.py", "code/check_stack_projection.py",
             "code/external_imports.py"]
    return {"credit": index["credit"], "revision": REVISION, "reviewed_modules": readings,
            "entry_point_paths": paths, "routes": routes, "imports_sha256": digest(raw_ledger),
            "local_sha256": {p: digest((root/p).read_bytes()) for p in files}}


def replay(root):
    axioms = declarations(root, LEAN, list(AXIOMS), "RootedTours")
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
    require(native["axioms"] == {"ComputationReview.RootedTours."+k:v for k,v in AXIOMS.items()}
            and native["rust_tests"] == TESTS and native["lean_sha256"] == observed["local_sha256"][LEAN]
            and native["rust_sha256"] == observed["local_sha256"][RUST] and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc "), "rooted tour replay")


if __name__ == "__main__":
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = list(map(json.loads,(ROOT/graph["source_inventory"]).read_bytes().splitlines()))
    validate(ROOT, graph, sources)
    require(replay(ROOT) == json.loads((ROOT/RECORD).read_bytes())["native"], "native replay differs")
    print("Checked twelve source readings, the import paths, five Lean results and three Rust tests.")
