"""Check source-level dependencies for the external circuit bound and the local finite-length controls."""

from collections import deque
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest, header

NOTE = "derivations/circuit_lengths.md"
RECORD = "derivations/circuit_lengths.json"
LEAN = "code/CircuitLengths.lean"
RUST = "code/circuit_lengths.rs"
REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
ANCHORS = {
    "CircuitLowerBound.Defs": "Phi",
    "CircuitLowerBound.Interfaces": "StAlg",
    "CircuitLowerBound.InterfacesPolyT": "StForm",
    "CircuitLowerBound.Small": "stCode",
    "CircuitLowerBound.Cert.Sched": "stCertSched",
    "CircuitLowerBound.Cert.TabF": "stFlip",
    "CircuitLowerBound.Circ.Blocks": "full_adder",
    "CircuitLowerBound.Circ.Clause": "stClauseCirc",
    "CircuitLowerBound.Circ.Form": "stForm_of",
    "CircuitLowerBound.Circ.Norm": "wf_norm",
    "CircuitLowerBound.Alg.Parse": "decC_encC",
    "CircuitLowerBound.Alg.Machine": "exists_guess",
    "CircuitLowerBound.Alg.Time": "exists_threshold",
    "CircuitLowerBound.Main": "no_linear_circuits",
    "CircuitLowerBound.Closed": "stENP",
    "CircuitLowerBound.Inf": "infinitely_often",
    "CircuitLowerBound.ENP.Round": "roundF_roundInput",
    "CircuitLowerBound.ENP.Restart": "stENP'_of_vars",
    "CircuitLowerBound.Oracle.Machine": "run_lift",
    "CircuitLowerBound.Oracle.Runs": "run_protocol",
    "CircuitLowerBound.Oracle.Restart": "stRestart",
    "Eight.Cor.Graph": "color_counts",
    "Eight.ViaGrouping.CorGraph": "COLOR_counts_of",
    "Eight.Cor.ENP": "stAlg_of",
    "Eight.ViaGrouping.CorENP": "corCircuitsInf_of",
    "CircuitLowerBoundStatement": "HasLinearCircuits",
    "CircuitLowerBoundInfinitelyOftenStatement": "AllDecided",
    "FromPrinted.Circuits": "circuits",
}
PREVIOUS = {
    "CircuitLowerBoundStatement": "Previously reviewed source of the nonuniform size quantifiers, all sixteen binary gates, missing-wire default and oracle and restart models.",
    "CircuitLowerBoundInfinitelyOftenStatement": "Previously reviewed source of finite realizability at each length and of the for-every-coefficient-and-cutoff conclusion.",
    "FromPrinted.Circuits": "Previously reviewed wrapper applies circuitsFrom to stEngineCounts for ENGINEsplit and exports the three source circuit results.",
}
ROUTES = {
    "CMP-006": [
        "CircuitLowerBoundStatement",
        "CircuitLowerBound.Circ.Blocks",
        "CircuitLowerBound.Circ.Norm",
        "CircuitLowerBound.Inf",
    ],
    "CMP-009": [
        "CircuitLowerBound.Alg.Parse",
        "CircuitLowerBound.Circ.Norm",
        "CircuitLowerBound.Alg.Machine",
    ],
    "CMP-013": [
        "CircuitLowerBoundInfinitelyOftenStatement",
        "CircuitLowerBound.Inf",
        "CircuitLowerBound.Alg.Time",
        "CircuitLowerBound.Oracle.Runs",
        "CircuitLowerBound.Cert.TabF",
        "Eight.Cor.ENP",
    ],
    "CMP-015": [
        "CircuitLowerBound.Interfaces",
        "CircuitLowerBound.Alg.Machine",
        "CircuitLowerBound.ENP.Restart",
        "CircuitLowerBound.Oracle.Restart",
        "Eight.Cor.ENP",
    ],
    "CMP-016": [
        "CircuitLowerBound.Circ.Form",
        "CircuitLowerBound.Circ.Clause",
        "CircuitLowerBound.Circ.Norm",
        "CircuitLowerBound.InterfacesPolyT",
    ],
    "CMP-017": [
        "CircuitLowerBoundStatement",
        "CircuitLowerBoundInfinitelyOftenStatement",
        "CircuitLowerBound.Main",
        "CircuitLowerBound.Inf",
        "Eight.ViaGrouping.CorENP",
        "FromPrinted.Circuits",
    ],
    "CMP-018": [
        "Eight.Cor.Graph",
        "Eight.ViaGrouping.CorGraph",
        "CircuitLowerBound.Alg.Machine",
    ],
    "CMP-029": list(ANCHORS),
}
QUOT = ["Quot.sound", "propext"]
THEOREMS = {
    "constant_accepts": QUOT, "live_empty": [], "zero_impossible": ["propext"],
    "positive_circuit": QUOT, "strict_tail_only": QUOT, "absorb_prefix": QUOT,
    "infinitely_often": ["Classical.choice", *QUOT],
}
TESTS = ["all_single_gate_normalizations", "empty_length_exception", "witness_width_and_suffix"]


def paths_from(root_id, entries):
    paths = {root_id: [entries[root_id]["module"]]}
    todo = deque([root_id])
    while todo:
        current = todo.popleft()
        for site in entries[current]["imports"]:
            target = site["target"]
            if target in entries and target not in paths:
                paths[target] = [*paths[current], entries[target]["module"]]
                todo.append(target)
    return paths


def source_record(row, entry, name, paths, attribution):
    raw = Path(row["location"]).read_bytes()
    source = raw.decode("utf-8-sig")
    lines = source.splitlines()
    snap = row["git_snapshot"]
    path = row["path"].removeprefix("experiments/anthropic_math_ideas/")
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
    require(entry["module"] == name and entry["package"] == "eth" and entry["authority_effect"] == "None"
            and row["authority_effect"] == "None" and row["review_status"] == "reviewed_in_full"
            and row["reviewed_ranges"] == [[1,len(lines)]] and row["line_count"] == len(lines)
            and row["size_bytes"] == len(raw) and row["sha256"] == digest(raw)
            and snap["path"] == path and snap["revision"] == REVISION and snap["blob"] == blob, name)
    prelude, observed = header(source)
    require(entry["implicit_init"] == (not prelude) and all(s["target"] for s in entry["imports"])
            and observed == [(s["line"],s["qualifier"],s["module"]) for s in entry["imports"]], name)
    anchor = ANCHORS[name]
    declaration = re.compile(r"^(?:noncomputable )?(?:def|theorem|abbrev) (?:[\w.]+\.)?" + re.escape(anchor) + r"(?:\s|:)")
    matches = [i for i,line in enumerate(lines,1) if declaration.match(line)]
    require(len(matches) == 1, (name, anchor, matches))
    if name in PREVIOUS:
        reading = PREVIOUS[name]
    else:
        require(NOTE in row["review_notes"] and row["circuit_length_reading"].strip(), name)
        reading = row["circuit_length_reading"]
    source_id = row["id"]
    route = {k: v.get(source_id) for k,v in paths.items()}
    require(route["FromPrinted.Circuits"] is not None
            and (route["Solution"] is not None) == entry["in_solution_closure"], name)
    return {"id": source_id, "path": path, "sha256": digest(raw), "git_blob": blob, "lines": [1,len(lines)],
            "declaration": anchor, "declaration_line": matches[0], "reading": reading,
            "url": f"{attribution}/blob/{REVISION}/{path}#L{matches[0]}",
            "implicit_init": not prelude, "imports": entry["imports"], "entry_point_paths": route}


def inputs(root, graph, sources):
    rel = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / rel["imports"]).read_bytes()
    require(rel["revision"] == REVISION and digest(ledger) == rel["imports_sha256"], "external import ledger")
    entries = {e["source_id"]: e for e in map(json.loads, ledger.splitlines()) if e["package"] == "eth"}
    by_name = {e["module"]: sid for sid,e in entries.items()}
    paths = {name: paths_from(by_name[name], entries) for name in ("Solution", "FromPrinted.Circuits")}
    rows = {r["id"]: r for r in sources}
    readings = {name: source_record(rows[by_name[name]], entries[by_name[name]], name, paths, rel["upstream"])
                for name in ANCHORS}
    directory = {name: sid for name,sid in by_name.items() if name.startswith("CircuitLowerBound.")}
    earlier = json.loads((root / graph["stack_projection_evidence"]).read_bytes())["reviewed_sources"]
    prior = {}
    for name, sid in directory.items():
        if name not in readings:
            row = rows[sid]
            require(name.startswith("CircuitLowerBound.Tab.") and row["review_status"] == "reviewed_in_full"
                    and row["reviewed_ranges"] == [[1,row["line_count"]]] and "derivations/stack_projection.md" in row["review_notes"]
                    and earlier[row["path"]]["id"] == sid and earlier[row["path"]]["sha256"] == row["sha256"],
                    name)
            prior[name] = sid
    require(len(prior) == 7 and len(directory) == 28, "circuit directory coverage")
    package_paths = {name: sorted(m for m,sid in directory.items() if sid in reached) for name,reached in paths.items()}
    require(len(package_paths["Solution"]) == 5 and len(package_paths["FromPrinted.Circuits"]) == 28, "entry point coverage")
    routes = {}
    for n in graph["nodes"]:
        key = n["id"]
        r = n.get("supplemental_evidence", {}).get("circuit_lengths")
        if key not in ROUTES:
            require(r is None, key)
            continue
        ids = sorted(readings[m]["id"] for m in ROUTES[key])
        require(isinstance(r, dict) and r["scope"].strip() and r["receipt"] == RECORD and r["review_note"] == NOTE
                and r["authority_effect"] == "None" and r["source_refs"] == ids and NOTE in n["review_notes"]
                and set(ids) <= set(n["source_refs"]), key)
        routes[key] = r
    require(set(routes) == set(ROUTES) and graph["circuit_lengths"] == RECORD, RECORD)
    files = [NOTE, LEAN, RUST, "code/check_circuit_lengths.py", "code/check_lean_package.py", "code/check_round_prediction.py",
             "code/check_stack_projection.py", "code/external_imports.py", graph["stack_projection_evidence"]]
    return {"upstream": rel["upstream"], "credit": rel["credit"], "revision": REVISION, "imports_sha256": digest(ledger),
            "guide_sha256": graph["guide"]["sha256"], "modules": readings, "routes": routes, "prior_tableau_readings": prior,
            "circuit_modules_by_entry_point": package_paths, "local_sha256": {p:digest((root/p).read_bytes()) for p in files}}


def replay(root):
    axioms = declarations(root, LEAN, list(THEOREMS), "CircuitLengths")
    rust_controls(RUST, TESTS)
    return {"axioms": axioms, "tests": TESTS, "lean_sha256": digest((root/LEAN).read_bytes()),
            "rust_sha256": digest((root/RUST).read_bytes()),
            "lean": subprocess.check_output(["lean","--version"], cwd=root.parents[1], encoding="utf8").strip(),
            "rust": subprocess.check_output(["rustc","--version"], encoding="utf8").strip()}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root/RECORD).read_bytes())
    refs = inputs(root, graph, sources)
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == refs, RECORD)
    native = receipt["native"]
    require(native["axioms"] == {"ComputationReview.CircuitLengths."+k:v for k,v in THEOREMS.items()}
            and native["tests"] == TESTS and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc ") and native["lean_sha256"] == refs["local_sha256"][LEAN]
            and native["rust_sha256"] == refs["local_sha256"][RUST], "local circuit proof receipt")


if __name__ == "__main__":
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = list(map(json.loads,(ROOT/graph["source_inventory"]).read_bytes().splitlines()))
    validate(ROOT, graph, sources)
    require(replay(ROOT) == json.loads((ROOT/RECORD).read_bytes())["native"], "native compiler replay differs")
    print("Verified the circuit module readings, two entry points, seven Lean statements and three Rust tests.")
