"""Verify the oracle-tape reading and the two ETH query-model directories."""

import hashlib
import json
import re
import subprocess
from pathlib import Path

from check_circuit_lengths import REVISION, paths_from
from check_lean_package import ROOT, lean, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest, header
from oracle_library import ARCHIVE, MODULE, library, oracle_sources

NOTE = "derivations/oracle_costs.md"
RECORD = "derivations/oracle_costs.json"
LEAN = "code/OracleCosts.lean"
RUST = "code/oracle_costs.rs"
GUIDE_SPAN = (174824, 174945)
GROUPS = {"CountedToPadded": "rates", "ThmVariables": "variables"}
ANCHORS = {
    "ThmVariables.Defs": "PartAForEveryMachine",
    "ThmVariables.PartA": "conclusion_of_cut",
    "ThmVariables.Bound": "boundAtANumberBetween",
    "ThmVariables.EveryMachine": "partAForEveryMachineFrom",
    "ThmVariables.Main": "partA",
    "CountedToPadded.Defs": "solverOfMachine",
    "CountedToPadded.Compare": "cmp_eq",
    "CountedToPadded.RunFor": "runForIsRight",
    "CountedToPadded.Tables": "bitsOfTablesFacts",
    "CountedToPadded.TablesValue": "tablesValue",
    "CountedToPadded.SolverPoly": "solverOfMachinePolyFrom",
    "CountedToPadded.Need": "needSuffices",
    "CountedToPadded.Pick": "pickOfFacts",
    "CountedToPadded.GenLevelsDefs": "levelsUnder",
    "CountedToPadded.GenLevels": "levelsAreComputed",
    "CountedToPadded.Levels": "solver_right",
    "CountedToPadded.Main": "solverOfMachineLevels"
}
CORE = "OracleTapeBGS"
ROUTES = {
    "CMP-009": [CORE, "CountedToPadded.Defs", "CountedToPadded.RunFor"],
    "CMP-013": [CORE, *ANCHORS],
    "CMP-014": [CORE],
    "CMP-015": [CORE],
    "CMP-017": [CORE],
    "CMP-029": list(ANCHORS),
}
HOST = ["Quot.sound", "propext"]
AXIOMS = {
    "transcript_cost_le": HOST, "length_slice_cost": HOST, "paid_queries": HOST,
    "uniform_search_cost": HOST, "three_bit_schedule": HOST, "verifier_clock_arithmetic": HOST,
    "empty_verifier_run": ["propext"], "strict_entry_bits": HOST, "default_zero_loses_completion": [],
}
TESTS = ["all_inputs_through_twelve_bits", "default_zero_and_strict_entry_limit", "transcript_budget_is_attained"]


def full_reading(row, text):
    length = len(text.splitlines())
    require(row["line_count"] == length and row["reviewed_ranges"] == [[1, length]]
            and row["review_status"] == "reviewed_in_full" and NOTE in row["review_notes"]
            and row["authority_effect"] == "None", row["path"])


def central(graph, rows):
    archive, archive_hash, contents = oracle_sources(graph)
    guide = rows[graph["guide"]["path"]]
    raw = Path(guide["location"]).read_bytes()
    lo, hi = GUIDE_SPAN
    require(digest(raw) == guide["sha256"] == graph["guide"]["sha256"] and NOTE in guide["review_notes"]
            and any(a <= lo <= hi <= b for a,b in guide["reviewed_ranges"]), "guide")
    card = json.loads("\n".join(raw.decode("utf-8-sig").splitlines()[lo-1:hi]).rstrip(","))
    ref = card["artifacts"]
    require(card["id"] == "DER-44987" and (ref["lean_file"], ref["receipt_json"]) == (MODULE, ARCHIVE), "oracle card")
    row = rows[MODULE]
    text = contents[MODULE].decode("utf-8-sig")
    require(Path(row["location"]).read_bytes() == contents[MODULE] and digest(contents[MODULE]) == row["sha256"]
            and row["repository_revision"] == graph["guide"]["repository_revision"], MODULE)
    full_reading(row, text)
    cursor = 1
    for a,b,note in row["oracle_costs_reading"]:
        require(a == cursor and a <= b and note.strip(), MODULE)
        cursor = b + 1
    require(cursor == row["line_count"] + 1, "oracle section coverage")
    decls = re.findall(r"^(?:private )?theorem (\w+)", text, re.M)
    require(ref["lean_theorems"] == decls and set(decls) == archive["dependencies"].keys()
            and len(decls) == archive["theorems_checked"] and all(set(a) <= set(HOST) for a in archive["dependencies"].values()),
            "archived oracle declarations")
    return {"source_id": row["id"], "sha256": row["sha256"], "guide_lines": [lo,hi],
            "archive": ARCHIVE, "archive_sha256": archive_hash, "sections": row["oracle_costs_reading"],
            "revision": row["repository_revision"], "direct_imports": archive["direct_imports"],
            "import_closure": archive["import_closure"], "archived_axioms": archive["dependencies"],
            "public_theorems": len(re.findall(r"^theorem ",text,re.M)), "archive_compiler": archive["lean_version"]}


def external(root, graph, rows):
    index = json.loads((root/graph["external_complexity_evidence"]).read_bytes())
    raw = (root/index["imports"]).read_bytes()
    require(digest(raw) == index["imports_sha256"] and index["revision"] == REVISION, "release")
    entries = {e["source_id"]: e for e in map(json.loads,raw.splitlines()) if e["package"] == "eth"}
    modules = {e["module"]: sid for sid,e in entries.items()}
    corpus = "experiments/anthropic_math_ideas/"
    paths = {name: "eth/proof/" + GROUPS[name.split(".")[0]] + "/" + name.replace(".","/") + ".lean"
             for name in ANCHORS}
    directories = tuple(corpus + f"eth/proof/{area}/{group}/" for group,area in GROUPS.items())
    require({p for p in rows if p.startswith(directories)} == {corpus + p for p in paths.values()}, "directory coverage")
    readings = {}
    for name,path in paths.items():
        row = rows[corpus + path]
        entry = entries[modules[name]]
        data = Path(row["location"]).read_bytes()
        text = data.decode("utf-8-sig")
        snap = row["git_snapshot"]
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
        require(row["id"] == entry["source_id"] and row["size_bytes"] == len(data) and row["sha256"] == digest(data)
                and snap["blob"] == blob and snap["path"] == path and snap["revision"] == REVISION, path)
        full_reading(row, text)
        prelude, sites = header(text)
        require(entry["implicit_init"] == (not prelude) and entry["authority_effect"] == "None"
                and sites == [(s["line"],s["qualifier"],s["module"]) for s in entry["imports"]]
                and all(s["target"] for s in entry["imports"]), name)
        anchor = ANCHORS[name]
        hits = [i for i,l in enumerate(text.splitlines(),1) if re.match(r"^(?:def|theorem) " + re.escape(anchor) + r"(?:\s|:)",l)]
        require(len(hits) == 1 and row["oracle_costs_reading"].strip(), name)
        readings[name] = {"source_id": row["id"], "sha256": row["sha256"], "git_blob": blob, "line_count": row["line_count"],
                          "url": f"{index['upstream']}/blob/{REVISION}/{path}#L{hits[0]}", "declaration": anchor,
                          "reading": row["oracle_costs_reading"], "imports": entry["imports"]}
    routes = {}
    for top in ["Solution","ThmVariables.Main","CountedToPadded.Main","CountedToPadded.GenLevels"]:
        paths_to = paths_from(modules[top], entries)
        routes[top] = {m: paths_to[modules[m]] for m in ANCHORS if modules[m] in paths_to}
    require(set(readings) == set().union(*(set(v) for v in routes.values())), "unreachable source")
    return {"credit": index["credit"], "revision": REVISION, "ledger_sha256": digest(raw),
            "readings": readings, "entry_point_paths": routes}


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    core = central(graph,rows)
    eth = external(root,graph,rows)
    ids = {CORE: core["source_id"], **{m:v["source_id"] for m,v in eth["readings"].items()}}
    links = {}
    for node in graph["nodes"]:
        key = node["id"]
        link = node.get("supplemental_evidence",{}).get("oracle_costs")
        if key not in ROUTES:
            require(link is None,key)
            continue
        expect = sorted(ids[m] for m in ROUTES[key])
        require(link and link["source_refs"] == expect and set(expect) <= set(node["source_refs"])
                and link["authority_effect"] == "None" and link["receipt"] == RECORD and link["review_note"] == NOTE
                and NOTE in node["review_notes"] and link["scope"].strip(), key)
        links[key] = link
    require(links.keys() == ROUTES.keys() and graph["oracle_costs"] == RECORD,"local oracle routes")
    files = [NOTE, LEAN, RUST, "code/check_oracle_costs.py", "code/oracle_library.py", "code/check_circuit_lengths.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/check_lean_package.py","code/external_imports.py"]
    return {"oracle_tape": core, "counted_tables": eth, "routes": links,
            "local_sha256": {p: digest((root/p).read_bytes()) for p in files}}


def archive_axiom_digest(dependencies):
    normalized = {name: sorted(axioms) for name, axioms in dependencies.items()}
    return digest(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode())


def replay_archive(host, cache):
    program = """import Lean
import Computation.OracleTapeBGS
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    unless info.isTheorem do continue
    let orig := (privateToUserName? name).getD name
    if orig.getPrefix == `OmegaCodex.Computation.OracleTapeBGS then
      let axioms ← collectAxioms name
      IO.println (toString orig.getString! ++ " " ++ String.intercalate "," (axioms.toList.map toString))"""
    report = lean(program, host, cache)
    observed = {}
    for line in report.splitlines():
        name, axioms = line.split(" ", 1)
        require(name not in observed, name)
        observed[name] = axioms.split(",") if axioms else []
    return archive_axiom_digest(observed)


def replay(root, graph):
    sources = oracle_sources(graph)[2]
    cache, version = library(root.parents[1], sources)
    original = replay_archive(root.parents[1], cache)
    axioms = declarations(root, LEAN, list(AXIOMS), "OracleCosts", cache)
    rust_controls(RUST, TESTS)
    return {"axioms": axioms, "archived_declarations_replayed_sha256": original, "rust_tests": TESTS, "lean": version,
            "rust": subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),
            "lean_sha256": digest((root/LEAN).read_bytes()), "rust_sha256": digest((root/RUST).read_bytes())}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root/RECORD).read_bytes())
    observed = inputs(root,graph,sources)
    native = receipt["native"]
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == observed, RECORD)
    require(native["archived_declarations_replayed_sha256"] == archive_axiom_digest(observed["oracle_tape"]["archived_axioms"]),
            "recompiled oracle theorem dependencies")
    require(native["axioms"] == {"ComputationReview.OracleCosts."+k:v for k,v in AXIOMS.items()}
            and native["rust_tests"] == TESTS and native["lean_sha256"] == observed["local_sha256"][LEAN]
            and native["rust_sha256"] == observed["local_sha256"][RUST] and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc "), "native oracle evidence")


if __name__ == "__main__":
    g = json.loads((ROOT/"computation_dag.json").read_bytes())
    rows = list(map(json.loads,(ROOT/g["source_inventory"]).read_bytes().splitlines()))
    validate(ROOT,g,rows)
    require(replay(ROOT,g) == json.loads((ROOT/RECORD).read_bytes())["native"], "native replay differs")
    print("Verified the oracle tape, seventeen external readings and their local checks.")
