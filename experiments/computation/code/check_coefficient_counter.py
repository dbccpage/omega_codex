"""Check the source readings and replay the residue-table and pair-marginal proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls

NOTE = "derivations/coefficient_counter.md"
RECORD = "derivations/coefficient_counter_evidence.json"
LEAN = "code/CoefficientCounter.lean"
RUST = "code/coefficient_counter.rs"
NAMES = ["isolated_iff", "recovers_iff_isolated", "decoder_iff", "target_threshold",
         "constant_threshold", "all_coefficients_threshold"]
TESTS = ["agreeing_decisions_can_hide_a_counting_error", "each_target_has_its_own_threshold",
         "signed_cancellation_and_boundary_alias"]


PAIR_NAMES = ["fair_iff", "coupling_reports", "equality_distinguishes", "no_equality_decoder"]
PAIR_TESTS = ["classical_control_has_unit_raw_defect", "enumerate_every_fair_pair_table"]


def validate_fano(graph, sources, probe):
    by_id = {row["id"]: row for row in sources}
    actual = {}
    for reading in probe["readings"]:
        row = by_id[reading["source_id"]]
        raw = Path(row["location"]).read_bytes()
        lines = raw.decode("utf-8-sig").splitlines()
        line = reading["line"]
        require(hashlib.sha256(raw).hexdigest() == row["sha256"] == reading["sha256"] and
                row["path"] == reading["path"] and row["reviewed_ranges"] == [[1, len(lines)]] and
                row["review_status"] == "reviewed_in_full" and 1 <= line <= len(lines)
                and reading["anchor"] in lines[line - 1], row["path"])
        actual[Path(row["path"]).name] = (row, lines)
    require(set(actual) == {"FanoRetractionProbe.lean", "check_gambit.py", "expected.json", "lean_audit.txt", "README.md"}, "Fano source set")
    lean = actual["FanoRetractionProbe.lean"][1]
    printed = [line.removeprefix("#print axioms ") for line in lean if line.startswith("#print axioms ")]
    reported = [line.split("'")[1].removeprefix("FanoRetractionProbe.") for line in actual["lean_audit.txt"][1]]
    require(printed == reported == probe["replay"]["archived_lean_declarations"], "Fano declaration list")
    direct = [line.removeprefix("import ") for line in lean if line.startswith("import ")]
    require([item["module"] for item in probe["direct_lean_imports"]] == direct, "Fano imports")
    for item in probe["direct_lean_imports"]:
        path = "lean4/" + item["module"].replace(".", "/") + ".lean"
        require(item["path"] == path and item["revision"] == probe["basis_revision"], path)
        raw = subprocess.check_output(["git", "-C", graph["source_root"], "show", item["revision"] + ":" + path])
        require(hashlib.sha256(raw).hexdigest() == item["sha256"], path)
        if item["matching_inventory_id"]:
            row = by_id[item["matching_inventory_id"]]
            require(row["path"] == path and row["sha256"] == item["sha256"], path)
    expected_row, expected_lines = actual["expected.json"]
    expected = json.loads("\n".join(expected_lines))
    replay = probe["replay"]
    require(expected_row["sha256"] == replay["expected_sha256"] and replay["json_equal"] is True and
            expected["four_patch_closure"] == replay["closure"] and expected["random_3sat"] == replay["seeded"], "Fano expected output")
    return actual["check_gambit.py"][0], expected


def validate_pair(root, graph, sources):
    path = "derivations/pair_marginals_evidence.json"
    note = "derivations/pair_marginals.md"
    require(graph["pair_marginals_evidence"] == path, path)
    record = json.loads((root / path).read_bytes())
    row = next(r for r in sources if r["id"] == record["source_id"])
    raw = Path(row["location"]).read_bytes()
    require(row["path"] == record["source_path"] and hashlib.sha256(raw).hexdigest() == row["sha256"] == record["sha256"], path)
    require(record["authority_effect"] == "None" and note in row["review_notes"], path)
    require(record["author"] == "Jeremy H. Carroll" and record["license"] == "CC-BY-4.0", path)
    lines = raw.decode("utf-8-sig").splitlines()
    for first, last in record["source_ranges"]:
        require(1 <= first <= last <= len(lines) and
                any(a <= first and last <= b for a, b in row["reviewed_ranges"]), path)
    for anchor in record["anchors"]:
        line = anchor["line"]
        require(any(a <= line <= b for a, b in record["source_ranges"]) and anchor["text"] in lines[line - 1], path)
    for local in ("code/PairMarginals.lean", "code/pair_marginals.rs"):
        require(hashlib.sha256((root / local).read_bytes()).hexdigest() == record["local_sha256"][local], local)
    require(record["rust_tests"] == PAIR_TESTS and list(record["theorem_axioms"]) ==
            ["PairMarginals." + name for name in PAIR_NAMES], path)
    require(all(ax == ["Quot.sound", "propext"] for ax in record["theorem_axioms"].values()), path)
    validate_fano(graph, sources, record["fano_probe"])
    for node_id in record["node_refs"]:
        node = next(n for n in graph["nodes"] if n["id"] == node_id)
        link = node["supplemental_evidence"]["pair_marginals"]
        require(link["receipt"] == path and link["review_note"] == note and link["authority_effect"] == "None"
                and row["id"] in node["source_refs"], node_id)
    return record


def validate(root, graph, sources):
    require(graph["coefficient_counter_evidence"] == RECORD, RECORD)
    record = json.loads((root / RECORD).read_bytes())
    by_id = {row["id"]: row for row in sources}
    imports = {r["source_id"]: r for line in (root / "derivations/external_package_imports.jsonl").read_bytes().splitlines()
               if (r := json.loads(line))}
    require(record["authority_effect"] == "None" and record["rust_tests"] == TESTS, RECORD)
    names = ["CoefficientCounter." + name for name in NAMES]
    require(list(record["theorem_axioms"]) == names, RECORD)
    require(all(ax == ["Quot.sound", "propext"] for ax in record["theorem_axioms"].values()), RECORD)
    for path in (LEAN, RUST):
        require(hashlib.sha256((root / path).read_bytes()).hexdigest() == record["local_sha256"][path], path)
    ids = {item["source_id"] for item in record["readings"]}
    require(len(ids) == len(record["readings"]) and ids == {r["id"] for r in sources if NOTE in r["review_notes"]}, RECORD)
    for item in record["readings"]:
        row = by_id[item["source_id"]]
        raw = Path(row["location"]).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == item["sha256"] == row["sha256"], row["path"])
        lines = raw.decode("utf-8-sig").splitlines()
        require(item["path"] == row["path"] and row["review_status"] == "reviewed_in_full"
                and row["reviewed_ranges"] == [[1, len(lines)]], row["path"])
        line = item["line"]
        require(1 <= line <= len(lines) and item["anchor"] in lines[line - 1] and item["finding"], row["path"])
        if row["id"] in imports:
            upstream = imports[row["id"]]
            require((item["module"], item["in_solution_closure"]) == (upstream["module"], upstream["in_solution_closure"])
                    and row["git_snapshot"]["revision"] == record["external_revision"], row["path"])
    nodes = {node["id"]: node for node in graph["nodes"]}
    for node_id in record["node_refs"]:
        link = nodes[node_id]["supplemental_evidence"]["coefficient_counter"]
        require(link["authority_effect"] == "None" and link["receipt"] == RECORD
                and link["review_note"] == NOTE, node_id)
    validate_pair(root, graph, sources)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="run Lean and Rust")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    record = validate(ROOT, graph, sources)
    if args.replay:
        host = ROOT.parents[1]
        for command in ("lean", "rustc"):
            version = subprocess.check_output([command, "--version"], cwd=host, encoding="utf8").strip()
            require(version == record["lean_version" if command == "lean" else "rust_version"], command)
        require(lean_dependencies(LEAN, "CoefficientCounter", NAMES, host) == record["theorem_axioms"], LEAN)
        rust_controls(RUST, TESTS)
        pair = json.loads((ROOT / graph["pair_marginals_evidence"]).read_bytes())
        require((pair["lean_version"], pair["rust_version"]) == (record["lean_version"], record["rust_version"]), "toolchains")
        require(lean_dependencies("code/PairMarginals.lean", "PairMarginals", PAIR_NAMES, host)
                == pair["theorem_axioms"], "pair-table proof")
        rust_controls("code/pair_marginals.rs", PAIR_TESTS)
        script, expected = validate_fano(graph, sources, pair["fano_probe"])
        output = subprocess.check_output([sys.executable, "-I", "-B", script["location"]])
        require(json.loads(output) == expected, "Fano finite replay")
    print(f"Source receipts verified. Native replay {args.replay}.")
