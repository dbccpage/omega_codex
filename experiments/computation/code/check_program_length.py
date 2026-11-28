"""Validate the prefix-budget review. Use --replay to repeat its executable checks."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

from check_lean_package import ROOT, lean, require
from check_stack_projection import rust_controls

NOTE = "derivations/program_length.md"
RECORD = "derivations/program_length_evidence.json"
LEAN = "code/PrefixBudget.lean"
RUST = "code/prefix_budget.rs"
CACHE_CHECK = "code/check_road_bytecode.py"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate(root, graph, sources):
    record = json.loads((root / graph["program_length_evidence"]).read_bytes())
    by_id = {row["id"]: row for row in sources}
    require(graph["program_length_evidence"] == RECORD and record["authority_effect"] == "None", RECORD)
    require(record["guide_revision"] == graph["guide"]["repository_revision"], "guide revision")
    require(set(record["local_sha256"]) == {LEAN, RUST, CACHE_CHECK}, "local source coverage")
    for name, expected in record["local_sha256"].items():
        require(digest((root / name).read_bytes()) == expected, name)
    imports = {r["source_id"]: r for line in (root / "derivations/external_package_imports.jsonl").read_bytes().splitlines()
               if (r := json.loads(line))}
    external = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    require(external["revision"] == record["external_revision"], "external revision")
    read_ids = set()
    for entry in record["readings"]:
        row = by_id[entry["source_id"]]
        data = Path(row["location"]).read_bytes()
        lines = data.decode("utf-8-sig").splitlines()
        line = entry["line"]
        require(digest(data) == row["sha256"] == entry["sha256"] and row["path"] == entry["path"], row["path"])
        require(1 <= line <= len(lines) and entry["anchor"] in lines[line - 1] and entry["finding"], row["path"])
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, len(lines)]], row["path"])
        if row["id"] in imports:
            upstream = imports[row["id"]]
            require((entry["module"], entry["in_solution_closure"]) == (upstream["module"], upstream["in_solution_closure"])
                    and upstream["package"] == "eth", row["path"])
        require(row["id"] not in read_ids, "duplicate reading")
        read_ids.add(row["id"])
    for cache in record["bytecode_comparison"]["caches"]:
        row = by_id[cache["cache_id"]]
        source = by_id[cache["source_id"]]
        require(row["compiled_source_id"] == source["id"] and cache["cache_sha256"] == row["sha256"]
                and cache["source_sha256"] == source["sha256"] and row["reviewed_bytes"] == [[0, row["size_bytes"]]]
                and cache["header_source_size"] == source["size_bytes"] and cache["code_objects"] > 0, row["path"])
        require(row["id"] not in read_ids, "duplicate cache")
        read_ids.add(row["id"])
    require(read_ids == {r["id"] for r in sources if NOTE in r["review_notes"]}, "source coverage")
    nodes = {n["id"]: n for n in graph["nodes"] if "program_length" in n.get("supplemental_evidence", {})}
    require(set(nodes) == set(record["node_refs"]), "DAG coverage")
    for node in nodes.values():
        link = node["supplemental_evidence"]["program_length"]
        require(link["receipt"] == RECORD and link["review_note"] == NOTE and link["authority_effect"] == "None", node["id"])
    native = (root / LEAN).read_text(encoding="utf8")
    names = {"PrefixBudget." + n for n in re.findall(r"^theorem (\w+)", native, re.M)}
    require(names == set(record["theorem_axioms"]), LEAN)
    package = json.loads((root / graph["quantum_package_evidence"]).read_bytes())
    info = record["package_import"]
    module = package["modules"][info["module"]]
    require([info["module"]] == re.findall(r"^import ([\w.]+)$", native, re.M), "local Lean imports")
    require(all(info[k] == module[k] for k in ("source", "direct_imports", "transitive_imports")), "pinned package")
    cache_row = by_id[info["olean"]["source_id"]]
    require(info["olean"] == package["checked_sources_and_artifacts"][cache_row["path"]]
            and cache_row["path"].endswith("/AlgorithmicComplexity.olean"), "olean")
    archived = record["archived_source_coding"]
    def pinned(path):
        return subprocess.check_output(["git", "show", record["guide_revision"] + ":" + path], cwd=root)
    raw = pinned(archived["receipt_path"])
    receipt = json.loads(raw)
    require(digest(raw) == archived["receipt_sha256"] and all(
        receipt[k] == v for k, v in archived.items() if k not in {"receipt_path", "receipt_sha256"}), "source coding")
    for path, expected in {**record["archived_rust_paths"], **archived["import_closure"], archived["source"]: archived["source_sha256"]}.items():
        require(digest(pinned(path)) == expected, path)
    paper = record["projection_paper"]
    require(paper["author"] == "Jeremy H. Carroll" and paper["license"] == "CC-BY-4.0", "projection credit")
    for entry in paper["sources"]:
        row = by_id[entry["source_id"]]
        raw = Path(row["location"]).read_bytes()
        lines = raw.decode("utf-8-sig").splitlines()
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, len(lines)]]
                and entry["sha256"] == row["sha256"] == digest(raw) and entry["path"] == row["path"]
                and paper["review_note"] in row["review_notes"] and entry["anchor"] in lines[entry["line"]-1], row["path"])
    manuscript = by_id[paper["source_id"]]
    require(paper["reviewed_ranges"] == manuscript["reviewed_ranges"] and paper["sha256"] == manuscript["sha256"]
            and {r["id"] for r in sources if paper["review_note"] in r["review_notes"]} ==
            {e["source_id"] for e in paper["sources"]}, "projection review coverage")
    for n in graph["nodes"]:
        link = n.get("supplemental_evidence", {}).get("projection_paper")
        require(bool(link) == (n["id"] in paper["node_refs"]), n["id"])
        if link:
            require(link["authority_effect"] == "None" and link["receipt"] == RECORD
                    and link["review_note"] == paper["review_note"], n["id"])
    control = paper["lean_control"]
    deps = package["modules"][control["module"]]["axioms_by_declaration"]
    require(paper["package_public_theorems"] == len(deps) and paper["package_zero_axiom_public_theorems"]
            == sum(not ax for ax in deps.values()), "package declaration count")
    require(digest((root / control["file"]).read_bytes()) == control["sha256"]
            and package["checked_sources_and_artifacts"][by_id[control["olean"]["source_id"]]["path"]] == control["olean"],
            "class coverage proof")
    return record


def replay(root, record, sources):
    host = root.parents[1]
    by_id = {r["id"]: r for r in sources}
    by_name = {Path(r["path"]).name: r for r in sources if r["id"] in {v["source_id"] for v in record["readings"]}}
    for command, field in (("lean", "lean_version"), ("rustc", "rust_version")):
        version = subprocess.check_output([command, "--version"], encoding="utf8", cwd=host).strip()
        require(version == record[field], version)
    local = (root / LEAN).read_text(encoding="utf8")
    names = record["theorem_axioms"]
    queries = "\n".join("#print axioms " + name for name in names)
    cache = Path(by_id[record["package_import"]["olean"]["source_id"]]["location"]).parents[1]
    report = lean(local + "\n" + queries, host, cache)
    for name, axioms in names.items():
        expected = "depends on axioms: [" + ", ".join(axioms) + "]" if axioms else "does not depend on any axioms"
        require("'" + name + "' " + expected in report.splitlines(), name)
    control = record["projection_paper"]["lean_control"]
    source = (root / control["file"]).read_text(encoding="utf8")
    class_cache = Path(by_id[control["olean"]["source_id"]]["location"]).parents[1]
    result = lean(source, host, class_cache)
    require(f"'{control['declaration']}' depends on axioms: [{', '.join(control['axioms'])}]" in result.splitlines(),
            "inhabited class count")
    rust_controls(RUST, record["rust_tests"])
    worker = by_name["prefix_complexity_census.py"]["location"]
    result = subprocess.check_output([sys.executable, "-IB", worker, "--stdout"])
    expected = Path(by_name["ait_receipt.json"]["location"]).read_bytes()
    suite = json.loads(Path(by_name["python_suite_receipt.json"]["location"]).read_bytes())
    check = record["python_worker"]
    require(result == expected and digest(result) == check["stdout_sha256"]
            == suite["double_run_replay"]["modules"]["prefix_complexity_census"]["sha256"], worker)
    gen = runpy.run_path(worker)["all_binary_strings"]
    require(gen(0) == check["zero_width_actual"] and check["zero_width_expected"] == [""], "zero-width control")
    for n in check["tested_lengths"]:
        require(gen(n) == [format(i, f"0{n}b") for i in range(2**n)], "positive-width census")
    if sys.version_info[:2] == (3, 12):
        interpreter = [sys.executable]
    elif shutil.which("py"):
        interpreter = ["py", "-3.12"]
    else:
        interpreter = ["python3.12"]
    batch = []
    for item in record["bytecode_comparison"]["caches"]:
        src, artifact = by_id[item["source_id"]], by_id[item["cache_id"]]
        batch.append(dict(source=src["location"], cache=artifact["location"], source_sha256=src["sha256"],
                          cache_sha256=artifact["sha256"], module=Path(src["path"]).stem, optimization=item["optimization"]))
    results = json.loads(subprocess.check_output(interpreter + ["-IB", str(root / CACHE_CHECK)], input=json.dumps(batch).encode()))
    for actual, item in zip(results, record["bytecode_comparison"]["caches"], strict=True):
        require(all(item[k] == v for k, v in actual.items()), item["cache_id"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    record = validate(ROOT, graph, sources)
    if args.replay:
        replay(ROOT, record, sources)
    print("Prefix-budget sources verified. Native replay " + str(args.replay) + ".")
