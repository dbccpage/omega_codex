"""Compare the dated computation package to the intake, including exact source and receipt bytes."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_lean_package import ROOT, require
from check_reader_sources import source_bytes, version_bytes
from check_stage_and_relabeling import PinnedFiles

PREFIX = "experiments/computation/from_u0_to_computation/"
CLEAN = PREFIX + "evidence/cleanup_ledger."
NOTE = "derivations/computation_package_versions.md"
RECORD = "derivations/computation_package_versions.json"
ROUTES = {"CMP-000", "CMP-020", "CMP-022", "CMP-023", "CMP-024"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def cleanup_records(rows):
    entry = json.loads(source_bytes(rows[CLEAN + "json"]))
    lines = source_bytes(rows[CLEAN + "md"]).decode("utf-8-sig").splitlines()
    sections = [
        ("removed_worktrees", "path branch sha justification"),
        ("pruned_worktrees", "path branch sha action justification"),
        ("preserved_worktrees", "path branch sha clean justification"),
        ("removed_remote_branches", "name sha justification"),
        ("preserved_remote_refs", "name category sha justification"),
        ("preserved_local_branches", "name category sha justification"),
        ("removed_local_branches", "name flag ancestor_of_origin_main sha justification"),
    ]
    tables = {}
    for line in lines:
        if line.startswith("## "):
            heading = line
            tables[heading] = []
        elif re.match(r"^\| (?:\d+|`\w+`) \|", line):
            fields = line.strip("|").split("|")
            tables[heading].append([field.strip().strip("`") for field in fields])

    counts = entry["summary_counts"]
    require({k: int(v) for k, v in tables["## Summary Counts"]} == counts, "ledger summary counts")
    for number, (group, fields) in enumerate(sections, start=2):
        heading, = [h for h in tables if h.startswith(f"## {number}.")]
        expected = [
            [str(index), *(str(row[key]) for key in fields.split())]
            for index, row in enumerate(entry[group], start=1)
        ]
        require(tables[heading] == expected, group)

    preserved_locals = len(entry["preserved_local_branches"])
    preserved_refs = len(entry["preserved_remote_refs"])
    flags = Counter(row["flag"] for row in entry["removed_local_branches"])
    require(flags == {"-d": 150, "-D": 21}, "recorded local branch deletion flags")
    require(
        entry["created_worktree"]["head_sha"] == entry["origin_main_sha"] == entry["created_local_branch"]["sha"]
        and counts["worktrees_post_total"] == 1 + len(entry["preserved_worktrees"])
        and counts["local_branches_pre_total"] == preserved_locals + sum(flags.values())
        and counts["local_branches_post_total"] == preserved_locals + 1
        and counts["remote_refs_pre_total"] == preserved_refs + len(entry["removed_remote_branches"])
        and counts["remote_refs_post_total"] == preserved_refs,
        "ledger arithmetic",
    )
    remote_categories = {ref["name"]: ref["category"] for ref in entry["preserved_remote_refs"]}
    for pr in entry["open_prs"]:
        require(remote_categories["origin/" + pr["headRefName"]] == f"OPEN_PR_{pr['number']}", "historical PR")
    for extension in ("md", "json"):
        row = rows[CLEAN + extension]
        require(
            row["review_status"] == "reviewed_in_full"
            and row["reviewed_ranges"] == [[1, row["line_count"]]]
            and NOTE in row["review_notes"],
            row["path"],
        )
    return {
        "origin_main_sha": entry["origin_main_sha"],
        "counts": counts,
        "matched_table_rows": sum(len(entry[group]) for group, _ in sections),
        "source_hashes": {ext: rows[CLEAN + ext]["sha256"] for ext in ("json", "md")},
    }


def declarations(entry, module):
    return {key.removeprefix(module + "."): sorted(deps) for key, deps in entry["dependencies"].items()}


def source_declarations(raw, module):
    namespaces = []
    names = set()
    for line in raw.decode("utf8").splitlines():
        ns = re.match(r"^namespace ([\w.]+)", line)
        end = re.match(r"^end ([\w.]+)", line)
        decl = re.match(r"^(?:theorem|lemma) ([\w.]+)", line)
        if ns:
            namespaces.append(ns[1])
        elif end and namespaces and namespaces[-1] == end[1]:
            namespaces.pop()
        elif decl:
            name = ".".join([*namespaces, decl[1]]).removeprefix(module + ".")
            require(name not in names, f"repeated public name {module}.{name}")
            names.add(name)
    return names


def audited_modules(rows, tree):
    path = PREFIX + "evidence/lean_axiom_audit.json"
    intake = json.loads(source_bytes(rows[path]))
    dated = json.loads(tree[path])
    modules = {}
    for name, record in dated["modules"].items():
        raw = tree[record["source"]]
        old = declarations(intake["modules"][name], name)
        new = declarations(record, name)
        require(digest(raw) == record["source_sha256"], name)
        require(new.keys() == source_declarations(raw, name) and len(new) == record["theorems_checked"], name)
        require(new.keys() <= old.keys() and all(new[key] == old[key] for key in new), name)
        zero_count = sum(not deps for deps in new.values())
        require(zero_count == record["zero_axiom_theorems"], name)
        modules[name] = {
            "dated_count": len(new),
            "intake_count": len(old),
            "dated_zero_axiom": zero_count,
            "dated_source_sha256": digest(raw),
            "intake_only_at_these_versions": sorted(old.keys() - new.keys()),
        }
    require(
        len(modules) == 8
        and sum(m["dated_count"] for m in modules.values()) == dated["total_public_theorems"] == 387
        and sum(m["dated_zero_axiom"] for m in modules.values()) == dated["total_zero_axiom_theorems"] == 92
        and sum(m["intake_count"] for m in modules.values()) == intake["total_public_theorems"] == 484,
        "theorem counts at the two revisions",
    )
    return modules


def compare(root, graph, sources):
    rows = {row["path"]: row for row in sources}
    supplement = json.loads((root / graph["source_snapshot_supplement"]).read_bytes())
    tree = PinnedFiles(Path(graph["source_root"]), supplement["revision"])
    versions = {}
    for version in supplement["changed_versions"]:
        path = version["path"]
        if not path.startswith(PREFIX):
            continue
        raw = version_bytes(graph, version)
        row = rows[path]
        require(
            digest(source_bytes(row)) == version["original_sha256"] and row["id"] == version["original_source_id"]
            and row["review_status"] == version["review_status"] == "reviewed_in_full"
            and version["review_note"] == NOTE
            and version["reviewed_ranges"] == [[1, len(raw.decode("utf8").splitlines())]]
            and raw == tree[path],
            path,
        )
        fields = ["original_sha256", "sha256", "git_blob", "reviewed_ranges", "review_assessment"]
        versions[path] = {key: version[key] for key in fields}
    require(len(versions) == 11, "dated package versions")

    quantum = PREFIX + "evidence/quantum_bridge_receipt.json"
    census = PREFIX + "evidence/dag_computation_census.json"
    suite = json.loads(tree[PREFIX + "evidence/python_suite_receipt.json"])
    for name, path in [("exact_qi_circuit_replay", quantum), ("dag_computation_census", census)]:
        require(suite["double_run_replay"]["modules"][name]["sha256"] == digest(tree[path]), path)
    require(suite["unittest_summary"]["all_passed"] and suite["unittest_summary"]["tests_run"] == 14, "archived suite")
    summaries = [json.loads(raw)["dag_summary"] for raw in (tree[census], source_bytes(rows[census]))]
    require([(s["total_nodes"], s["total_edges"]) for s in summaries] == [(4790, 11185), (4796, 11216)], census)
    intake = json.loads(source_bytes(rows[quantum]))
    dated = json.loads(tree[quantum])
    absent = sorted(intake.keys() - dated.keys())
    require(
        absent == ["coherent_separate_and_marginal_bridge", "general_n_cyclotomic_qft"]
        and all(intake[k] == dated[k] for k in dated.keys() - {"schema_version", "scope_fence"}),
        quantum,
    )

    refs = set()
    routed_nodes = set()
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get("computation_package_versions")
        if route:
            require(
                route["receipt"] == RECORD and route["review_note"] == NOTE
                and route["authority_effect"] == "None" and NOTE in node["review_notes"],
                node["id"],
            )
            routed_nodes.add(node["id"])
            refs.update(route["source_refs"])
    expected_paths = set(versions) | {CLEAN + "json", CLEAN + "md"}
    require(routed_nodes == ROUTES and refs == {rows[path]["id"] for path in expected_paths}, "DAG routes")
    return {
        "authority_effect": "None",
        "revision": supplement["revision"],
        "versions": versions,
        "archived_lean_modules": audited_modules(rows, tree),
        "quantum_intake_only_receipt_sections": absent,
        "dated_quantum_sha256": digest(tree[quantum]),
        "dated_census_sha256": digest(tree[census]),
        "cleanup": cleanup_records(rows),
        "local_sha256": {p: digest((root / p).read_bytes()) for p in [NOTE, "code/check_computation_versions.py"]},
    }


def replay(graph, inputs):
    tree = PinnedFiles(Path(graph["source_root"]), inputs["revision"])
    script = PREFIX + "code/exact_qi_circuit_replay.py"
    with tempfile.TemporaryDirectory(prefix="omega-dated-quantum-") as temp:
        file = Path(temp) / "exact_qi_circuit_replay.py"
        file.write_bytes(tree[script])
        raw = subprocess.check_output([sys.executable, "-I", "-B", str(file), "--stdout"], cwd=temp)
    require(raw == tree[PREFIX + "evidence/quantum_bridge_receipt.json"], "dated quantum replay")
    return {"script_sha256": digest(tree[script]), "stdout_sha256": digest(raw)}


def validate(root, graph, sources):
    out = json.loads((root / RECORD).read_bytes())
    inputs = compare(root, graph, sources)
    require(graph["computation_package_versions"] == RECORD and out["inputs"] == inputs, "dated package inputs")
    script = inputs["versions"][PREFIX + "code/exact_qi_circuit_replay.py"]
    require(
        out["quantum_replay"] == {"stdout_sha256": inputs["dated_quantum_sha256"], "script_sha256": script["sha256"]},
        "dated package replay hashes",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    inputs = compare(ROOT, graph, sources)
    out = {"inputs": inputs, "quantum_replay": replay(graph, inputs)}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(out, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(out == json.loads((ROOT / RECORD).read_bytes()), "dated package replay differs")
    print("11 dated versions, 387 source-bound declarations, historical cleanup tables and exact quantum replay checked.")


if __name__ == "__main__":
    main()
