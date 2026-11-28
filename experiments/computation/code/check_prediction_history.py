"""Replay the bounded prediction, history and rule-enumeration evidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_lean_package import lean, require, ROOT, PACKAGE

RECORD = "derivations/prediction_history_evidence.json"
LEAN_SOURCE = "code/PredictionAndHistory.lean"
RUST_SOURCE = "code/prediction_and_history.rs"
CONTROLS = {
    "CMP-019": ["changing_either_endpoint_changes_the_dyadic_answer", "eight_cell_ring_needs_zero_queries_at_four"],
    "CMP-020": ["endpoint_and_label_counts_can_agree_while_costs_differ"],
    "CMP-021": ["finite_stages_cover_the_chosen_descriptions"],
}
GROUPS = {"Prediction": "CMP-019", "History": "CMP-020", "RuleStages": "CMP-021"}
ARCHIVE = (
    ("code/ca_shortcut_and_hierarchy.py", "evidence/irreducibility_receipt.json"),
    ("code/multiway_causal_check.py", "evidence/multiway_receipt.json"),
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def theorem_names(source):
    names = {}
    namespace = []
    for line in source.splitlines():
        words = line.split()
        if line.startswith("namespace "):
            namespace.append(words[1])
        elif line.startswith("end "):
            require(namespace.pop() == words[1], line)
        elif line.startswith("theorem "):
            name = ".".join([*namespace, words[1]])
            names[name] = GROUPS[namespace[-1]]
    require(not namespace and set(names.values()) == set(CONTROLS), "incomplete theorem groups")
    return names


def replay():
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = {s["path"]: s for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()
            if (s := json.loads(line))}
    sources = {}

    def bound(key):
        row = rows[key]
        path = Path(row["location"])
        require(digest(path) == row["sha256"], f"changed source: {key}")
        sources[key] = {"source_id": row["id"], "sha256": row["sha256"]}
        return path

    toolchain = bound(PACKAGE + "lean-toolchain")
    package = toolchain.parent
    prior = json.loads((ROOT / graph["quantum_package_evidence"]).read_bytes())
    version = subprocess.check_output(["lean", "--version"], cwd=package, encoding="utf8").strip()
    require(version == prior["lean_version"] and toolchain.read_text().strip() == prior["toolchain"],
            "unexpected Lean toolchain")
    src = (ROOT / LEAN_SOURCE).read_text(encoding="utf8")
    imports = re.findall(r"^import ([\w.]+)$", src, re.M)
    require(imports == ["FromU0ToComputation.IrreducibilityAndHierarchy",
                        "FromU0ToComputation.MultiwayCausalInvariance"], "unexpected Lean imports")
    for mod in imports:
        stem = mod.replace(".", "/")
        for key in (PACKAGE + stem + ".lean", PACKAGE + ".lake/build/lib/lean/" + stem + ".olean"):
            path = bound(key)
            require(sources[key] == prior["checked_sources_and_artifacts"][key], "package record differs: " + key)
            require(path.resolve() == (package / key.removeprefix(PACKAGE)).resolve(), "unexpected cache location")
    names = theorem_names(src)
    output = lean(src + "\n" + "\n".join("#print axioms " + n for n in names), package,
                  package / ".lake/build/lib/lean")
    lines = output.strip().splitlines()
    deps = {}
    for line in lines:
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(m is not None, "unexpected Lean output: " + line)
        deps[m[1]] = sorted(x.strip() for x in (m[2] or "").split(",") if x.strip())
    require(len(lines) == len(names) and deps.keys() == names.keys(), "missing axiom report")
    require(all(set(xs) <= {"propext", "Quot.sound", "Classical.choice"} for xs in deps.values()),
            "unaccounted Lean axiom")

    checked = []
    for script, receipt in ARCHIVE:
        prefix = PACKAGE.removesuffix("lean4/")
        command, target = bound(prefix + script), bound(prefix + receipt)
        actual = subprocess.check_output([sys.executable, "-I", "-B", str(command), "--stdout"], cwd=command.parent)
        require(actual == target.read_bytes(), f"archive byte replay differs: {receipt}")
        checked.append({"script": prefix + script, "receipt": prefix + receipt, "matching_bytes": len(actual)})

    rust_version = subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()
    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp) / ("controls.exe" if os.name == "nt" else "controls")
        subprocess.run(["rustc", "--edition=2021", "--test", str(ROOT / RUST_SOURCE), "-o", str(binary)], check=True)
        tests = subprocess.check_output([str(binary), "--test-threads=1"], encoding="utf8")
    passed = re.findall(r"^test (\w+) \.\.\. ok$", tests, re.M)
    require(sorted(passed) == sorted(n for group in CONTROLS.values() for n in group), "unexpected Rust test coverage")
    local = [LEAN_SOURCE, RUST_SOURCE, "code/check_prediction_history.py", "code/check_lean_package.py"]
    return {"authority_effect": "None", "guide_revision": graph["guide"]["repository_revision"],
            "lean_version": version, "rust_version": rust_version, "local_sha256": {f: digest(ROOT / f) for f in local},
            "imports": imports, "checked_sources": sources, "archive_replays": checked,
            "claims": {node: {"axioms_by_declaration": {n: deps[n] for n in names if names[n] == node},
                              "rust_tests": ts} for node, ts in CONTROLS.items()}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(result == json.loads((ROOT / RECORD).read_bytes()), "replay differs from recorded evidence")
    print("Checked", sum(len(g["axioms_by_declaration"]) for g in result["claims"].values()),
          "theorems,", sum(map(len, CONTROLS.values())), "Rust controls and both archived byte streams.")
