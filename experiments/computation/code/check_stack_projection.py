"""Replay the stack projection controls and check the source-bound machine receipts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require

RECORD = "derivations/stack_projection_evidence.json"
NOTE = "derivations/stack_projection.md"
LEAN = "code/StackProjection.lean"
RUST = "code/stack_projection.rs"
RING_LEAN = "code/IsingCycle.lean"
RING_RUST = "code/ising_cycle.rs"
MODULES = ["BinaryStackTape", "StackRoutines", "StackMachineSimulation"]
THEOREMS = ["same_prefix_iff_same_reports", "window_after_pops", "no_next_report",
            "one_fewer_bit_fails", "framed_pop", "guarded_copy"]
TESTS = ["both_guarded_copy_clauses_are_needed", "degree_three_conjugation_keeps_the_central_z",
         "reattaching_the_tail_preserves_a_pop", "sharp_prefix_for_every_small_positive_window"]
RING_THEOREMS = ["five_site_pairs", "five_site_stars", "four_site_boundary",
                 "pulse_preserves_every_pair", "pulse_reverses_central_star", "common_prediction_error"]
RING_TESTS = ["all_pair_marginals_and_stars_on_five_sites", "opposite_sites_of_a_square_keep_coherence",
              "pulse_changes_star_and_preserves_all_pairs"]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def source_evidence(graph, sources):
    rows = {s["path"]: s for s in sources}
    reviewed = {}
    for row in sources:
        anchor = row.get("stack_projection_review")
        if not anchor:
            continue
        raw = Path(row["location"]).read_bytes()
        require(digest(raw) == row["sha256"], row["path"])
        lines = raw.decode("utf-8-sig").splitlines()
        n = anchor["line"]
        require(1 <= n <= len(lines) and anchor["text"] in lines[n - 1], row["path"])
        require(any(a <= n <= b for a, b in row["reviewed_ranges"]) and NOTE in row["review_notes"], row["id"])
        reviewed[row["path"]] = {"id": row["id"], "sha256": row["sha256"], "line": n, "anchor": anchor["text"]}

    repo = Path(graph["source_root"])
    revision = graph["guide"]["repository_revision"]
    archived = {}
    for module in MODULES:
        key = f"lean4/Computation/{module}.lean"
        path = f"dag/derivations/08_spine/obligation_derivations/evidence/{module}.json"
        raw = subprocess.check_output(["git", "-C", str(repo), "show", f"{revision}:{path}"])
        report = json.loads(raw)
        require(report["source"] == key and report["verified"] is True
                and report["source_sha256"] == reviewed[key]["sha256"]
                and report["theorems_checked"] == len(report["dependencies"]), path)
        require(report["toolchain"] == "leanprover/lean4:v4.33.0", path)
        for imported, expected in report["import_closure"].items():
            row = rows[imported]
            require(expected == row["sha256"] == digest(Path(row["location"]).read_bytes()), imported)
        archived[module] = {"receipt": path, "sha256": digest(raw), "direct_imports": report["direct_imports"],
                            "source_sha256": report["source_sha256"], "toolchain": report["toolchain"],
                            "axioms_by_declaration": report["dependencies"], "import_closure": report["import_closure"]}
    return reviewed, archived


def lean_dependencies(path, namespace, theorems, host):
    source = (ROOT / path).read_text(encoding="utf8")
    require(re.findall(r"^theorem (\w+)", source, re.M) == theorems
            and not re.search(r"^\s*(?:(?:public|private|meta)\s+)*import\b", source, re.M), path)
    names = [namespace + "." + name for name in theorems]
    output = lean(source + "\n" + "\n".join("#print axioms " + name for name in names), host)
    deps = {}
    for line in output.strip().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(m is not None, line)
        deps[m[1]] = sorted((m[2] or "").split(", ")) if m[2] else []
    require(list(deps) == names and all(set(xs) <= {"propext", "Quot.sound"} for xs in deps.values()), path)
    return deps


def rust_controls(path, expected):
    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp) / ("controls.exe" if os.name == "nt" else "controls")
        subprocess.run(["rustc", "--edition=2021", "--test", str(ROOT / path), "-o", str(binary)], check=True)
        result = subprocess.check_output([str(binary), "--test-threads=1"], encoding="utf8")
    require(sorted(re.findall(r"^test (\w+) \.\.\. ok$", result, re.M)) == expected, result)


def replay():
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    reviewed, archived = source_evidence(graph, sources)
    host = ROOT.parents[1]
    version = subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip()
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0"
            and version == json.loads((ROOT / graph["prediction_history_evidence"]).read_bytes())["lean_version"],
            "local core toolchain differs")
    deps = lean_dependencies(LEAN, "StackProjection", THEOREMS, host)
    deps.update(lean_dependencies(RING_LEAN, "IsingCycle", RING_THEOREMS, host))
    rust_controls(RUST, TESTS)
    rust_controls(RING_RUST, RING_TESTS)
    files = [LEAN, RUST, RING_LEAN, RING_RUST, "code/check_stack_projection.py", "code/check_lean_package.py"]
    return {"authority_effect": "None", "guide_revision": graph["guide"]["repository_revision"],
            "external_credit": "Claude (Anthropic), Apache-2.0",
            "external_revision": json.loads((ROOT / graph["external_complexity_evidence"]).read_bytes())["revision"],
            "external_check": "Pinned source reading and import resolution. No local external ETH kernel replay.",
            "projection_credit": "Jeremy H. Carroll, Projection Obstruction for Factorized States 6.9.26, CC-BY-4.0",
            "local_imports": "Lean Init via the pinned core prelude. Rust standard library collections and test harness.",
            "lean_version": version, "axioms_by_declaration": deps, "rust_tests": TESTS + RING_TESTS,
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "local_sha256": {f: digest((ROOT / f).read_bytes()) for f in files},
            "reviewed_sources": reviewed, "archived_core_modules": archived,
            "replay": "python -B experiments/computation/code/check_stack_projection.py"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(result == json.loads((ROOT / RECORD).read_bytes()), "stack projection replay differs from its receipt")
    print("Checked", len(result["axioms_by_declaration"]), "local Lean declarations,", len(result["rust_tests"]), "Rust tests and",
          len(result["archived_core_modules"]), "archived module receipts.")
