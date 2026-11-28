"""Replay the state minima and bind the source and import readings to this checkout."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require
from check_stack_projection import rust_controls

KEY = "suffix_memory"
NOTE = "derivations/suffix_memory.md"
RECORD = "derivations/suffix_memory.json"
LEAN = "code/SuffixMemory.lean"
RUST = "code/suffix_memory.rs"
NAMES = ["window", "recognizes", "expose", "separated", "state_minimum",
         "any_run", "any_recognizes", "any_minimum"]
TESTS = ["existence_discards_duplicate_leaf_multiplicity", "nonzero_readout_requires_a_fitting_unsigned_count",
         "windows_agree_with_direct_indexing", "zero_continuations_distinguish_every_full_window"]
DFA = "lean4/Computation/SeparatedWordsStateBound.lean"
REWRITE = "lean4/Computation/WordRewriting.lean"
PROOF = "experiments/anthropic_math_ideas/eth/proof/"
PAPER = PROOF + "variables/VariableBound/Paper/"
ENUM = PROOF + "threesat/Enumerate/"
ARCHIVES = {
    DFA: "dag/derivations/integration/evidence/lean_receipts/computation_separated_words_state_bound_verification.json",
    REWRITE: "dag/derivations/29_computation/evidence/lean_receipts/computation_word_rewriting_verification.json",
}
ANCHORS = {
    DFA: "theorem minimum_of_separated", REWRITE: "theorem verdict_unreachable_needs_complete",
    PAPER + "Arith.lean": "theorem timeMin_three_le", PAPER + "Decide.lean": "structure Alg ",
    PAPER + "Forms.lean": "theorem together_of", PAPER + "MainTheorem.lean": "theorem numSatOcc_lt",
    PAPER + "Rename/Cert.lean": "theorem renc_polyT", PAPER + "Rename/Code.lean": "theorem renc_enc",
    PAPER + "Rename/Compact.lean": "theorem rencC_encC", PAPER + "Rename/Defs.lean": "def occL ",
    PAPER + "Rename/End.lean": "theorem anyBit_binary", PAPER + "Rename/Math.lean": "theorem numSat_eq ",
    PAPER + "Rename/Time.lean": "theorem steps_split", ENUM + "Defs.lean": "structure Enumerates ",
    ENUM + "Enumeration.lean": "theorem sat_iff_of_exactlyOne", ENUM + "Named.lean": "theorem stNamed ",
}
ROUTES = {"CMP-005": [REWRITE], "CMP-007": [REWRITE], "CMP-008": [DFA],
          "CMP-013": [DFA, PAPER + "Rename/Time.lean"], "CMP-018": [PAPER + "Rename/Math.lean",
          PAPER + "Rename/End.lean", ENUM + "Defs.lean", ENUM + "Enumeration.lean"],
          "CMP-029": [p for p in ANCHORS if p.startswith(PROOF)]}


def digest(raw):
    return sha256(raw).hexdigest()


def blob(graph, path):
    return subprocess.check_output(["git", "-C", graph["source_root"], "show",
                                    graph["guide"]["repository_revision"] + ":" + path])


def inputs(root, graph, rows):
    ext = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    imports = {r["source_id"]: r for line in (root / ext["imports"]).read_bytes().splitlines()
               if (r := json.loads(line))["package"] == "eth"}
    sources = {}
    archive = {}
    for path, anchor in ANCHORS.items():
        row = rows[path]
        raw = Path(row["location"]).read_bytes()
        lines = raw.decode("utf-8-sig").splitlines()
        require(row["sha256"] == digest(raw) and row["line_count"] == len(lines), path)
        require(row["reviewed_ranges"] == [[1, len(lines)]] and row["review_status"] == "reviewed_in_full"
                and NOTE in row["review_notes"], path)
        hits = [i for i, line in enumerate(lines, 1) if line.startswith(anchor) or
                line.startswith("@[expose] " + anchor)]
        require(len(hits) == 1, path)
        info = {"source_id": row["id"], "sha256": digest(raw), "statement_line": hits[0],
                "anchor": anchor, "lines_read": [1, len(lines)], "scope": row["suffix_memory_review"]}
        if path in ARCHIVES:
            record = blob(graph, ARCHIVES[path])
            old = json.loads(record)
            require(old["source"] == path and old["source_sha256"] == row["sha256"] and old["verified"]
                    and old["theorems_checked"] == len(old["dependencies"]), path)
            for imported, expected in old["import_closure"].items():
                require(digest(blob(graph, imported)) == expected, imported)
            archive[path] = {"path": ARCHIVES[path], "sha256": digest(record), "direct_imports": old["direct_imports"],
                             "import_closure": old["import_closure"], "archived_declarations": old["theorems_checked"],
                             "toolchain": old["toolchain"]}
        else:
            entry = imports[row["id"]]
            info["imports"] = {k: entry[k] for k in ("module", "imports", "implicit_init", "in_solution_closure")}
        sources[path] = info
    files = [LEAN, RUST, "code/check_suffix_memory.py", "code/check_lean_package.py", "code/check_stack_projection.py"]
    return {"sources": sources, "archived": archive, "guide_revision": graph["guide"]["repository_revision"],
            "anthropic_revision": ext["revision"], "anthropic_credit": ext["credit"],
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def native(graph, info):
    host = ROOT.parents[1]
    pinned = (host / "lean-toolchain").read_text().strip()
    require(all(a["toolchain"] == pinned for a in info["archived"].values()), pinned)
    with tempfile.TemporaryDirectory() as tmp:
        cache = Path(tmp)
        built = set()

        def build(path, expected):
            if path in built:
                return
            raw = blob(graph, path)
            require(digest(raw) == expected, path)
            source = cache / path.removeprefix("lean4/")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(raw)
            closure = info["archived"][DFA]["import_closure"]
            for name in re.findall(rb"^import ([\w.]+)\s*$", raw, re.M):
                if name == b"Init":
                    continue
                target = "lean4/" + name.decode().replace(".", "/") + ".lean"
                require(target in closure, target)
                build(target, closure[target])
            subprocess.run(["lean", "--root=" + tmp, "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=host, env={**os.environ, "LEAN_PATH": tmp}, check=True)
            built.add(path)

        build(DFA, info["sources"][DFA]["sha256"])
        require(built == {DFA, *info["archived"][DFA]["import_closure"]}, sorted(built))
        source = (ROOT / LEAN).read_text("utf8")
        require(re.findall(r"^import ([\w.]+)$", source, re.M) == ["Computation.SeparatedWordsStateBound"]
                and re.findall(r"^theorem (\w+)", source, re.M) == NAMES, LEAN)
        names = ["ComputationReview.SuffixMemory." + name for name in NAMES]
        report = lean(source + "\n" + "\n".join("#print axioms " + name for name in names), host, cache)
        axioms = {}
        for line in report.strip().splitlines():
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
            require(m is not None, line)
            axioms[m[1]] = (m[2] or "").split(", ") if m[2] else []
        require(list(axioms) == names and all(set(xs) <= {"propext", "Quot.sound"} for xs in axioms.values()), axioms)
    rust_controls(RUST, TESTS)
    return {"lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "core_prelude": "Init supplied by " + pinned, "rebuilt_modules": sorted(built), "lean_axioms": axioms, "rust_tests": TESTS,
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}


def validate(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    record = json.loads((root / RECORD).read_bytes())
    require(graph[KEY] == RECORD and record["authority_effect"] == "None" and record["inputs"] == inputs(root, graph, rows), RECORD)
    names = {"ComputationReview.SuffixMemory." + n for n in NAMES}
    native_record = record["native"]
    require(set(native_record["lean_axioms"]) == names and native_record["rust_tests"] == TESTS
            and all(set(xs) <= {"propext", "Quot.sound"} for xs in native_record["lean_axioms"].values()), RECORD)
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if node["id"] not in ROUTES:
            require(route is None, node["id"])
            continue
        require(route and route["authority_effect"] == "None" and route["receipt"] == RECORD and route["review_note"] == NOTE
                and NOTE in node["review_notes"] and route["source_refs"] == [rows[p]["id"] for p in ROUTES[node["id"]]], node["id"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    info = inputs(ROOT, graph, {r["path"]: r for r in sources})
    result = {"authority_effect": "None", "inputs": info, "native": native(graph, info)}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(result == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    validate(ROOT, graph, sources)
    print(f"{len(ANCHORS)} source readings, {len(NAMES)} Lean declarations and {len(TESTS)} Rust controls checked.")


if __name__ == "__main__":
    main()
