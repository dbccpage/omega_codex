"""Domain checks for suffix memory."""
from custody import digest, require
from pathlib import Path
import json
import subprocess


NOTE = "derivations/suffix_memory.md"


LEAN = "code/SuffixMemory.lean"


RUST = "code/suffix_memory.rs"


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
