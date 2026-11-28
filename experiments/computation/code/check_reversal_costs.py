"""Verify the two historical Lean records, local graph specialization and replay."""
from ast import literal_eval
from functools import lru_cache
import json
import re
import subprocess
from pathlib import Path

from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest, header


NOTE = "derivations/reversal_costs.md"
RECORD = "derivations/reversal_costs.json"
LEAN = "code/ReversalCosts.lean"
RUST = "code/reversal_costs.rs"
CARDS = {"DER-44984": ("ReplacementCostAndReversalBarrier", (174637,174716)),
         "DER-44990": ("ShortcutsAndQuantitativeErasure", (175363,175440))}
ROUTES = {"CMP-009","CMP-013","CMP-018","CMP-019"}
HOST = ["Quot.sound", "propext"]
AXIOMS = {"four_vertex_cut": HOST, "vertex_route": HOST, "path_lower_bound": HOST,
          "minimum_filling_count": ["propext"], "missing_root_index": ["propext"]}
TESTS = ["closure_visits_and_key_comparisons", "optimal_private_choices_and_single_block_walk",
         "petersen_cut_threshold_is_six"]


def definition(text, name):
    start = text.index("def " + name + " ")
    return text[start:text.index("\n\n", start)]


def inputs(root, graph, sources):
    rows = {row["path"]: row for row in sources}
    revision = graph["guide"]["repository_revision"]

    @lru_cache(maxsize=None)
    def blob(path):
        return subprocess.check_output(["git","-C",graph["source_root"],"show",revision+":"+path])

    guide = rows[graph["guide"]["path"]]
    raw = Path(guide["location"]).read_bytes()
    require(digest(raw) == graph["guide"]["sha256"] == guide["sha256"] and NOTE in guide["review_notes"], "guide")
    lines = raw.decode("utf-8-sig").splitlines()
    local = (root/LEAN).read_text(encoding="utf8")
    records = {}
    for key, (stem, span) in CARDS.items():
        lo, hi = span
        require(any(a <= lo <= hi <= b for a,b in guide["reviewed_ranges"]), key)
        card = json.loads("\n".join(lines[lo-1:hi]).rstrip(","))
        ref = card["artifacts"]
        path = ref["lean_file"]
        require(card["id"] == key and path == "lean4/Computation/"+stem+".lean", key)
        row = rows[path]
        data = blob(path)
        require(Path(row["location"]).read_bytes() == data and digest(data) == row["sha256"]
                and row["authority_effect"] == "None" and row["repository_revision"] == revision, path)
        text = data.decode("utf-8-sig").replace("\r\n","\n")
        length = len(text.splitlines())
        require(note_reading(row, length), path)
        record = json.loads(blob(ref["receipt_json"]))
        names = re.findall(r"^(?:private )?theorem ([\w.]+)", text, re.M)
        require(record["verified"] is True and record["source"] == path and record["source_sha256"] == digest(data)
                and record["toolchain"] == "leanprover/lean4:v4.33.0"
                and record["theorems_checked"] == len(record["dependencies"]) == len(names)
                and names == ref["lean_theorems"] and set(names) == set(record["dependencies"])
                and all(set(v) <= set(HOST) for v in record["dependencies"].values()), key)
        prelude, imports = header(text)
        paths = {"lean4/"+m.replace(".","/")+".lean" for _,_,m in imports}
        require(not prelude and paths == set(record["direct_imports"]), path)
        closure = record["import_closure"]
        for dep, sha in closure.items():
            require(digest(blob(dep)) == sha, dep)
        require(all(closure[dep] == sha for dep,sha in record["direct_imports"].items()), key)
        for name in (["petersenEdges","vertexCount","cutSize"] if key == "DER-44984" else ["rootIdx"]):
            require(definition(local,name) == definition(text,name), name)
        records[key] = {"path": path, "source_id": row["id"], "sha256": row["sha256"], "guide_lines": list(span),
                        "sections": row["reversal_costs_reading"], "archive": ref["receipt_json"],
                        "archive_sha256": digest(blob(ref["receipt_json"])), "direct_imports": record["direct_imports"],
                        "import_closure": closure, "archived_axioms": record["dependencies"],
                        "archived_lean_version": record["lean_version"]}

    patch = "lean4/Computation/LocalReplacementObstructions.lean"
    patch_source = blob(patch).decode("utf8").replace("\r\n","\n")
    triples = re.findall(r"⟨(\w), (\w), (\w)⟩", definition(patch_source, "ag23TenPatch"))
    source_rows = [["abcdefghk".index(letter) for letter in tri] for tri in triples]
    rust = (root/RUST).read_text(encoding="utf8")
    rust_rows = literal_eval(rust.split("const ROWS:", 1)[1].split("= ", 1)[1].split(";", 1)[0])
    require(len(triples) == 10 and rust_rows == source_rows, "literal ten-report block")
    ids = sorted(r["source_id"] for r in records.values())
    links = {}
    for node in graph["nodes"]:
        link = node.get("supplemental_evidence",{}).get("reversal_costs")
        if node["id"] in ROUTES:
            require(link and link["source_refs"] == ids and set(ids) <= set(node["source_refs"])
                    and link["scope"].strip() and link["authority_effect"] == "None" and link["receipt"] == RECORD
                    and NOTE in node["review_notes"] and link["review_note"] == NOTE, node["id"])
            links[node["id"]] = link
        else:
            require(link is None, node["id"])
    require(links.keys() == ROUTES and graph["reversal_costs"] == RECORD, RECORD)
    files = [NOTE,LEAN,RUST,"code/check_reversal_costs.py","code/check_stack_projection.py",
             "code/check_round_prediction.py","code/check_lean_package.py","code/external_imports.py"]
    return {"revision": revision, "guide_sha256": guide["sha256"], "modules": records, "links": links,
            "local_sha256": {p: digest((root/p).read_bytes()) for p in files}}


def note_reading(row, length):
    cursor = 1
    for start, end, note in row["reversal_costs_reading"]:
        if start != cursor or end < start or not note.strip():
            return False
        cursor = end + 1
    return (cursor == length + 1 and NOTE in row["review_notes"] and row["review_status"] == "reviewed_in_full"
            and row["line_count"] == length and row["reviewed_ranges"] == [[1,length]])


def replay(root):
    found = declarations(root, LEAN, list(AXIOMS), "ReversalCosts")
    rust_controls(RUST, TESTS)
    return {"axioms": found, "rust_tests": TESTS, "lean_sha256": digest((root/LEAN).read_bytes()),
            "rust_sha256": digest((root/RUST).read_bytes()),
            "lean": subprocess.check_output(["lean","--version"], cwd=root.parents[1], encoding="utf8").strip(),
            "rust": subprocess.check_output(["rustc","--version"], encoding="utf8").strip()}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root/RECORD).read_bytes())
    observed = inputs(root, graph, sources)
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == observed, RECORD)
    native = receipt["native"]
    require(native["axioms"] == {"ComputationReview.ReversalCosts."+k:v for k,v in AXIOMS.items()}
            and native["rust_tests"] == TESTS and native["lean_sha256"] == observed["local_sha256"][LEAN]
            and native["rust_sha256"] == observed["local_sha256"][RUST] and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc "), "native reversal checks")


if __name__ == "__main__":
    g = json.loads((ROOT/"computation_dag.json").read_bytes())
    src = list(map(json.loads,(ROOT/g["source_inventory"]).read_bytes().splitlines()))
    validate(ROOT, g, src)
    require(replay(ROOT) == json.loads((ROOT/RECORD).read_bytes())["native"], "native replay differs")
    print("Verified both modules and guide cards, five local Lean declarations and three Rust tests.")
