"""Resolve the review's uploads, check its archived examples, and audit the two corrected terms."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from check_eth_statements import checked
from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls
from check_stage_and_relabeling import PinnedFiles, declaration_receipt


RECORD = "derivations/recomposition.json"
NOTE = "derivations/recomposition.md"
READER_NOTE = "derivations/reader_a_realification.md"
REVIEW = "experiments/computation/computation_without_containers_review_2026-11-26.md"
PLAN = "experiments/computation/computation_without_containers_todo_and_plan.md"
LEAN = "code/ReviewTerms.lean"
RUST = "code/review_terms.rs"
PROOFS = ["negative_preservation_iff", "reflection_of_stable",
          "universal_converse_implies_double_negation_elimination", "depth_one_projection",
          "two_blocks_recover", "real_block_future_collision"]
NAMESPACE = "ComputationReview.ReviewTerms"
TESTS = ["bounded_observers_can_agree_before_a_distinguishing_action",
         "projection_of_a_path_can_pass_through_a_new_vertex",
         "real_block_loses_the_sign_needed_after_a_quarter_turn"]
SCRIPTS = {"manuscript_replay": "47300cf9ae809bedd597facadb5d2a85fce87aed08e7ff6ba428d292a5c7ee32",
           "bridge_replay": "884ae37217b4a68bcac7976d666d140560ed03ea84882e9af5ffd22be5bc25fa"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reader_a(root, graph, rows, source):
    row = rows[source["path"]]
    lines = checked(row).decode("utf-8-sig").splitlines()
    require(row["review_status"] == "reviewed_in_full" and READER_NOTE in row["review_notes"]
            and row["reviewed_ranges"] == [[1, len(lines)]], row["path"])
    entries = [e for e in json.loads((root / graph["reader_source_evidence"]).read_bytes())["entries"]
               if e["reader"] == "A"]
    revision, = {e["revision"] for e in entries}
    require(len(entries) == 39, "Reader A entry count")
    pinned = PinnedFiles(graph["source_root"], revision)
    targets = {"TFQ-1026": (36, ["gintPow34_mod5", "gintPow34_im_ne_zero"]),
               "TFQ-1027": (37, ["realify2x2_mul_and_transpose_hom", "realify2x2_trace_and_hermitian_balance"])}
    nodes = {n["id"]: n for n in json.loads(pinned["dag/derivation_dag.json"])["nodes"] if n["id"] in targets}
    result = {}
    for key, (number, names) in targets.items():
        entry = entries[number - 1]
        path = entry["canonical_path"]
        artifacts = nodes[key]["artifacts"]
        require(path in artifacts["doc_refs"] and pinned.tree[path] == entry["git_blob"], key)
        receipt = declaration_receipt(pinned, artifacts)
        recorded = json.loads(pinned[receipt["path"]])["dependencies"]
        module = pinned[artifacts["lean_file"]].decode("utf-8-sig").splitlines()
        signatures = {}
        for name in names:
            start, = [i for i, line in enumerate(module) if line.startswith("theorem " + name + " ")]
            end = next(i for i in range(start, len(module)) if ":=" in module[i])
            signatures[name] = {"lines": [start + 1, end + 1], "type": "\n".join(module[start:end + 1]).split(":=")[0].strip(),
                                "axioms_in_source_receipt": recorded[name]}
        if key == "TFQ-1027":
            require("abbrev GCoord := Int × Int" in module and
                    all(": GCoord)" in sig["type"] for sig in signatures.values()), key)
        result[key] = {"entry": number, "reader_lines": entry["lines"], "card": path,
                       "git_blob": entry["git_blob"], "signatures": signatures, "receipt": receipt}
    route = next(n for n in graph["nodes"] if n["id"] == "CMP-023")["supplemental_evidence"]["reader_a"]
    require(route["review_note"] == READER_NOTE and route["source_refs"] == [row["id"]]
            and route["authority_effect"] == "None" and route["receipt"] == RECORD, "Reader A route")
    return {"revision": revision, "source_id": row["id"], "entries": len(entries), "source_comparisons": result}


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    index = {}
    for row in sources:
        index.setdefault(row["sha256"], []).append(row)
    bodies = {}
    for path in (REVIEW, PLAN):
        row = rows[path]
        bodies[path] = checked(row).decode("utf-8-sig").replace("\r\n", "\n")
        require(row["review_status"] == "reviewed_in_full" and NOTE in row["review_notes"]
                and row["reviewed_ranges"] == [[1, len(bodies[path].splitlines())]], path)
    review = bodies[REVIEW]
    uploaded = {}
    for key, digest, name in re.findall(r"^(S\d\d)  ([0-9a-f]{64})  (.+)$", review, re.M):
        found = index.get(digest, [])
        require(len(found) == 1 and sha(checked(found[0])) == digest, (key, name))
        uploaded[key] = dict(upload_name=name, sha256=digest, source_id=found[0]["id"], path=found[0]["path"])
    require(list(uploaded) == [f"S{i:02}" for i in range(1, 19)], "upload inventory")
    claims = re.findall(r"^\| (C\d\d) \| ([^|]+?) \|", review, re.M)
    require([k for k, v in claims] == [f"C{i:02}" for i in range(1, 21)], "claim ledger")
    blocks = {name: body + "\n" for name, body in
              re.findall(r"^### (\w+\.(?:py|json))\n+~~~\w*\n(.*?)\n~~~", review, re.M | re.S)}
    require(set(blocks) == {stem + ext for stem in SCRIPTS for ext in (".py", ".json")}, "appendix blocks")
    for stem, digest in SCRIPTS.items():
        require(sha(blocks[stem + ".py"].encode()) == digest, stem)
    routes = {n["id"]: n.get("supplemental_evidence", {})["recomposition"]
              for n in graph["nodes"] if "recomposition" in n.get("supplemental_evidence", {})}
    require(list(routes) == ["CMP-007", "CMP-008", "CMP-009", "CMP-027"]
            and all(r["review_note"] == NOTE and r["receipt"] == RECORD and r["authority_effect"] == "None"
                    and r["source_refs"] == [rows[REVIEW]["id"], rows[PLAN]["id"]] for r in routes.values()),
            "review routes")
    files = [LEAN, RUST, NOTE, READER_NOTE, "code/check_recomposition.py"]
    return {"authority_effect": "None", "source_sha256": {p: rows[p]["sha256"] for p in bodies},
            "uploads": uploaded, "claims": dict(claims), "routes": routes,
            "reader_a": reader_a(root, graph, rows, uploaded["S12"]),
            "local_sha256": {p: sha((root / p).read_bytes()) for p in files},
            "appendix_sha256_lf": {p: sha(v.encode()) for p, v in blocks.items()}}, blocks


def replay_appendix(blocks):
    # Only the two byte-pinned, inspected stdlib examples are executable inputs.
    with tempfile.TemporaryDirectory() as temp:
        for stem, digest in SCRIPTS.items():
            source = blocks[stem + ".py"].encode()
            require(sha(source) == digest, stem)
            path = Path(temp) / (stem + ".py")
            path.write_bytes(source)
            expected = json.loads(blocks[stem + ".json"])
            output = subprocess.check_output([sys.executable, "-I", "-B", str(path)], cwd=temp, timeout=30)
            require(json.loads(output) == expected == json.loads(path.with_suffix(".json").read_bytes()), stem)


def validate(root, graph, sources):
    record = json.loads((root / RECORD).read_bytes())
    observed, _ = inputs(root, graph, sources)
    require(graph["recomposition"] == RECORD and observed == record["inputs"], RECORD)
    native = record["native"]
    require(native["lean"] == json.loads((root / graph["prediction_history_evidence"]).read_bytes())["lean_version"]
            and native["axioms"] == {NAMESPACE + "." + name: [] for name in PROOFS}
            and native["rust_tests"] == TESTS and native["appendix_outputs_replayed"] == list(SCRIPTS), RECORD)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    observed, blocks = inputs(ROOT, graph, sources)
    replay_appendix(blocks)
    host = ROOT.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    deps = lean_dependencies(LEAN, NAMESPACE, PROOFS, host)
    rust_controls(RUST, TESTS)
    native = {"axioms": deps, "lean": subprocess.check_output(["lean", "--version"], cwd=host, text=True).strip(),
              "rust": subprocess.check_output(["rustc", "--version"], text=True).strip(),
              "rust_tests": TESTS, "appendix_outputs_replayed": list(SCRIPTS)}
    record = {"inputs": observed, "native": native}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n",
                                   encoding="utf-8", newline="\n")
    require(validate(ROOT, graph, sources) == record, RECORD)
    print("18 upload identities, 20 claim rows, 2 archived examples, 4 historical signatures, "
          "6 local Lean theorems and 3 Rust tests checked.")
