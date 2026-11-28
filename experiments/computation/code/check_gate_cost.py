"""Verify the computation DAG's circuit-cost comparison against its frozen sources."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unicodedata

from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls

NOTE = "derivations/gate_cost.md"
RECORD = "derivations/gate_cost.json"
LEAN = "code/GateCost.lean"
RUST = "code/gate_cost.rs"
CHECKER = "code/check_gate_cost.py"
VP = "experiments/anthropic_math_ideas/vp-vnp/"
REVIEW = "experiments/product_paper_ripper/vp_neq_vnp_over_every_field/"
CACHE = "__pycache__/8_checks.cpython-312.pyc"
FROZEN = [REVIEW + name for name in (
    "1_README.md", "2_dag.json", "3_paper.md", "5_dissection.md", "5_dissection.pdf",
    "6_review_for_the_authors.md", "8_checks.py", "8_proofs.lean", "8_repo_verify.lean",
    CACHE, "paper_intake.yaml", "reader_pdf_validation.json")]
SOURCES = FROZEN + [VP + path for path in ("Statement.lean", "Paper/Circuit.lean", "Nc/Cut/Slp.lean", "paper.pdf")]
SOURCES += ["lean4/Computation/CircuitCounting.lean"]
NAMES = ["materialize_operations", "erase_inputs", "output_bound", "direct_leaf_minimum"]
TESTS = ["all_programs_through_three_operations", "empty_direct_and_unavailable_outputs",
         "four_input_nand_descriptions_and_truth_tables"]
NODES = {"CMP-013", "CMP-028"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inputs(root, graph, rows):
    binding = {}
    for key in SOURCES:
        row = rows[key]
        raw = Path(row["location"]).read_bytes()
        require(digest(raw) == row["sha256"] and row["authority_effect"] == "None", key)
        if key != VP + "paper.pdf":
            require(row["review_status"] == "reviewed_in_full", key)
        binding[key] = {"id": row["id"], "sha256": row["sha256"]}
    require(set(k for k in rows if k.startswith(REVIEW)) == set(FROZEN), "reader directory")
    require(graph["gate_cost"] == RECORD, RECORD)
    refs = {v["id"] for v in binding.values()}
    routes = {}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get("gate_cost")
        if route:
            require(route["receipt"] == RECORD and route["authority_effect"] == "None"
                    and route["review_note"] == NOTE and NOTE in node["review_notes"]
                    and set(route["source_refs"]) == refs, node["id"])
            routes[node["id"]] = True
    require(set(routes) == NODES, "cost and external arithmetic routes")
    local = [NOTE, LEAN, RUST, CHECKER, "code/check_road_bytecode.py", "code/check_stack_projection.py"]
    return {"sources": binding, "local_sha256": {k: digest((root / k).read_bytes()) for k in local}}


def letters(text):
    return "".join(c for c in unicodedata.normalize("NFKC", text).casefold() if c.isalnum())


def replay_reader(rows):
    import pymupdf

    def path(key):
        return Path(rows[key]["location"])

    with pymupdf.open(path(REVIEW + "5_dissection.pdf")) as doc:
        pages = [p.get_text() for p in doc]
    combined = letters("".join(re.sub(r"Page \d+ of \d+", "", t) for t in pages))
    lines = path(REVIEW + "5_dissection.md").read_text(encoding="utf8").splitlines()
    require(len(pages) == 11 and all(letters(line) in combined for line in lines), "rendered dissection")
    # Lay out the original relative paths. The archive's normal mode reads its source files.
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        folder = tmp / REVIEW
        folder.mkdir(parents=True)
        for name in ("2_dag.json", "3_paper.md", "5_dissection.md", "5_dissection.pdf",
                     "6_review_for_the_authors.md", "8_checks.py", "paper_intake.yaml", "reader_pdf_validation.json"):
            shutil.copyfile(path(REVIEW + name), folder / name)
        paper = tmp / "experiments/papers/VP ≠ VNP Over Every Field.pdf"
        paper.parent.mkdir()
        shutil.copyfile(path(VP + "paper.pdf"), paper)
        command = [sys.executable, "-X", "utf8", "-B", str(folder / "8_checks.py")]
        regular = subprocess.check_output(command, encoding="utf8").splitlines()
        controls = subprocess.check_output(command + ["--selftest"], encoding="utf8").splitlines()
        require(len(regular) == 32 and all(row.startswith("PASS ") for row in regular), regular)
        require(controls == ["CAUGHT " + n for n in ("meixner_sign_flip", "prop_e1_sign_flip",
            "dropped_quote_word", "banned_term_caught", "hype_word_caught")], controls)

        source = (folder / "8_checks.py").read_bytes()
        start = source.index(b"            pw_root =")
        end = source.index(b"            page = browser.new_page()", start)
        nl = b"\r\n" if b"\r\n" in source else b"\n"
        candidate = source[:start] + b"            browser = p.chromium.launch()" + nl + source[end:]
        candidate_path = tmp / "older_reader.py"
        candidate_path.write_bytes(candidate)
        if sys.version_info[:2] == (3, 12):
            interpreter = [sys.executable]
        elif python312 := shutil.which("python3.12"):
            interpreter = [python312]
        else:
            interpreter = ["py", "-3.12"]
        record = {"cache": str(path(REVIEW + CACHE)), "cache_sha256": rows[REVIEW + CACHE]["sha256"],
                  "source": str(candidate_path), "source_sha256": digest(candidate), "module": "8_checks",
                  "optimization": 0}
        out = subprocess.check_output(interpreter + ["-B", str(ROOT / "code/check_road_bytecode.py")],
                                      input=json.dumps([record]).encode())
        cache = json.loads(out)[0]
        require(cache["code_objects"] == 64 and cache["header_source_size"] == len(candidate), "compiled reader")
    return {"rendered_pages": len(pages), "markdown_lines": len(lines),
            "archived_checks": regular, "mutation_controls": controls,
            "cached_code_objects": cache["code_objects"], "candidate_sha256": digest(candidate)}


def validate(root, graph, sources):
    out = json.loads((root / RECORD).read_bytes())
    require(out["inputs"] == inputs(root, graph, {r["path"]: r for r in sources}), RECORD)
    native = out["native"]
    require(native["rust_tests"] == TESTS and set(native["lean_axioms"]) ==
            {"ComputationReview.GateCost." + name for name in NAMES}, "local circuit proof")
    require(out["reader"]["cached_code_objects"] == 64 and out["authority_effect"] == "None", "reader")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = {r["path"]: r for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()
            if (r := json.loads(line))}
    binding = inputs(ROOT, graph, rows)
    host = ROOT.parents[1]
    native = {"lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
              "lean_axioms": lean_dependencies(LEAN, "ComputationReview.GateCost", NAMES, host),
              "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
              "rust_tests": TESTS}
    rust_controls(RUST, TESTS)
    out = {"authority_effect": "None", "inputs": binding, "reader": replay_reader(rows), "native": native}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(out == json.loads((ROOT / RECORD).read_bytes()), "circuit-cost replay differs")
    print("Four Lean statements, three Rust tests, 32 archived checks and five mutations passed.")


if __name__ == "__main__":
    main()
