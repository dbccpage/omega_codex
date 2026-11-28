"""Replay the boundary-count example and audit the archived ETH reader."""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from unittest.mock import patch

from check_gate_cost import letters
from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls

REVIEW = "experiments/product_paper_ripper/eth_2_o_n_3sat/"
ETH = "experiments/anthropic_math_ideas/eth/"
PAPER = ETH + "paper.pdf"
PROJECTION = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"
NOTE = "derivations/boundary_counts.md"
RECORD = "derivations/boundary_counts.json"
LEAN = "code/BoundaryCounts.lean"
RUST = "code/boundary_counts.rs"
KEY = "boundary_counts"
TESTS = ["every_boundary_count_matches_the_formula", "support_loses_count_and_pins_recover_entries"]
NAMES = ["pin_reads_entry", "all_continuations", "same_support", "figure_counts", "no_decoder"]
NODES = {"CMP-018", "CMP-022", "CMP-029"}
LOCAL = [NOTE, LEAN, RUST, "code/check_boundary_counts.py", "code/check_gate_cost.py",
         "code/check_lean_package.py", "code/check_stack_projection.py"]
READER_FILES = ["1_README.md", "2_dag.json", "3_paper.md", "5_dissection.md", "5_dissection.pdf",
                "6_review_for_the_authors.md", "8_checks.py", "8_proofs.lean", "paper_intake.yaml",
                "reader_pdf_validation.json"]
KEYS = [REVIEW + name for name in READER_FILES] + [
    PAPER, ETH + "MainResults.lean", ETH + "README.md", ETH + "proof/PaperIndex.lean", PROJECTION]
EXCERPT_PAGES = [1, 4, 5, 8, 10, 17, 18, 19, 22, 30, 31, 32, 44, 48, 49]
CONTROL_NAMES = ["octonion_sign_flip", "singlet_sign_flip", "heisenberg_sign_flip", "dropped_quote_word",
                 "banned_term_caught", "hype_word_caught"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(row):
    data = Path(row["location"]).read_bytes()
    require(digest(data) == row["sha256"], row["path"])
    return data


def bindings(root, graph, rows):
    require(set(k for k in rows if k.startswith(REVIEW)) == set(KEYS[:len(READER_FILES)]), REVIEW)
    sources = {}
    for key in KEYS:
        row = rows[key]
        checked(row)
        require(row["authority_effect"] == "None", key)
        if key.startswith(REVIEW):
            require(row["review_status"] == "reviewed_in_full", key)
        sources[key] = {"id": row["id"], "sha256": row["sha256"]}
    require(graph[KEY] == RECORD, RECORD)
    return {"sources": sources, "local_sha256": {k: digest((root / k).read_bytes()) for k in LOCAL}}


def documents(rows):
    import pymupdf

    def lines(key):
        return checked(rows[key]).decode("utf-8-sig").splitlines()

    reader = lines(REVIEW + "3_paper.md")
    for lo, hi, key, offset in [(69, 125, "README.md", 1), (133, 314, "MainResults.lean", 1),
                                (322, 375, "proof/PaperIndex.lean", 189)]:
        require(reader[lo-1:hi] == lines(ETH + key)[offset-1:offset + hi-lo], key)
    census = [tuple(map(int, re.match(r"\| (\d+) \| (\d+) \| (\d+) \|", s).groups()))
              for s in reader if re.match(r"\| \d+ \| \d+ \| \d+ \|", s)]
    excerpts = {}
    with pymupdf.open(rows[PAPER]["location"]) as doc:
        require(census == [(p.number + 1, len(p.get_text()), len(p.get_images())) for p in doc], "page census")
        for match in re.finditer(r"^(\d+) =====\n(.*?)(?=^\d+ =====$|^\x60\x60\x60$)", "\n".join(reader), re.M | re.S):
            number = int(match[1])
            excerpt = "".join(match[2].split())
            original = "".join(doc[number - 1].get_text().split())
            require(original.startswith(excerpt) and excerpt, number)
            excerpts[number] = "full text" if original == excerpt else "prefix"
    require(list(excerpts) == EXCERPT_PAGES and [n for n in excerpts if excerpts[n] == "prefix"] == [1], excerpts)
    with pymupdf.open(rows[REVIEW + "5_dissection.pdf"]["location"]) as doc:
        pages = [p.get_text() for p in doc]
    require(len(pages) == 12 and all(f"Page {i} of 12" in p for i, p in enumerate(pages, 1)), "reader pagination")
    content = letters("".join(re.sub(r"Page \d+ of \d+", "", t) for t in pages))
    require(all(letters(line) in content for line in lines(REVIEW + "5_dissection.md")), "reader text")
    primary = rows[PAPER]
    require(primary["review_status"] == "reviewed_in_full" and primary["reviewed_pages"] == [[1, len(census)]], PAPER)
    return {"reader_pages": len(pages), "primary_pdf_census": len(census),
            "primary_pages_read": primary["reviewed_pages"],
            "primary_excerpt_coverage": {str(k): v for k, v in excerpts.items()}}


def exact_ranks(reader_path):
    import numpy as np
    import sympy as sp

    spec = importlib.util.spec_from_file_location("archived_eth_reader", reader_path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    floating_rank = np.linalg.matrix_rank
    ranks = []

    def rank(matrix):
        require(np.isfinite(matrix).all() and np.equal(matrix, np.trunc(matrix)).all(), "nonintegral fixture")
        exact = int(sp.Matrix([[int(x) for x in row] for row in matrix]).rank())
        require(int(floating_rank(matrix)) == exact, ("rank mismatch", matrix.shape))
        ranks.append([int(n) for n in matrix.shape] + [exact])
        return exact

    with patch.object(np.linalg, "matrix_rank", side_effect=rank):
        for check in [reader.eight_square_and_crossing_pieces, reader.heisenberg_fock_pieces_appendix_b]:
            require(all(ok for ok, _ in check()), check.__name__)
    require(len(ranks) == 62, "expected both flattenings of 9 singlet and 22 Fock pieces")
    return ranks


def replay(rows):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        paths = sorted(key for key in rows if key.startswith(ETH) and key.endswith(".lean"))
        require(len(paths) == 1052, "ETH Lean sources")
        for key in paths + [PAPER] + [REVIEW + name for name in READER_FILES]:
            destination = root / key
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(checked(rows[key]))
        reader = root / REVIEW / "8_checks.py"
        cmd = [sys.executable, "-B", "-X", "utf8", str(reader)]
        regular = subprocess.check_output(cmd, encoding="utf8").splitlines()
        controls = subprocess.check_output(cmd + ["--selftest"], encoding="utf8").splitlines()
        counts = Counter(line.split()[1] for line in regular)
        require(counts == {"S1": 4, "S2": 4, "S3": 3, "C1": 4, "C2": 4,
                           "C3": 3, "C4": 2, "D1": 3, "D2": 2} and all(s.startswith("PASS ") for s in regular),
                regular)
        require(controls == ["CAUGHT " + name for name in CONTROL_NAMES], controls)
        ranks = exact_ranks(reader)
    manifest = "".join(k + " " + rows[k]["sha256"] + "\n" for k in paths)
    return {"archived_checks": regular, "mutation_checks": controls, "rational_ranks": ranks,
            "static_scan_source_manifest_sha256": digest(manifest.encode())}


def validate(root, graph, sources):
    rows = {s["path"]: s for s in sources}
    rec = json.loads((root / RECORD).read_bytes())
    require(rec["authority_effect"] == "None" and rec["inputs"] == bindings(root, graph, rows), RECORD)
    require(rec["native"]["rust_tests"] == TESTS and set(rec["native"]["lean_axioms"]) ==
            {"ComputationReview.BoundaryCounts." + n for n in NAMES}, "native proof names")
    routed = set()
    ids = {rows[k]["id"] for k in KEYS}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route:
            require(route["receipt"] == RECORD and route["review_note"] == NOTE and NOTE in node["review_notes"]
                    and route["authority_effect"] == "None" and set(route["source_refs"]) == ids, node["id"])
            routed.add(node["id"])
    require(routed == NODES, routed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    rows = {r["path"]: r for r in sources}
    host = ROOT.parents[1]
    native = {"lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
              "lean_axioms": lean_dependencies(LEAN, "ComputationReview.BoundaryCounts", NAMES, host),
              "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
              "rust_tests": TESTS}
    rust_controls(RUST, TESTS)
    out = {"authority_effect": "None", "inputs": bindings(ROOT, graph, rows), "native": native,
           "documents": documents(rows), "reader": replay(rows)}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(out == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    validate(ROOT, graph, sources)
    print("5 Lean statements, 2 Rust tests, 29 archived checks, 6 controls and 62 rational ranks passed.")


if __name__ == "__main__":
    main()
