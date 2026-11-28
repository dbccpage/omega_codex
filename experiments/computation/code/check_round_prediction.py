"""Verify round-indexed predictions against the pinned game and tape sources."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require
from check_query_and_sat import binding
from check_stack_projection import rust_controls
from external_imports import digest

KEY = "round_prediction"
NOTE = "derivations/round_prediction.md"
RECORD = "derivations/round_prediction.json"
PDF = "sources/google_cogentic/fictitious_play_convergence/Fictitious_Play_Convergence.pdf"
CORE = ["lean4/Computation/Rewriting.lean", "lean4/Computation/TuringRewriting.lean"]
LEGACY = "lean4/GenesisCompTM.lean"
GAME = "code/FictitiousPlay.lean"
TAPE = "code/RunnerPrediction.lean"
RUST = "code/fictitious_play.rs"
RUNNER = "code/runner_prediction.rs"
ENGINE = "code/rust/src/genesis_tm/genesis_tm.rs"
GAMES = ["run_add", "first_steps", "second_steps", "third_steps", "one_cycle", "square_checkpoint",
         "strict_lift", "macro_score", "equilibrium_payoffs", "shifted_payoffs", "restarted_checkpoint"]
TAPES = ["same_observed_tape", "identical_reports_different_lengths", "constant_report_unbounded_words"]
TESTS = ["direct_simultaneous_play_matches_every_readout_through_100000",
         "macro_gap_and_uniform_equilibrium_have_different_answers"]
RUNNER_TEST = "runner_words_grow_while_their_decodings_agree"


def blob(graph, path):
    return subprocess.check_output(["git", "-C", graph["source_root"], "show", graph["guide"]["repository_revision"] + ":" + path])


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    row = rows["experiments/computation/" + PDF]
    release = json.loads((root / "sources/google_cogentic_release.json").read_bytes())
    paper = next(p for p in release["papers"] if p["id"] == "fictitious_play_convergence")
    item = next(p for p in release["files"] if p["local_path"] == PDF)
    require(paper["pdf_source"] == row["id"] and digest((root / PDF).read_bytes()) == row["sha256"] == item["sha256"]
            and row["reviewed_pages"] == [[1, 32]] and row["page_count"] == 32 and row["review_status"] == "reviewed_in_full"
            and NOTE in row["review_notes"], PDF)
    machine = json.loads((root / graph["machine_evidence"]).read_bytes())
    bindings = {p: binding(rows[p]) for p in [LEGACY, *CORE]}
    for p, info in bindings.items():
        require(info["sha256"] == digest(blob(graph, p)), p)
    archived = machine["core_receipts"][CORE[1]]
    require(archived["source_sha256"] == bindings[CORE[1]]["sha256"] and
            machine["rust_control"]["upstream_sha256"] == digest(blob(graph, ENGINE)) == rows[ENGINE]["sha256"], ENGINE)
    legacy = blob(graph, LEGACY).decode("utf-8-sig")
    require(re.findall(r"^import (.+)$", legacy, re.M) == ["GenesisComputation", "Mathlib.Computability.TuringMachine.PostTuringMachine"]
            and NOTE in rows[LEGACY]["review_notes"], LEGACY)
    files = [NOTE, GAME, TAPE, RUST, RUNNER, "code/check_round_prediction.py",
             "code/check_lean_package.py", "code/check_query_and_sat.py", "code/check_stack_projection.py", "code/external_imports.py"]
    return {"pdf": {"path": PDF, "source_id": row["id"], "sha256": row["sha256"], "revision": release["revision"],
                    "git_blob": item["git_blob"], "read_pages": row["reviewed_pages"], "credit": paper["credit"],
                    "concurrent_work": paper["concurrent_work"], "license": paper["license"]},
            "guide_revision": graph["guide"]["repository_revision"], "source_bindings": bindings,
            "comparison_imports": re.findall(r"^import (.+)$", legacy, re.M),
            "core_receipt": {k: archived[k] for k in ("receipt", "receipt_sha256", "toolchain", "source_sha256")},
            "rust_engine": {"path": ENGINE, "sha256": rows[ENGINE]["sha256"], "source_id": rows[ENGINE]["id"]},
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def declarations(root, path, names, module, cache=None):
    source = (root / path).read_text(encoding="utf8")
    require(re.findall(r"^theorem (\w+)", source, re.M) == names, path)
    full = [f"ComputationReview.{module}.{n}" for n in names]
    output = lean(source + "\n" + "\n".join("#print axioms "+n for n in full), root.parents[1], cache)
    found = {}
    for line in output.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(m is not None, line)
        found[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    require(list(found) == full, path)
    return found


def replay(root, graph):
    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean toolchain")
    axioms = declarations(root, GAME, GAMES, "FictitiousPlay")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Computation").mkdir()
        env = dict(os.environ, LEAN_PATH=tmp)
        for p in CORE:
            source = work / p.removeprefix("lean4/")
            source.write_bytes(blob(graph, p))
            subprocess.run(["lean", "--root", tmp, "-o", str(source.with_suffix(".olean")), str(source)], cwd=host, env=env, check=True)
        axioms.update(declarations(root, TAPE, TAPES, "RunnerPrediction", work))
        engine = work / "genesis_tm.rs"
        engine.write_bytes(blob(graph, ENGINE))
        lib = work / "libgenesis_tm.rlib"
        exe = work / ("runner.exe" if os.name == "nt" else "runner")
        subprocess.run(["rustc", "--edition=2021", "--crate-name", "genesis_tm", "--crate-type", "rlib", str(engine), "-o", str(lib)], check=True)
        subprocess.run(["rustc", "--edition=2021", "--test", str(root / RUNNER), "--extern", f"genesis_tm={lib}", "-o", str(exe)], check=True)
        out = subprocess.check_output([str(exe), "--test-threads=1"], encoding="utf8")
        require(re.findall(r"^test (\w+) \.\.\. ok$", out, re.M) == [RUNNER_TEST], RUNNER)
    rust_controls(RUST, TESTS)
    return {"lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "axioms_by_declaration": axioms, "rust_tests": [*TESTS, RUNNER_TEST]}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    info = inputs(root, graph, sources)
    require(graph[KEY] == RECORD and receipt["authority_effect"] == "None" and receipt["inputs"] == info, RECORD)
    native = receipt["local_replay"]
    expected = {f"ComputationReview.{m}.{n}" for m, names in [("FictitiousPlay", GAMES), ("RunnerPrediction", TAPES)] for n in names}
    require(set(native["axioms_by_declaration"]) == expected and all(set(deps) <= {"propext", "Quot.sound", "Classical.choice"}
            for deps in native["axioms_by_declaration"].values()) and native["rust_tests"] == [*TESTS, RUNNER_TEST], RECORD)
    ids = {info["pdf"]["source_id"], info["rust_engine"]["source_id"], *(v["source_id"] for v in info["source_bindings"].values())}
    seen = set()
    for n in graph["nodes"]:
        route = n.get("supplemental_evidence", {}).get(KEY)
        if route:
            links = set(route["source_refs"])
            require(links and links <= ids and links <= set(n["source_refs"]) and NOTE in n["review_notes"]
                    and route["receipt"] == RECORD and route["authority_effect"] == "None", n["id"])
            seen.update(links)
    require(seen == ids, KEY)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    receipt = {"authority_effect": "None", "inputs": inputs(ROOT, graph, rows), "local_replay": replay(ROOT, graph)}
    validate(ROOT, graph, rows, receipt)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print("32 paper pages, 14 local Lean results, 3 Rust controls.")


if __name__ == "__main__":
    main()
