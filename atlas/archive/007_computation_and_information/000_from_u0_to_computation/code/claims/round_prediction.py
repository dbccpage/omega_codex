"""Domain checks for round prediction."""
from custody import digest
from custody import require
from support.query_and_sat import binding
from support.round_prediction import blob
import json
import re


NOTE = "derivations/round_prediction.md"


PDF = "sources/google_cogentic/fictitious_play_convergence/Fictitious_Play_Convergence.pdf"


CORE = ["lean4/Computation/Rewriting.lean", "lean4/Computation/TuringRewriting.lean"]


LEGACY = "fm/lean/Studies/GenesisCompTM.lean"


GAME = "code/FictitiousPlay.lean"


TAPE = "code/RunnerPrediction.lean"


RUST = "code/fictitious_play.rs"


RUNNER = "code/runner_prediction.rs"


ENGINE = "code/rust/src/genesis_tm/genesis_tm.rs"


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
