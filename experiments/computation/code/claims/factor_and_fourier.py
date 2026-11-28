"""Domain checks for factor and fourier."""
from custody import digest as sha
from custody import require
from pathlib import Path
from support.lean_package import PACKAGE
import json


QFT = "FromU0ToComputation.CyclotomicQFT"


SOURCE = PACKAGE + QFT.replace(".", "/") + ".lean"


OBJECT = PACKAGE + ".lake/build/lib/lean/" + QFT.replace(".", "/") + ".olean"


SINGLE = "experiments/computation/sources/google_integer_factorization/"


GROUP = "experiments/computation/sources/google_cogentic/integer_factorization/"


RECORD = "derivations/factor_and_fourier_evidence.json"


NOTES = ["derivations/fourier_windows.md", "derivations/google_factorization_intake.md"]


SUITES = {
    "FourierWindows": ("FourierReadout", "fourier_windows",
                       ["direct_dft_on_every_window_in_the_named_fields",
                        "measured_modular_function_fibers_in_a_512_slot_register",
                        "parseval_in_five_residues_permits_nonzero_zero_square_sum"]),
    "BlindSquare": ("BlindSquare", "blind_square",
                    ["conditional_counts_for_every_public_square_multiplier_and_root",
                     "leaking_the_hidden_root_can_remove_every_split"]),
}


RANGES = [[1, 3496]]


UPSTREAM_THEOREMS = ["geom_telescope", "geom_sum_omega_zero", "dft_basis_image", "dft_parseval",
                     "dft_period_comb_peak", "dft_period_comb_cancel", "qft_product_state_factorization",
                     "cycOne_ne_cycZero", "qftCircuit_eq_dft_Z2Pow"]


def bindings(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    archive = json.loads((root/graph["quantum_package_evidence"]).read_bytes())
    paths = [SOURCE, OBJECT, SINGLE+"paper.pdf", SINGLE+"README.md", SINGLE+"provenance.json",
             SINGLE+"paper_pages.jsonl", GROUP+"paper.pdf", GROUP+"README.md"]
    bound = {}
    for path in paths:
        item = rows[path]
        digest = sha(Path(item["location"]).read_bytes())
        require(digest == item["sha256"], path)
        bound[path] = {"id": item["id"], "sha256": digest, "revision": item["repository_revision"]}
    require(all(archive["checked_sources_and_artifacts"][p]["sha256"] == bound[p]["sha256"]
                for p in [SOURCE, OBJECT]), "source/package binding")
    for lo, hi in RANGES:
        require(any(a <= lo and hi <= b for a,b in rows[SOURCE]["reviewed_ranges"]), "unread Fourier range")
    require(bound[SINGLE+"paper.pdf"]["sha256"] == bound[GROUP+"paper.pdf"]["sha256"], "PDFs differ")
    first, second = [Path(rows[p+"README.md"]["location"]).read_text(encoding="utf8").splitlines() for p in [SINGLE,GROUP]]
    require(len(first) == len(second) and [i for i,(a,b) in enumerate(zip(first,second),1) if a!=b] == [12,35]
            and "Yale University" in second[34], "README revisions differ from the two reviewed edits")
    for prefix in [SINGLE, GROUP]:
        pdf = rows[prefix+"paper.pdf"]
        require(pdf["reviewed_pages"] == [[1,54]] and pdf["page_count"] == 54
                and pdf["review_status"] == "reviewed_in_full", prefix)
    transcript = [json.loads(line) for line in Path(rows[SINGLE+"paper_pages.jsonl"]["location"]).read_bytes().splitlines()]
    require(len(transcript) == 54 and all(
        v["page"] == i and v["source_sha256"] == bound[SINGLE+"paper.pdf"]["sha256"] and v["text"].strip()
        for i,v in enumerate(transcript,1)), "page custody")
    for key in ["paper_pages.jsonl", "provenance.json", "README.md"]:
        row = rows[SINGLE+key]
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1,row["line_count"]]],key)
    metadata = json.loads(Path(rows[SINGLE+"provenance.json"]["location"]).read_bytes())
    require(metadata["revision"] == bound[SINGLE+"paper.pdf"]["revision"] and
            metadata["license"] == "CC-BY-4.0" and metadata["copyright"] == "2026 Google LLC", "attribution")
    for item in metadata["files"]:
        row = rows[SINGLE+item["path"]]
        require(item["size_bytes"] == row["size_bytes"] and item["sha256"] == row["sha256"], item["path"])
    for key in ["CMP-023","CMP-024","CMP-026","CMP-030","CMP-031"]:
        node = next(n for n in graph["nodes"] if n["id"] == key)
        attached = node["supplemental_evidence"]["factor_and_fourier"]
        require(attached["authority_effect"] == "None" and attached["receipt"] == RECORD
                and attached["review_note"] in NOTES and attached["source_refs"], key)
    files = [*NOTES, "code/check_factor_and_fourier.py"]
    for name, (_,rust,_) in SUITES.items():
        files.extend(["code/"+name+".lean","code/"+rust+".rs"])
    deps = archive["modules"][QFT]["axioms_by_declaration"]
    return {"authority_effect":"None", "source_bindings":bound, "toolchain":archive["toolchain"],
            "lean_version":archive["lean_version"], "qft_reading_ranges":RANGES,
            "archived_axioms":{n:deps[QFT+"."+n] for n in UPSTREAM_THEOREMS},
            "transcript_page_hashes":[sha(v["text"].encode()) for v in transcript],
            "layout_spots":[30,44,49], "local_sha256":{p:sha((root/p).read_bytes()) for p in files}}
