"""Verify the truncated Fourier windows and the conditional square-root review."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import PACKAGE, ROOT, lean, require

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


def sha(data):
    return hashlib.sha256(data).hexdigest()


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


def native(root, sources, inputs):
    import pymupdf
    rows = {r["path"]:r for r in sources}
    with pymupdf.open(rows[SINGLE+"paper.pdf"]["location"]) as doc:
        require([sha(page.get_text().encode()) for page in doc] == inputs["transcript_page_hashes"],
                "PDF readback differs from the 54 archived page texts")
    package = Path(rows[PACKAGE+"lakefile.toml"]["location"]).parent
    cache = package/".lake/build/lib/lean"
    require(sha((cache/(QFT.replace(".","/")+".olean")).read_bytes()) == rows[OBJECT]["sha256"], "actual QFT import")
    version = subprocess.check_output(["lean","--version"],cwd=package,encoding="utf8").strip()
    require(version == inputs["lean_version"], "wrong Lean toolchain")
    results = {}
    for name, (namespace, rust, tests) in SUITES.items():
        src = (root/"code"/(name+".lean")).read_text(encoding="utf8")
        imports = re.findall(r"^import ([.\w]+)$",src,re.M)
        require(imports == ([QFT] if name == "FourierWindows" else ["Init"]), name+" imports")
        names = ["ComputationReview."+namespace+"."+n for n in re.findall(r"^theorem (\w+)",src,re.M)]
        query = src + "\n" + "\n".join("#print axioms "+n for n in names)
        deps = {}
        for line in lean(query,package,cache).splitlines():
            hit = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
            require(hit is not None, line)
            deps[hit[1]] = sorted(hit[2].split(", ")) if hit[2] else []
        require(list(deps) == names and len(deps) == (11 if name == "FourierWindows" else 5),
                name+" theorem coverage")
        choice_names = {"one_constant_suffix", "mixed_count"} if name == "BlindSquare" else set()
        for declaration, axioms in deps.items():
            short = declaration.rsplit(".", 1)[1]
            require(set(axioms) <= {"propext", "Quot.sound", "Classical.choice"}
                    and ("Classical.choice" in axioms) == (short in choice_names),
                    f"{declaration} dependencies: {axioms}")
        with tempfile.TemporaryDirectory() as directory:
            binary = Path(directory)/("checks.exe" if os.name == "nt" else "checks")
            subprocess.run(["rustc","--edition=2021","--test",str(root/"code"/(rust+".rs")),"-o",str(binary)],check=True)
            output = subprocess.check_output([str(binary),"--test-threads=1"],encoding="utf8")
            require(sorted(re.findall(r"^test tests::(\w+) \.\.\. ok$",output,re.M)) == sorted(tests),output)
        results[name] = {"imports":imports, "axioms_by_declaration":deps, "rust_tests":tests}
    return {"lean":version,"rust":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),
            "page_texts_reproduced":54,"suites":results}


def validate(root, graph, sources):
    record = json.loads((root/graph["factor_and_fourier_evidence"]).read_bytes())
    require(graph["factor_and_fourier_evidence"] == RECORD and record["inputs"] == bindings(root,graph,sources), RECORD)
    require(record["native"]["page_texts_reproduced"] == 54 and all(
        record["native"]["suites"][suite]["rust_tests"] == details[2] for suite,details in SUITES.items()),
        "native scope")
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    inputs = bindings(ROOT,graph,sources)
    result = {"inputs":inputs,"native":native(ROOT,sources,inputs)}
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n",encoding="utf8",newline="\n")
    require(validate(ROOT,graph,sources) == result,"stored evidence differs from current replay")
    print("Verified the Fourier-window and hidden-root proofs, five Rust tests and 54 PDF pages.")
