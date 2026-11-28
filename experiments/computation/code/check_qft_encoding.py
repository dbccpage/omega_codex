"""Check the QFT description cost, source imports, and the generated gate stream."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require

PACKAGE = "experiments/computation/from_u0_to_computation/lean4/"
MOD = "FromU0ToComputation.CyclotomicQFT"
SOURCE = PACKAGE + MOD.replace(".", "/") + ".lean"
ARTIFACT = PACKAGE + ".lake/build/lib/lean/" + MOD.replace(".", "/") + ".olean"
NOTE = "derivations/qft_encoding.md"
RECORD = "derivations/qft_encoding_evidence.json"
LEAN = "code/PhaseEncoding.lean"
RUST = "code/qft_gates.rs"
VERIFIER = "code/check_qft_encoding.py"
NAMES = ["literalBits_append", "cphase_bits", "prefix_bits", "swap_bits", "circuit_literal_bits"]
TESTS = ["coordinate_and_phase_errors_change_the_matrix", "every_column_matches_positive_dft",
         "every_divisor_comb_has_exact_peaks_and_zeros", "literal_and_compact_phase_counts"]
WIDTHS = list(range(13)) + [24, 40, 64, 100]
DEPENDENCIES = ["qftCircuitGates_length", "qftCircuit_eq_dft_Z2Pow", "qftNoSwap_ne_dft_Z2Pow"]
ARCHIVE = "experiments/computation/from_u0_to_computation/"



def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def checked(row):
    raw = Path(row["location"]).read_bytes()
    require(sha(raw) == row["sha256"], row["path"])
    return raw


def bindings(root, graph, sources):
    rows = {s["path"]:s for s in sources}
    archive = json.loads((root / graph["quantum_package_evidence"]).read_bytes())
    objects = archive["checked_sources_and_artifacts"]
    qft = archive["modules"][MOD]
    require(qft["transitive_imports"] == [], "QFT import closure")
    for path in [SOURCE, ARTIFACT]:
        row = rows[path]
        require(objects[path] == {"source_id":row["id"], "sha256":sha(checked(row))}, path)
    reviewed = {}
    for row in sources:
        if NOTE not in row["review_notes"]:
            continue
        raw = checked(row)
        reviewed[row["path"]] = {"id":row["id"],"sha256":sha(raw),"ranges":row["qft_encoding_ranges"]}
        for start, stop in row["qft_encoding_ranges"]:
            require(1 <= start <= stop <= len(raw.decode("utf-8-sig").splitlines())
                    and any(a <= start and stop <= b for a,b in row["reviewed_ranges"]), row["path"])
    expected = {SOURCE,PACKAGE+"FromU0ToComputation/QuantumCircuitBridge.lean",
                ARCHIVE+"paper_change_log.md",ARCHIVE+"README.md","lean4/Computation/RationalCircuitError.lean",
                "lean4/Computation/PeelCandidateBounds.lean"}
    require(set(reviewed) == expected, "reviewed source set")
    require(all(rows[p]["review_status"] == "reviewed_in_full" for p in expected-{SOURCE}),"full readings")
    for node in ["CMP-013","CMP-023","CMP-024","CMP-025"]:
        item = next(n for n in graph["nodes"] if n["id"] == node)["supplemental_evidence"]["qft_encoding"]
        require(item["authority_effect"] == "None" and item["receipt"] == RECORD and item["review_note"] == NOTE
                and set(item["source_refs"]) <= {x["id"] for x in reviewed.values()},node)
    return {"authority_effect":"None", "reviewed_sources":reviewed, "cache":objects[ARTIFACT],
            "source_dependencies":{n:qft["axioms_by_declaration"][MOD+"."+n] for n in DEPENDENCIES},
            "local_sha256":{p:sha((root/p).read_bytes()) for p in [LEAN,RUST,VERIFIER,NOTE]}}


def native(root, graph, sources):
    rows = {s["path"]:s for s in sources}
    package = Path(rows[PACKAGE+"lakefile.toml"]["location"]).parent
    cache = package / ".lake/build/lib/lean"
    require(sha((cache/(MOD.replace(".","/")+".olean")).read_bytes()) == rows[ARTIFACT]["sha256"],
            "loaded QFT object differs from the checked object")
    package_record = json.loads((root/graph["quantum_package_evidence"]).read_bytes())
    version = subprocess.check_output(["lean","--version"],cwd=package,encoding="utf8").strip()
    require(version == package_record["lean_version"], "compiler version")
    src = (root/LEAN).read_text(encoding="utf8")
    require(re.findall(r"^import ([.\w]+)$",src,re.M) == [MOD] and
            re.findall(r"^theorem (\w+)",src,re.M) == NAMES, "local declarations and imports")
    names = ["ComputationReview.PhaseEncoding."+n for n in NAMES]
    query = src + "\n" + "\n".join("#print axioms "+n for n in names)
    reports = lean(query,package,cache).strip().splitlines()
    deps = {}
    for line in reports:
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
        require(m is not None,line)
        deps[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    require(list(deps) == names and all(set(v) <= {"propext","Quot.sound"} for v in deps.values()),
            "local theorem reports")
    query = """
import FromU0ToComputation.CyclotomicQFT
open FromU0ToComputation.CyclotomicQFT
#eval show IO Unit from do
  for n in WIDTHS do
    IO.println s!"width {n}"
    for g in qftCircuitGates n do
      match g with
      | .hadamard q => IO.println s!"H {q.val}"
      | .cphase c t power => IO.println s!"P {c.val} {t.val} {power}"
      | .swap a b => IO.println s!"S {a.val} {b.val}"
""".replace("WIDTHS", str(WIDTHS))
    lean_rows = lean(query,package,cache).splitlines()
    cursor = 0
    comparisons = {}
    with tempfile.TemporaryDirectory() as td:
        binary = Path(td)/("qft.exe" if os.name == "nt" else "qft")
        subprocess.run(["rustc","--edition=2021","--test",str(root/RUST),"-o",str(binary)],check=True)
        out = subprocess.check_output([str(binary),"--test-threads=1"],encoding="utf8")
        require(sorted(re.findall(r"^test tests::(\w+) \.\.\. ok$",out,re.M)) == TESTS, out)
        subprocess.run(["rustc","--edition=2021",str(root/RUST),"-o",str(binary)],check=True)
        for n in WIDTHS:
            require(lean_rows[cursor] == f"width {n}", f"width {n}")
            cursor += 1
            rust_rows = subprocess.check_output([str(binary),str(n)],encoding="utf8").splitlines()
            decoded = []
            bits = 0
            for line in rust_rows:
                fields = line.split()
                if fields[0] == "P":
                    k = int(fields[3])
                    require(0 <= k < n, line)
                    bits += k+1
                    fields[3] = str(1<<k)
                decoded.append(" ".join(fields))
            count = n*(n+1)//2 + n//2
            require(len(decoded) == count and decoded == lean_rows[cursor:cursor+count], f"gate comparison n={n}")
            require(6*bits == (n-1)*n*(2*n-1), f"bit count n={n}")
            comparisons[str(n)] = {"gate_count":count,"literal_power_bits":bits,
                                   "stream_sha256":sha(("\n".join(decoded)).encode())}
            cursor += count
    require(cursor == len(lean_rows), "uncompared Lean stream")
    return {"lean":version,"rust":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),
            "axioms_by_declaration":deps,"rust_tests":TESTS,"gate_comparisons":comparisons,
            "matrix_widths":list(range(1,7)), "basis_entries":sum(4**n for n in range(1,7)),
            "periodic_inputs":sum(2**(n+1)-1 for n in range(1,7))}


def validate(root, graph, sources):
    record = json.loads((root/graph["qft_encoding_evidence"]).read_bytes())
    require(graph["qft_encoding_evidence"] == RECORD and record["inputs"] == bindings(root,graph,sources), RECORD)
    require(record["native"]["rust_tests"] == TESTS and list(record["native"]["gate_comparisons"]) == list(map(str,WIDTHS))
            and record["native"]["basis_entries"] == 5460, "native replay scope")
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    if args.record:
        record = {"inputs":bindings(ROOT,graph,sources),"native":native(ROOT,graph,sources)}
        (ROOT/RECORD).write_text(json.dumps(record,indent=2,ensure_ascii=False)+"\n",encoding="utf8",newline="\n")
    else:
        require(validate(ROOT,graph,sources)["native"] == native(ROOT,graph,sources),"native replay differs")
    print("Checked the QFT proof, gate streams, four Rust tests and exact circuit entries.")
