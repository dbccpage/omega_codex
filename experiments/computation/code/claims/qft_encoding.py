"""Domain checks for qft encoding."""
from custody import digest as sha
from custody import require
from pathlib import Path
import json


PACKAGE = "experiments/computation/from_u0_to_computation/lean4/"


MOD = "FromU0ToComputation.CyclotomicQFT"


SOURCE = PACKAGE + MOD.replace(".", "/") + ".lean"


ARTIFACT = PACKAGE + ".lake/build/lib/lean/" + MOD.replace(".", "/") + ".olean"


NOTE = "derivations/qft_encoding.md"


RECORD = "derivations/qft_encoding_evidence.json"


LEAN = "code/PhaseEncoding.lean"


RUST = "code/qft_gates.rs"


VERIFIER = "code/check_qft_encoding.py"


DEPENDENCIES = ["qftCircuitGates_length", "qftCircuit_eq_dft_Z2Pow", "qftNoSwap_ne_dft_Z2Pow"]


ARCHIVE = "experiments/computation/from_u0_to_computation/"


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
