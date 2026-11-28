"""Domain checks for prediction history."""
from pathlib import Path
import hashlib
import json


def read_json(path):
    return json.loads(path.read_bytes())


def validate_prediction_history(root, graph, sources):
    from support.prediction_history import ARCHIVE
    from support.prediction_history import CONTROLS
    from support.prediction_history import LEAN_SOURCE
    from support.lean_package import PACKAGE
    from support.prediction_history import RECORD
    from support.prediction_history import RUST_SOURCE
    from support.prediction_history import theorem_names

    if graph["prediction_history_evidence"] != RECORD:
        raise ValueError("prediction and history receipt moved")
    record = read_json(root / RECORD)
    prior = read_json(root / graph["quantum_package_evidence"])
    rows = {row["path"]: row for row in sources}
    names = theorem_names((root / LEAN_SOURCE).read_text(encoding="utf8"))
    nodes = {n["id"]: n for n in graph["nodes"]}
    if (record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]
            or record["lean_version"] != prior["lean_version"] or set(record["claims"]) != set(CONTROLS)):
        raise ValueError("prediction and history record scope differs")
    local = {LEAN_SOURCE, RUST_SOURCE, "code/check_lean_package.py", "code/check_prediction_history.py"}
    if record["local_sha256"] != {f: hashlib.sha256((root / f).read_bytes()).hexdigest() for f in local}:
        raise ValueError("checked prediction and history programs changed")
    expected = {PACKAGE + "lean-toolchain"}
    prefix = PACKAGE.removesuffix("lean4/")
    for mod in record["imports"]:
        stem = mod.replace(".", "/")
        expected.update([PACKAGE + stem + ".lean", PACKAGE + ".lake/build/lib/lean/" + stem + ".olean"])
    archives = []
    for script, receipt in ARCHIVE:
        expected.update([prefix + script, prefix + receipt])
        archives.append({"script": prefix + script, "receipt": prefix + receipt,
                         "matching_bytes": rows[prefix + receipt]["size_bytes"]})
    if (record["imports"] != [line.split()[1] for line in (root / LEAN_SOURCE).read_text(encoding="utf8").splitlines()
                               if line.startswith("import ")]
            or record["archive_replays"] != archives or expected != set(record["checked_sources"])):
        raise ValueError("prediction and history source set differs")
    for path in expected:
        row = rows[path]
        binding = {"source_id": row["id"], "sha256": row["sha256"]}
        if (record["checked_sources"][path] != binding
                or hashlib.sha256(Path(row["location"]).read_bytes()).hexdigest() != binding["sha256"]
                or (path.startswith(PACKAGE) and prior["checked_sources_and_artifacts"][path] != binding)):
            raise ValueError(f"prediction and history source drift: {path}")
    for key, tests in CONTROLS.items():
        claim = record["claims"][key]
        ev = nodes[key]["evidence"]
        checked = ev["lean"].get("prediction_review", ev["lean"])
        declarations = claim["axioms_by_declaration"]
        if (set(declarations) != {name for name, node in names.items() if node == key}
                or any(set(ds) - {"propext", "Quot.sound"} for ds in declarations.values())
                or set(checked["declarations"]) != set(declarations)
                or checked["receipt"] != RECORD or ev["rust"]["receipt"] != RECORD
                or checked["source"] != "lean/ComputationReview/PredictionAndHistory.lean"
                or ev["rust"]["source"] != "rust/src/prediction_and_history.rs"
                or claim["rust_tests"] != tests or ev["rust"]["tests"] != tests):
            raise ValueError(f"prediction and history claim binding differs: {key}")
    return len(names)
