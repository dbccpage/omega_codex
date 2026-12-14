"""Domain checks for quantum package."""
from pathlib import Path
import hashlib
import json


def read_json(path):
    return json.loads(path.read_bytes())


def validate_quantum_package(root, graph, sources):
    record_path = graph["quantum_package_evidence"]
    record = read_json(root / record_path)
    inventory = {r["id"]: r for r in sources}
    if record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]:
        raise ValueError("quantum package terms or revision changed")
    if set(record["local_sha256"]) != {"code/check_lean_package.py", "code/quantum_readout.rs"}:
        raise ValueError("quantum verification code binding missing")
    for path, digest in record["local_sha256"].items():
        if hashlib.sha256((root / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"quantum verification code changed: {path}")
    package = "experiments/computation/from_u0_to_computation/lean4/"
    audit_path = "experiments/computation/from_u0_to_computation/evidence/lean_axiom_audit.json"
    files = record["checked_sources_and_artifacts"]
    modules = record["modules"]
    expected = {package + name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")} | {audit_path}
    for mod, details in modules.items():
        stem = mod.replace(".", "/")
        if details["source"] != package + stem + ".lean":
            raise ValueError(f"unbound module source: {mod}")
        expected.add(details["source"])
        for directory, endings in (("ir/", [".c", ".c.hash", ".setup.json"]),
                                   ("lib/lean/", [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"])):
            expected.update(package + ".lake/build/" + directory + stem + ext for ext in endings)
    if set(files) != expected:
        raise ValueError("quantum artifact inventory differs")
    for path, binding in files.items():
        row = inventory[binding["source_id"]]
        if (row["path"] != path or row["sha256"] != binding["sha256"]
                or hashlib.sha256(Path(row["location"]).read_bytes()).hexdigest() != binding["sha256"]):
            raise ValueError(f"changed quantum artifact: {path}")
    archive = read_json(Path(inventory[files[audit_path]["source_id"]]["location"]))
    root_module = "FromU0ToComputation"
    if (set(modules) != {root_module, *archive["modules"]} or record["toolchain"] != archive["toolchain"]
            or record["lean_version"] != archive["lean_version"] or record["lake_hashes_recomputed"] != 4 * len(modules)):
        raise ValueError("quantum module census or toolchain changed")
    names = {}
    for mod, old in archive["modules"].items():
        deps = modules[mod]["axioms_by_declaration"]
        if deps != {name: sorted(vals) for name, vals in old["dependencies"].items()}:
            raise ValueError(f"archived theorem dependencies differ: {mod}")
        names.update(deps)
    if (record["archived_theorems_requeried"] != len(names)
            or record["zero_axiom_theorems"] != sum(not ds for ds in names.values())):
        raise ValueError("quantum theorem totals changed")
    for node in graph["nodes"]:
        entry = node["evidence"]["lean"]
        if entry.get("receipt") == record_path:
            for decl in entry["declarations"]:
                mod = decl.rsplit(".", 1)[0]
                if decl not in names or files[modules[mod]["source"]]["source_id"] not in node["source_refs"]:
                    raise ValueError(f"unbound theorem on {node['id']}: {decl}")
    return len(names)
