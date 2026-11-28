"""Domain checks for compiled objects."""
from custody import digest
from custody import require
from pathlib import Path
from support.lean_package import PACKAGE
import json


RECORD = "derivations/compiled_objects.json"


INSPECTOR = "code/InspectCompiledObjects.lean"


CHECKER = "code/check_compiled_objects.py"


TARGET = "FromU0ToComputation"


PAPER = "derivations/compiled_objects.md"


def object_path(module):
    return PACKAGE + ".lake/build/lib/lean/" + module.replace(".", "/") + ".olean"


def bindings(root, graph, sources):
    archive = json.loads((root / graph["quantum_package_evidence"]).read_bytes())
    rows = {s["path"]: s for s in sources}
    bound = {}
    for mod in archive["modules"]:
        for path in [object_path(mod), archive["modules"][mod]["source"]]:
            row = rows[path]
            require(archive["checked_sources_and_artifacts"][path] ==
                    {"source_id": row["id"], "sha256": digest(Path(row["location"]).read_bytes())}, path)
            require(row["sha256"] == archive["checked_sources_and_artifacts"][path]["sha256"], path)
            bound[path] = archive["checked_sources_and_artifacts"][path]
    return archive, rows, {"authority_effect": "None", "toolchain": archive["toolchain"],
                           "lean_version": archive["lean_version"], "sources_and_objects": bound,
                           "local_sha256": {p: digest((root/p).read_bytes()) for p in [CHECKER, INSPECTOR, PAPER]}}


def validate(root, graph, sources):
    archive, rows, inputs = bindings(root, graph, sources)
    record = json.loads((root / graph["compiled_objects"]).read_bytes())
    require(graph["compiled_objects"] == RECORD and record["inputs"] == inputs, "compiled object bindings")
    result = record["native"]
    require(result["exit_code"] == 0 and result["command"] == ["leanchecker", "--verbose", TARGET]
            and result["modules_replayed"] == sorted(archive["modules"])
            and set(result["decoded_modules"]) == set(archive["modules"]), "module replay coverage")
    for mod, item in result["decoded_modules"].items():
        source = rows[object_path(mod)]
        require(source["format_review_record"] == RECORD and source["review_status"] == "reviewed_in_full"
                and source["reviewed_byte_ranges_half_open"] == [[0, source["size_bytes"]]], "review scope: " + mod)
        require(sum(item["kinds"].values()) == item["declarations"] ==
                item["kernel_replay_candidates"] + len(item["excluded_partial_definitions"])
                and item["public_theorems_cross_checked"] == len(archive["modules"][mod].get("axioms_by_declaration", {})),
                "declaration coverage: " + mod)
    return result
