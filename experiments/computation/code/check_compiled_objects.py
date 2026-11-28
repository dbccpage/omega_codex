"""Bind the package's decoded Lean objects to a module-local kernel replay."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess

from check_lean_package import PACKAGE, ROOT, lean, require

RECORD = "derivations/compiled_objects.json"
INSPECTOR = "code/InspectCompiledObjects.lean"
CHECKER = "code/check_compiled_objects.py"
TARGET = "FromU0ToComputation"
PAPER = "derivations/compiled_objects.md"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def row_digest(rows):
    return digest(json.dumps(rows, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode())


def object_path(module):
    return PACKAGE + ".lake/build/lib/lean/" + module.replace(".", "/") + ".olean"


def summarize(lines, modules, rows):
    headers = {}
    contents = {}
    current = None
    for line in lines:
        value = json.loads(line)
        if "module" in value:
            current = value["module"]
            require(current in modules and current not in headers, current)
            require(Path(value["object"]).resolve() == Path(rows[object_path(current)]["location"]).resolve(),
                    "different loaded object: " + current)
            headers[current] = value
            contents[current] = {}
        else:
            require(current is not None, "missing module header")
            name = value["name"]
            require(name not in contents[current], "duplicate declaration: " + name)
            value["refs"] = sorted(value["refs"])
            contents[current][name] = value
    require(headers.keys() == modules.keys(), "decoded module set")
    result = {}
    for mod, info in modules.items():
        header = headers[mod]
        decls = contents[mod]
        names = info.get("axioms_by_declaration", {})
        require(all(decls.get(name, {}).get("kind") == "theorem" for name in names), mod + " public theorems")
        require([m for m in header["imports"] if m != "Init"] == info["direct_imports"], mod + " imports")
        skipped = sorted(name for name, item in decls.items() if item["partial"] or item["unsafe"])
        require(all(decls[name]["partial"] and not decls[name]["unsafe"] and name.endswith("._unsafe_rec")
                    for name in skipped), "unexpected replay exclusion: " + mod)
        refs = Counter(origin for item in decls.values() for _, origin in item["refs"])
        slots = {k: v for k, v in header["extensions"]}
        require(len(slots) == len(header["extensions"]), "duplicate extension")
        result[mod] = {"imports": header["imports"], "declarations": len(decls),
                       "kinds": dict(sorted(Counter(d["kind"] for d in decls.values()).items())),
                       "public_theorems_cross_checked": len(names), "excluded_partial_definitions": skipped,
                       "kernel_replay_candidates": len(decls) - len(skipped),
                       "direct_reference_counts_by_origin": dict(sorted(refs.items())),
                       "declaration_records_sha256": row_digest([decls[n] for n in sorted(decls)]),
                       "extra_names": len(header["extras"]), "extra_names_sha256": row_digest(sorted(header["extras"])),
                       "extension_entry_counts": dict(sorted(slots.items()))}
    return result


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


def replay(root, archive, rows):
    package = Path(rows[PACKAGE + "lakefile.toml"]["location"]).parent
    cache = package / ".lake/build/lib/lean"
    version = subprocess.check_output(["lean", "--version"], cwd=package, encoding="utf8").strip()
    require(version == archive["lean_version"], "wrong Lean compiler")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=package, encoding="utf8").strip())
    env = dict(os.environ, LEAN_PATH=str(cache), LEAN_NUM_THREADS="1")
    run = subprocess.run([str(prefix/"bin"/("leanchecker.exe" if os.name == "nt" else "leanchecker")),
                          "--verbose", TARGET], cwd=package, env=env, encoding="utf8", capture_output=True, check=True)
    reports = run.stdout.splitlines()
    modules = archive["modules"]
    require(sorted(reports) == sorted("replaying " + m for m in modules), run.stdout + run.stderr)
    decoded = lean((root/INSPECTOR).read_text(encoding="utf8"), package, cache)
    return {"command": ["leanchecker", "--verbose", TARGET], "exit_code": run.returncode,
            "modules_replayed": sorted(m for m in modules), "mode": "module-local imported environments",
            "tool_source_sha256": {p: digest((prefix/"src/lean"/p).read_bytes())
                                   for p in ["LeanChecker.lean", "Lean/Replay.lean"]},
            "decoded_modules": summarize(decoded.splitlines(), modules, rows)}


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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    archive, rows, inputs = bindings(ROOT, graph, sources)
    if args.record:
        native = replay(ROOT, archive, rows)
        (ROOT/RECORD).write_text(json.dumps({"inputs": inputs, "native": native}, indent=2) + "\n",
                                encoding="utf8", newline="\n")
    result = validate(ROOT, graph, sources)
    if args.replay and not args.record:
        require(replay(ROOT, archive, rows) == result, "kernel or object replay changed")
    print("Checked nine bound Lean objects and their module-level replay record.")
