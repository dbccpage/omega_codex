"""Read the pinned package cache and compare its actual theorem dependencies to the source audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "experiments/computation/from_u0_to_computation/lean4/"
AUDIT = "experiments/computation/from_u0_to_computation/evidence/lean_axiom_audit.json"
RECORD = ROOT / "derivations/quantum_package_evidence.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def lean(code, cwd, cache=None):
    env = os.environ.copy()
    if cache is not None:
        env["LEAN_PATH"] = str(cache)
    run = subprocess.run(["lean", "--stdin"], cwd=cwd, env=env, input=code,
                         encoding="utf-8", capture_output=True)
    if run.returncode:
        raise ValueError(run.stdout + run.stderr)
    return run.stdout


def decode_index(data, module, source, imports):
    require(data["version"] == 5 and data["module"] == module, f"incorrect index: {module}")
    require(data["directImports"] == [[m, False, False, False] for m in imports], f"index imports: {module}")
    lines = source.split("\n")
    widths = [len(s.rstrip("\r").encode("utf-16-le")) // 2 for s in lines]

    def span(coords):
        a, b, c, d = coords[:4]
        require(0 <= a <= c < len(lines) and (a, b) <= (c, d)
                and 0 <= b <= widths[a] and 0 <= d <= widths[c], f"invalid index span: {module} {coords}")

    for name, loc in data["decls"].items():
        require(len(loc) == 8 and name, f"missing declaration span: {module}")
        span(loc[:4])
        span(loc[4:])
        require(tuple(loc[:2]) <= tuple(loc[4:6]) <= tuple(loc[6:8]) <= tuple(loc[2:4]),
                f"selection outside declaration: {module} {name}")
    usages = 0
    for key, refs in data["references"].items():
        target = json.loads(key)["c"]
        require(target["m"] and target["n"], f"invalid reference: {module}")
        if refs["definition"] is not None:
            span(refs["definition"])
        for loc in refs["usages"]:
            span(loc)
            usages += 1
    return {"declarations_indexed": len(data["decls"]), "reference_targets": len(data["references"]),
            "use_locations": usages}


def inspect_package():
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = {r["path"]: r for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()
            if (r := json.loads(line))}
    files = {}

    def read(path):
        row = rows[path]
        raw = Path(row["location"]).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        require(digest == row["sha256"], f"source drift: {path}")
        files[path] = {"source_id": row["id"], "sha256": digest}
        return raw

    manifest = json.loads(read(PACKAGE + "lake-manifest.json"))
    config = tomllib.loads(read(PACKAGE + "lakefile.toml").decode())
    toolchain = read(PACKAGE + "lean-toolchain").decode().strip()
    require(manifest["packages"] == [] and manifest["name"] == config["name"], "unexpected package dependencies")
    modules = config["lean_lib"][0]["roots"]
    root_module, = config["defaultTargets"]
    audit = json.loads(read(AUDIT))
    require(set(audit["modules"]) == set(modules) - {root_module}, "module census differs")
    package = Path(rows[PACKAGE + "lakefile.toml"]["location"]).parent
    cache = package / ".lake/build/lib/lean"
    version = subprocess.check_output(["lean", "--version"], cwd=package, encoding="utf-8").strip()
    require(version == audit["lean_version"] and toolchain == audit["toolchain"], "wrong Lean toolchain")

    direct = {}
    results = {}
    expected_hashes = []
    source_inputs = []
    logs = []
    for mod in modules:
        stem = mod.replace(".", "/")
        source_path = PACKAGE + stem + ".lean"
        source = read(source_path).decode("utf-8-sig")
        direct[mod] = re.findall(r"^import\s+([\w.]+)[ \t]*\r?$", source, re.M)
        lib = PACKAGE + ".lake/build/lib/lean/" + stem
        ir = PACKAGE + ".lake/build/ir/" + stem
        trace = json.loads(read(lib + ".trace"))
        setup = json.loads(read(ir + ".setup.json"))
        require(setup["name"] == mod and setup["package"] == config["name"] and setup["options"] == {}
                and not setup["isModule"] and setup["dynlibs"] == setup["plugins"] == [], "wrong setup: " + mod)
        require(trace["synthetic"] is False and trace["schemaVersion"] == "2025-09-10"
                and not trace["outputs"]["m"], "wrong trace schema: " + mod)
        input_keys = dict(trace["inputs"])
        require(len(input_keys) == len(trace["inputs"]), "duplicate trace input: " + mod)
        dep_inputs = dict(input_keys["deps"])["imports"]
        if direct[mod]:
            suffixes = (" transitive imports (legacy)", ":importAllArts")
            require([key for key, _ in dep_inputs] == [m + s for m in direct[mod] for s in suffixes]
                    and all(re.fullmatch(r"[0-9a-f]{16}", value) for _, value in dep_inputs),
                    "trace import list differs: " + mod)
        else:
            require(dep_inputs == "00000000000006bb", "trace has undeclared imports: " + mod)
        require(dict(input_keys["libs"]) == dict.fromkeys(
            ("import dynlibs", "package external libraries", "module dynlibs", "module plugins"),
            "00000000000006bb"), "trace host libraries differ: " + mod)
        original_source = next(k for k in input_keys if k.replace("\\", "/").endswith("/" + stem + ".lean"))
        source_inputs.append((source_path, True, input_keys[original_source]))
        command, = trace["log"]
        require(command["level"] == "trace" and original_source in command["message"]
                and all(x in command["message"] for x in [" -o ", " -i ", " -c ", " --setup ", " --json"]),
                "missing invocation: " + mod)
        logs.append((mod, trace, setup))
        outputs = trace["outputs"]
        object_name, = outputs["o"]
        for path, recorded in [(lib + ".olean", object_name), (lib + ".ilean", outputs["i"]), (ir + ".c", outputs["c"])]:
            sidecar = read(path + ".hash").decode("ascii")
            require(sidecar + Path(path).suffix == recorded, f"unbound output sidecar: {path}")
            read(path)
            expected_hashes.append((path, False, sidecar))
        obj = Path(rows[lib + ".olean"]["location"]).read_bytes()
        require(obj.startswith(b"olean") and version.split("commit ")[1][:40].encode() in obj[:128],
                "object version mismatch: " + mod)
        index = json.loads(Path(rows[lib + ".ilean"]["location"]).read_bytes())
        results[mod] = {"source": source_path, "direct_imports": direct[mod],
                        "source_lake_hash": input_keys[original_source], "trace_dependency_hash": trace["depHash"],
                        **decode_index(index, mod, source, direct[mod])}
        if mod != root_module:
            previous = audit["modules"][mod]
            require(previous["source"] == source_path and previous["source_sha256"] == files[source_path]["sha256"],
                    "audit source mismatch: " + mod)
            missing = set(previous["dependencies"]) - set(index["decls"])
            require(not missing, f"theorem absent from index: {missing}")
    for mod, trace, setup in logs:
        closure = set(direct[mod])
        frontier = list(closure)
        while frontier:
            dependency = frontier.pop()
            for ancestor in direct[dependency]:
                if ancestor not in closure:
                    closure.add(ancestor)
                    frontier.append(ancestor)
        require(set(setup["importArts"]) == closure, "incorrect setup closure: " + mod)
        for dep, paths in setup["importArts"].items():
            require(len(paths) == 1 and len(paths[0]) == 1 and paths[0][0].replace("\\", "/").endswith(
                "/.lake/build/lib/lean/" + dep.replace(".", "/") + ".olean"), "wrong imported object: " + dep)
        results[mod]["transitive_imports"] = sorted(closure)

    commands = ["import Lake.Build.Trace"]
    hashes = source_inputs + expected_hashes
    for path, is_text, _ in hashes:
        filename = json.dumps(Path(rows[path]["location"]).as_posix(), ensure_ascii=False)
        mode = "true" if is_text else "false"
        commands.append(f"#eval do IO.println (← Lake.computeFileHash {filename} {mode})")
    observed = lean("\n".join(commands), package).splitlines()
    require(len(observed) == len(hashes), "incomplete Lake hash output")
    for actual, (path, _, expected) in zip(observed, hashes):
        require(actual == expected, "Lake hash differs: " + path)

    names = {name: deps for data in audit["modules"].values() for name, deps in data["dependencies"].items()}
    require(all(re.fullmatch(r"[\w.'₀-₉]+", name) for name in names), "unexpected Lean identifier")
    commands = ["import " + root_module] + ["#print axioms " + name for name in names]
    text = lean("\n".join(commands), package, cache)
    reports = re.findall(r"^'(.+?)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text, re.M)
    actual = {name: sorted(x.strip() for x in deps.split(",") if x.strip()) for name, deps in reports}
    require(len(reports) == len(actual) and actual == {k: sorted(v) for k, v in names.items()},
            "cached theorem dependencies differ from archive")
    require(audit["AuthorityEffect"] == "None" and audit["modules_checked"] == len(audit["modules"])
            and audit["total_public_theorems"] == len(actual)
            and audit["total_zero_axiom_theorems"] == sum(not deps for deps in actual.values()), "audit totals differ")
    for mod, data in audit["modules"].items():
        observed_axioms = sorted({a for deps in data["dependencies"].values() for a in deps})
        require(data["theorems_checked"] == len(data["dependencies"]) and sorted(data["observed_axioms"]) == observed_axioms
                and data["zero_axiom_theorems"] == sum(not xs for xs in data["dependencies"].values())
                and not data["disallowed_axioms"] and not data["missing_declarations"], f"incorrect module totals: {mod}")
        results[mod]["axioms_by_declaration"] = {n: actual[n] for n in data["dependencies"]}
    local_files = ["code/check_lean_package.py", "code/quantum_readout.rs"]
    return {"local_sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in local_files},
            "authority_effect": "None", "guide_revision": graph["guide"]["repository_revision"], "toolchain": toolchain,
            "lean_version": version, "package": config["name"], "checked_sources_and_artifacts": files,
            "modules": results, "lake_hashes_recomputed": len(hashes), "archived_theorems_requeried": len(actual),
            "zero_axiom_theorems": sum(not deps for deps in actual.values())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="Write the replay result to the local evidence file.")
    args = parser.parse_args()
    result = inspect_package()
    if args.record:
        RECORD.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    else:
        require(result == json.loads(RECORD.read_bytes()), "replay differs from recorded package review")
    print(f"{len(result['modules'])} modules, {result['lake_hashes_recomputed']} Lake hashes, "
          f"{result['archived_theorems_requeried']} archived theorem dependencies checked")


if __name__ == "__main__":
    main()
