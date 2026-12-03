"""Replay the declared Lake modules, Cargo tests and separate document controls."""
from importlib import import_module
from pathlib import Path
import json
import os
import re
import subprocess
import tomllib

from custody import ROOT, digest, install, require
from prepare_native import prepare
from published import PUBLISHED

RESULT = "derivations/native_replay.json"
REGISTRY = "code/claims.json"


def invoke(args, directory, **kwargs):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")
    env.setdefault("CARGO_BUILD_JOBS", "1")
    result = subprocess.run(args, cwd=directory, capture_output=True, encoding="utf8", env=env, **kwargs)
    if result.returncode:
        raise ValueError(f"{args} exited {result.returncode}: {result.stdout[-3200:]}\n{result.stderr[-3200:]}")
    return result.stdout


def package_inputs(root):
    inputs = {}
    paths = [root / "code" / name for name in (
        "review_corpus.py", "registry.py", "custody.py", "graph_checks.py", "published.py",
        "native_replay.py", "prepare_native.py", "native_sources.json", "bytecode.py", "checkout_sources.py",
        "native_imports.py")]
    for folder in ("code/claims", "code/support", "code/src"):
        paths.extend(sorted(p for p in (root / folder).glob("*") if p.is_file()))
    paths.extend(sorted((root / "lean4").glob("*.lean")))
    paths.extend(root / name for name in ("lean4/lean-toolchain", "lean4/lakefile.review.toml",
                                          "lean4/lake-manifest.review.json", "code/Cargo.toml", "code/Cargo.lock"))
    for path in paths:
        inputs[path.relative_to(root).as_posix()] = digest(path.read_bytes())
    return inputs


def packages(root):
    prepare(root)
    lean = root / "lean4"
    rust = root / "code"
    libs = tomllib.loads((lean / "lakefile.review.toml").read_text(encoding="utf8"))["lean_lib"]
    modules = next(lib["roots"] for lib in libs if lib["name"] == "ComputationReview")
    review_sources = {p.stem for p in lean.glob("*.lean")
                      if not p.name.startswith("External") and p.stem not in {"Audit", "FromU0ToComputation"}}
    require(set(modules) == review_sources, "Lake witness coverage")
    lake = ["lake", "-f", "lakefile.review.toml"]
    invoke(lake + ["build", "ComputationReview"], lean)
    report = invoke(lake + ["env", "lean", "--run", "Audit.lean", *modules], lean)
    axioms = {}
    for line in report.splitlines():
        parsed = json.loads(line)
        require(parsed["module"] in modules and parsed["module"] not in axioms, "duplicate or unknown module")
        axioms[parsed["module"]] = parsed["axioms"]
    require(set(axioms) == set(modules), "missing kernel result")
    cargo = ["cargo", "test", "--offline", "--locked", "-p", "computation_review"]
    output = invoke(cargo + ["--", "--test-threads=1"], rust)
    tests = sorted(re.findall(r"^test ([\w:]+) \.\.\. ok$", output, re.M))
    expected = sorted(re.findall(r"^([\w:]+): test$", invoke(cargo + ["--", "--list"], rust), re.M))
    require(tests and tests == expected and len(set(tests)) == len(tests), "missing, ignored or duplicated Cargo tests")
    manifest = tomllib.loads((rust / "Cargo.toml").read_text(encoding="utf8"))
    bin_paths = {rust / entry["path"] for entry in manifest["bin"]}
    modules_with_tests = {p.stem for p in (rust / "src").glob("*.rs") if p.name != "lib.rs" and p not in bin_paths}
    compiled = {test.partition("::")[0] for test in tests}
    require(modules_with_tests <= compiled, f"Cargo omitted witnesses: {sorted(modules_with_tests - compiled)}")
    binaries = {}
    for binary in ("primitive_controls", "acceptance_reports"):
        binaries[binary] = json.loads(invoke(["cargo", "run", "--quiet", "--locked", "--offline", "--bin", binary], rust))
    return {"lean_version": invoke(lake + ["env", "lean", "--version"], lean).strip(),
            "rust_version": invoke(["rustc", "--version"], rust).strip(),
            "axioms": axioms, "rust_tests": tests, "binary_outputs": binaries}


def replay_documents(sources, claims):
    by_path = {r["path"]: r for r in sources}
    result = {}
    for name, claim in claims.items():
        for spec in claim.get("replays", []):
            module, member = spec["check"].split(":")
            fn = getattr(import_module(module), member)
            record = json.loads((ROOT / name).read_bytes())
            if spec.get("field"):
                value = fn(by_path)
                require(value == record[spec["field"]], f"{name}: {spec['field']} replay")
            else:
                fn(PUBLISHED, record, sources)
            result[spec["check"]] = "pass"
    return result


def check_policy(native, registered):
    choices = {}
    for module, declarations in native["axioms"].items():
        for name, actual in declarations.items():
            require(len(actual) == len(set(actual)) and set(actual) <= {"propext", "Quot.sound", "Classical.choice"},
                    f"{module}.{name}: unexpected Lean dependencies {actual!r}")
            if "Classical.choice" in actual:
                choices.setdefault(module, []).append(name)
    if registered is not None:
        require({k: sorted(v) for k,v in choices.items()} == registered, "per-declaration Classical.choice policy")
    return {k: sorted(v) for k, v in sorted(choices.items())}


def historical_matches(native, claims):
    """Compare every shared named theorem with its original published dependency list."""
    declarations = {name: deps for module in native["axioms"].values() for name, deps in module.items()}
    matched = {}

    def visit(value, found):
        if isinstance(value, list):
            for item in value:
                visit(item, found)
        elif isinstance(value, dict):
            for key, item in value.items():
                if key in declarations and isinstance(item, list) and all(isinstance(a, str) for a in item):
                    require(sorted(item) == declarations[key], f"{key}: historical {item} vs kernel {declarations[key]}")
                    found.add(key)
                else:
                    visit(item, found)

    for path, claim in claims.items():
        if "record" in claim:
            found = set()
            visit(json.loads((ROOT / path).read_bytes()), found)
            if found:
                matched[path] = sorted(found)
    require(any("ComputationReview.BoundaryCounts.pin_reads_entry" in names for names in matched.values()),
            "missing historical boundary-count comparison")
    return matched


def historical_rust_tests(native, claims):
    """Bind each local Cargo test credited in the different published receipt formats."""
    actual = native["rust_tests"]
    matches = {}

    def collect(names, found, candidates, module=None):
        require(isinstance(names, list), "expected a list of published Rust tests")
        for name in names:
            require(isinstance(name, str) and name, "expected a published Rust test name")
            hits = [test for test in candidates if test == name or test.endswith("::" + name)]
            if len(hits) > 1 and module:
                hits = [test for test in hits if test.startswith(module + "::")]
            require(len(hits) == 1, f"missing or ambiguous published Rust test {name}: {hits}")
            found.add(hits[0])

    def visit(value, found, module, path=()):
        if isinstance(value, list):
            for item in value:
                visit(item, found, module, path)
        elif isinstance(value, dict):
            for key, item in value.items():
                field = (*path, key)
                if key == "rust_tests" and isinstance(item, dict):
                    for filename, names in item.items():
                        require(filename.endswith(".rs") and isinstance(names, list),
                                f"invalid Rust test group {filename}")
                        prefix = Path(filename).stem + "::"
                        collect(names, found, [test for test in actual if test.startswith(prefix)])
                elif key == "rust_tests" or field in {
                    ("native", "tests"), ("native", "rust_checks"), ("rust_controls",)
                }:
                    collect(item, found, actual, module)
                else:
                    visit(item, found, module, field)

    for path, claim in claims.items():
        if "record" in claim:
            found = set()
            visit(json.loads((ROOT / path).read_bytes()), found, claim.get("rust_test_module"))
            if found:
                matches[path] = sorted(found)
    return matches


def verify(mode, graph, sources):
    registry = json.loads((ROOT / REGISTRY).read_bytes())
    definition = registry["@native"]
    require(definition["result"] == RESULT, "unregistered native replay record")
    path = ROOT / RESULT
    if mode != "record":
        data = path.read_bytes()
        require(digest(data) == definition["result_sha256"], "native replay receipt changed")
        expected = json.loads(data)
        require(expected["authority_effect"] == "None" and expected["inputs"] == package_inputs(ROOT),
                "native replay inputs changed")
        active = {entry["check"] for claim in registry.values() for entry in claim.get("replays", [])}
        require(expected["document_checks"] == dict.fromkeys(active, "pass"), "document replay registry changed")
        require(expected["historical_rust_tests"] == historical_rust_tests(expected["native"], registry),
                "historical Rust test coverage changed")
        check_policy(expected["native"], definition["choice_by_declaration"])
        require(expected["historical_matches"] == historical_matches(expected["native"], registry),
                "historical theorem coverage changed")
    if mode != "validate":
        native = packages(ROOT)
        choices = check_policy(native, definition.get("choice_by_declaration"))
        documents = replay_documents(sources, registry)
        observed = {"authority_effect": "None", "inputs": package_inputs(ROOT), "native": native,
                    "document_checks": documents, "historical_matches": historical_matches(native, registry),
                    "historical_rust_tests": historical_rust_tests(native, registry)}
        if mode == "record":
            data = (json.dumps(observed, indent=2, sort_keys=True) + "\n").encode()
            definition.update(result_sha256=digest(data), choice_by_declaration=choices)
            install(path, data)
            install(ROOT / REGISTRY, (json.dumps(registry, indent=2) + "\n").encode())
            expected = observed
        elif observed != expected:
            from registry import first_difference
            raise ValueError("fresh replay differs: " + first_difference(expected, observed))
    report = expected["native"]
    return {"lean_modules": len(report["axioms"]), "theorems": sum(map(len, report["axioms"].values())),
            "rust_tests": len(report["rust_tests"]), "document_checks": len(expected["document_checks"])}
