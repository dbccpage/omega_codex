"""Re-emit each frozen C file, inspect its function definitions, and run the language-erasure control."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import PACKAGE, ROOT, lean, require
from check_reader_sources import source_bytes

NOTE = "derivations/compiler_readout.md"
RECORD = "derivations/compiler_readout.json"
CHECKER = "code/check_compiler_readout.py"
RUST = "code/acceptance_reports.rs"
EXAMPLES = {
    "AlgebrizationQueryEvasion": ["evasionPoly", "findPivotAux", "evalPoly"],
    "AlgorithmicComplexity": ["univMachine", "isCompressible", "allWordsLt"],
    "BoundaryProjectionBridge": ["bellPlusVec", "bellMinusVec", "jointH2ParityReadout", "pathListPushforward"],
    "CombinatorAndReversibleBasis": ["toffoli", "fredkin", "minSinkDilation"],
    "CyclotomicQFT": ["qftCircuitGates", "dftMat"],
    "IrreducibilityAndHierarchy": ["cRun", "rule90Fast", "concreteSim"],
    "MultiwayCausalInvariance": ["MPath.labels", "collideApply", "seqApply"],
    "QuantumCircuitBridge": ["matH2", "IsConstant", "IsBalanced", "groverCircuit"],
}
C_FUNCTION = re.compile(r"^([\w* ]+)\s+(\w+)\([^;\n]*\)\s*\{$", re.M)
ROUTES = {
    "CMP-000": set(EXAMPLES),
    "CMP-007": {"MultiwayCausalInvariance"},
    "CMP-011": {"AlgorithmicComplexity"},
    "CMP-014": {"IrreducibilityAndHierarchy"},
    "CMP-015": {"CombinatorAndReversibleBasis", "AlgebrizationQueryEvasion"},
    "CMP-019": {"IrreducibilityAndHierarchy"},
    "CMP-022": {"BoundaryProjectionBridge"},
    "CMP-023": {"QuantumCircuitBridge"},
    "CMP-024": {"CyclotomicQFT"},
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def paths(module):
    name = "FromU0ToComputation/" + module
    ir = PACKAGE + ".lake/build/ir/" + name
    return PACKAGE + name + ".lean", ir + ".setup.json", ir + ".c"


def inputs(root, graph, rows):
    archive = json.loads((root / graph["quantum_package_evidence"]).read_bytes())
    binding = {}
    for mod in EXAMPLES:
        source, setup_path, output = paths(mod)
        checked = {}
        for path in [source, setup_path, output]:
            row = rows[path]
            checked[path] = digest(source_bytes(row))
            require(checked[path] == archive["checked_sources_and_artifacts"][path]["sha256"], path)
        setup = json.loads(source_bytes(rows[setup_path]))
        require(setup["name"] == "FromU0ToComputation." + mod and setup["package"] == "from_u0_to_computation"
                and setup["options"] == {} and not setup["plugins"] and not setup["dynlibs"], setup_path)
        for name, files in setup["importArts"].items():
            key = PACKAGE + ".lake/build/lib/lean/" + name.replace(".", "/") + ".olean"
            require(len(files) == 1 and len(files[0]) == 1 and
                    digest(Path(files[0][0]).read_bytes()) == rows[key]["sha256"] ==
                    archive["checked_sources_and_artifacts"][key]["sha256"], key)
            checked[key] = rows[key]["sha256"]
        binding[mod] = checked
    return {
        "authority_effect": "None",
        "lean_version": archive["lean_version"],
        "modules": binding,
        "local_sha256": {p: digest((root / p).read_bytes()) for p in [CHECKER, RUST, NOTE]},
    }


def ran(args, cwd, env=None):
    run = subprocess.run(args, cwd=cwd, env=env, capture_output=True)
    require(run.returncode == 0, (run.stdout + run.stderr).decode("utf-8", errors="replace"))
    return run.stdout


def symbol_stems(archive, package, cache):
    names = []
    for short, examples in EXAMPLES.items():
        module = "FromU0ToComputation." + short
        names.extend(archive["modules"][module]["axioms_by_declaration"])
        names.extend(module + "." + example for example in examples)
    require(len(names) == len(set(names)) and all(re.fullmatch(r"[\w.]+", n) for n in names), "probe names")
    program = """import Lean
import FromU0ToComputation
open Lean
set_option maxRecDepth 4096
run_cmd
  let env ← getEnv
  for item in NAMES do
    let name := item.toName
    unless env.contains name do throwError "missing {item}"
    IO.println (item ++ " " ++ getSymbolStem env name)
"""
    output = lean(program.replace("NAMES", json.dumps(names)), package, cache)
    stems = dict(line.split() for line in output.splitlines())
    require(stems.keys() == set(names), "unresolved Lean constant")
    return stems


def clang_bodies(leanc, cfile):
    dump = ran([str(leanc), "-fsyntax-only", "-Xclang", "-ast-dump", "-Xclang", "-ast-dump-filter",
                "-Xclang", "from__u0__to__computation_", str(cfile)], cfile.parent).decode("utf8")
    bodies = set()
    for section in re.split(r"^Dumping ", dump, flags=re.M)[1:]:
        name, _, tree = section.partition(":\n")
        if tree.startswith("FunctionDecl ") and re.search(r"^[|\x60]-CompoundStmt ", tree, re.M):
            require(name not in bodies, "duplicate C body " + name)
            bodies.add(name)
    return bodies


def inspect_module(mod, temp, env, package, leanc, rows, archive, stems):
    module = "FromU0ToComputation." + mod
    src, setup, emitted = paths(mod)
    work = temp / "FromU0ToComputation"
    work.mkdir(exist_ok=True)
    lean_file = work / (mod + ".lean")
    lean_file.write_bytes(source_bytes(rows[src]))
    cfile = work / (mod + ".c")
    ran(["lean", "-j1", "-R", str(temp), "--setup=" + rows[setup]["location"], "-c", str(cfile), str(lean_file)],
        package, env)
    raw = cfile.read_bytes()
    require(raw == source_bytes(rows[emitted]), "C bytes differ for " + module)
    lines = raw.decode("utf8").splitlines()
    require(len(lines) == rows[emitted]["line_count"] and lines[1] == "// Module: " + module, emitted)
    matches = list(C_FUNCTION.finditer("\n".join(lines)))
    names = {match[2] for match in matches}
    require(len(matches) == len(names) and names == clang_bodies(leanc, cfile), module + " function census")
    examples = {e: stems[module + "." + e] for e in EXAMPLES[mod]}
    require(set(examples.values()) <= names, module + " example function")
    theorems = archive["modules"][module]["axioms_by_declaration"]
    require(not names.intersection(stems[name] for name in theorems), module + " public theorem stem in C bodies")
    return {
        "lines": len(lines),
        "emitted_bytes": len(raw),
        "emitted_sha256": digest(raw),
        "function_definitions": len(names),
        "defined_names_sha256": digest("\n".join(sorted(names)).encode("utf8")),
        "named_operations": examples,
        "audited_public_theorems": len(theorems),
        "storage": dict(sorted(Counter(m[1].strip().split()[0] for m in matches).items())),
    }


def control_source(bit, reflect):
    accepted = str(bit).lower()
    rejected = str(not bit).lower()
    source = f"""namespace ReceiptProbe
def accepts (word : Bool) : Prop := word = {accepted}
theorem accepts_exactly (word : Bool) : accepts word ↔ word = {accepted} := Iff.rfl
example : accepts {accepted} := rfl
example : ¬ accepts {rejected} := by intro h; cases h
def payload (word : Bool) : Bool := word
"""
    if reflect:
        source += f"""def decideAccepted (word : Bool) : Bool := word == {accepted}
theorem decideAccepted_correct (word : Bool) : decideAccepted word = true ↔ accepts word := by
  cases word <;> simp [decideAccepted, accepts]
"""
    report = "decideAccepted" if reflect else "payload"
    return source + f"""end ReceiptProbe
def main : IO Unit := IO.println (ReceiptProbe.{report} false, ReceiptProbe.{report} true)
"""


def run_controls(temp, package, bin_dir, leanc):
    result = {}
    work = temp / "language"
    work.mkdir()
    source = work / "ReceiptProbe.lean"
    output = work / "ReceiptProbe.c"
    executable = work / ("result.exe" if os.name == "nt" else "result")
    env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"])
    for reflect in [False, True]:
        cases = []
        c_files = []
        for bit in [False, True]:
            source.write_text(control_source(bit, reflect), encoding="utf8", newline="\n")
            ran(["lean", "-j1", "-R", str(work), "-c", str(output), str(source)], package)
            c_files.append(output.read_bytes())
            ran([str(leanc), str(output), "-o", str(executable)], work)
            answer = ran([str(executable)], work, env).decode().strip()
            expected = "(true, false)" if reflect and not bit else "(false, true)"
            require(answer == expected, "native control " + answer)
            cases.append({"accepted_bit": bit, "source_sha256": digest(source.read_bytes()),
                          "emitted_sha256": digest(c_files[-1]), "native_stdout": answer})
        require((c_files[0] == c_files[1]) == (not reflect), "control collision")
        result["reflected_decision" if reflect else "payload_only"] = cases
    return result


def replay(root, graph, rows):
    archive = json.loads((root / graph["quantum_package_evidence"]).read_bytes())
    package = Path(rows[PACKAGE + "lean-toolchain"]["location"]).parent
    cache = package / ".lake/build/lib/lean"
    version = ran(["lean", "--version"], package).decode().strip()
    require(version == archive["lean_version"], "Lean toolchain mismatch")
    bin_dir = Path(ran(["lean", "--print-prefix"], package).decode().strip()) / "bin"
    leanc = bin_dir / ("leanc.exe" if os.name == "nt" else "leanc")
    env = dict(os.environ, LEAN_PATH=str(cache), LEAN_NUM_THREADS="1")
    stems = symbol_stems(archive, package, cache)
    with tempfile.TemporaryDirectory(prefix="omega-c-emission-") as tmp:
        work = Path(tmp)
        modules = {}
        for mod in EXAMPLES:
            modules[mod] = inspect_module(mod, work, env, package, leanc, rows, archive, stems)
            print(f"{mod}: {modules[mod]['function_definitions']} function bodies", flush=True)
        controls = run_controls(work, package, bin_dir, leanc)
        runner = work / ("reports.exe" if os.name == "nt" else "reports")
        ran(["rustc", "--edition=2021", str(root / RUST), "-o", str(runner)], work)
        finite = json.loads(ran([str(runner)], work))
        require(finite == {"inputs_through": 6, "masks_checked": 127, "reports_checked": 1093,
                           "largest_indistinguishable_family": 64}, "Rust observation counts")
    return {
        "lean": version, "clang": ran([str(leanc), "--version"], package).decode().splitlines()[0],
        "rust": ran(["rustc", "--version"], package).decode().strip(),
        "modules": modules, "controls": controls, "finite": finite,
    }


def validate(root, graph, sources):
    rows = {row["path"]: row for row in sources}
    record = json.loads((root / RECORD).read_bytes())
    require(graph["compiler_readout"] == RECORD and record["inputs"] == inputs(root, graph, rows), "compiler inputs")
    native = record["native"]
    require(native["modules"].keys() == EXAMPLES.keys(), "compiler coverage")
    for mod, item in native["modules"].items():
        row = rows[paths(mod)[2]]
        require(item["emitted_sha256"] == row["sha256"] and item["emitted_bytes"] == row["size_bytes"]
                and row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, item["lines"]]]
                and NOTE in row["review_notes"] and row.get("format_review_record") == RECORD, mod)
    archive = json.loads((root / graph["quantum_package_evidence"]).read_bytes())
    for mod, item in native["modules"].items():
        source = source_bytes(rows[paths(mod)[2]]).decode("utf8")
        names = sorted(match[2] for match in C_FUNCTION.finditer("\n".join(source.splitlines())))
        declared = archive["modules"]["FromU0ToComputation." + mod]["axioms_by_declaration"]
        require(
            item["function_definitions"] == len(names)
            and item["defined_names_sha256"] == digest("\n".join(names).encode("utf8"))
            and set(item["named_operations"]) == set(EXAMPLES[mod])
            and set(item["named_operations"].values()) <= set(names)
            and item["audited_public_theorems"] == len(declared),
            mod + " recorded function comparison",
        )
    require(native["lean"] == record["inputs"]["lean_version"] and native["finite"] ==
            {"inputs_through": 6, "masks_checked": 127, "reports_checked": 1093, "largest_indistinguishable_family": 64},
            "finite-language control")
    for reflect, key in [(False, "payload_only"), (True, "reflected_decision")]:
        cases = native["controls"][key]
        require([case["accepted_bit"] for case in cases] == [False, True], key)
        for bit, case in zip([False, True], cases):
            expected = "(true, false)" if reflect and not bit else "(false, true)"
            require(case["source_sha256"] == digest(control_source(bit, reflect).encode("utf8"))
                    and case["native_stdout"] == expected, key)
        require((cases[0]["emitted_sha256"] == cases[1]["emitted_sha256"]) == (not reflect), key)
    for node_id, modules in ROUTES.items():
        node = next(n for n in graph["nodes"] if n["id"] == node_id)
        evidence = node["supplemental_evidence"]["compiler_readout"]
        ids = {rows[paths(mod)[2]]["id"] for mod in modules}
        require(set(evidence["source_refs"]) == ids and evidence["receipt"] == RECORD
                and evidence["review_note"] == NOTE and evidence["authority_effect"] == "None", node_id)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    entries = (json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines())
    rows = {row["path"]: row for row in entries}
    binding = inputs(ROOT, graph, rows)
    out = {"inputs": binding, "native": replay(ROOT, graph, rows)}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(out, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        saved = json.loads((ROOT / RECORD).read_bytes())
        require(out["inputs"] == saved["inputs"] and out["native"] == saved["native"], "native emission differs")


if __name__ == "__main__":
    main()
