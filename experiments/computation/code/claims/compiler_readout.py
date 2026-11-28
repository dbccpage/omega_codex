"""Domain checks for compiler readout."""
from custody import digest
from custody import require
from custody import source_bytes
from pathlib import Path
from support.lean_package import PACKAGE
import json
import re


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
