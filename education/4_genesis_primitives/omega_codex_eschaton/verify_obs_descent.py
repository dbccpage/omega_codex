"""Replay a narrow Eschaton target and verify its compiler and source evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TARGETS = {
    "bridge": ("EschatonObsDescent", "ObsDescentBridge", "obs_descent_bridge.json"),
    "native": ("EschatonObservation", "Observation", "observation.json"),
    "compat": ("EschatonObservationCompat", "ObservationCompat", "observation_compat.json"),
    "factors": ("EschatonFactorDomains", "FactorDomains", "factor_domains.json"),
    "factors-compat": ("EschatonFactorDomainsCompat", "FactorDomainsCompat", "factor_domains_compat.json"),
    "pairs": ("EschatonObserverPairs", "ObserverPairs", "observer_pairs.json"),
    "pairs-compat": ("EschatonObserverPairsCompat", "ObserverPairsCompat", "observer_pairs_compat.json"),
    "compression": ("EschatonRelativeCompression", "RelativeCompression", "relative_compression.json"),
    "compression-compat": ("EschatonRelativeCompressionCompat", "RelativeCompressionCompat", "relative_compression_compat.json"),
    "witness": ("EschatonPrimitiveWitness", "PrimitiveWitness", "primitive_witness.json"),
    "witness-compat": ("EschatonPrimitiveWitnessCompat", "PrimitiveWitnessCompat", "primitive_witness_compat.json"),
    "occurrence": ("EschatonPointedOccurrence", "PointedOccurrence", "pointed_occurrence.json"),
    "occurrence-compat": ("EschatonPointedOccurrenceCompat", "PointedOccurrenceCompat", "pointed_occurrence_compat.json"),
    "collision": ("EschatonReportCollision", "ReportCollision", "report_collision.json"),
    "collision-compat": ("EschatonReportCollisionCompat", "ReportCollisionCompat", "report_collision_compat.json"),
    "stage": ("EschatonStageRefinement", "StageRefinement", "stage_refinement.json"),
    "stage-compat": ("EschatonStageRefinementCompat", "StageRefinementCompat", "stage_refinement_compat.json"),
    "three-point": ("EschatonThreePointMapInvalidation", "ThreePointMapInvalidation", "three_point_map_invalidation.json"),
    "continuation": ("EschatonClosureContinuation", "ClosureContinuation", "closure_continuation.json"),
    "fidelity": ("EschatonNetworkFidelity", "NetworkFidelity", "network_fidelity.json"),
    "supply": ("EschatonSupplyAndDemand", "SupplyAndDemand", "supply_and_demand.json"),
    "prices": ("EschatonResponsePrices", "ResponsePrices", "response_prices.json"),
    "capacity": ("EschatonWindowCapacity", "WindowCapacity", "window_capacity.json"),
    "passage": ("EschatonPassageAttachment", "PassageAttachment", "passage_attachment.json"),
    "boundary": ("EschatonBoundaryWeights", "BoundaryWeights", "boundary_weights.json"),
    "interpreters": ("EschatonInterpreterLimits", "InterpreterLimits", "interpreter_limits.json"),
    "f-classes": ("EschatonReadingFClasses", "ReadingFClasses", "reading_f_classes.json"),
    "succession": ("EschatonSuccessionDuration", "SuccessionDuration", "succession_duration.json"),
    "transport": ("EschatonTransportObstruction", "TransportObstruction", "transport_obstruction.json"),
}
INTERPRETER_MODULES = ("InterpreterBoundary", "LocalStrategy", "G1Class")
BOUNDARY_MODULES = ("LadderGeneral", "BoundaryCancellation", "RenamingStructure", "WeightProfile")
WINDOW_MODULES = ("Quot", "Pigeonhole", "CapacityBound", "ObserverInventory")
SUPPLY_DEPENDENCIES = {
    "EschatonFrozenMention": ("Derivation.Mention", "lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/N19L57G1/Lean4"),
    "EschatonFrozenTraceAlgebra": ("Derivation.TraceAlgebra", "lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/N19L57G1/Lean4"),
    "EschatonResearchLocalReuse": ("LocalReuse", "atlas/eschaton/sources/f7bc4af9/research/local_reuse/lean"),
    "EschatonResearchIgnition": ("Ignition", "atlas/eschaton/sources/f7bc4af9/research/ignition/lean"),
    "EschatonResearchStepping": ("AutonomousStepping", "atlas/eschaton/sources/f7bc4af9/research/g015_autonomous_stepping/lean"),
}
NATIVE_SOURCES = {
    "lean4/OmegaCodexEschaton/Observation.lean",
    "lean4/ZeroEquivalence.lean",
    "lean4/PrimitiveDifference.lean",
}


def check(*cmd):
    return subprocess.run(cmd, cwd=ROOT, check=True, encoding="utf-8",
                          capture_output=True).stdout


def collect(mode):
    target, leaf, _ = TARGETS[mode]
    module = "OmegaCodexEschaton." + leaf
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    libs = {lib["name"]: lib for lib in config["lean_lib"]}
    core = Path(check("lake", "env", "lean", "--print-prefix").strip()).resolve() / "src" / "lean"
    proof = Path(libs[target]["srcDir"]) / (module.replace(".", "/") + ".lean")
    if libs[target]["roots"] != [module]:
        raise ValueError(f"{target} must have {module} as its sole root")
    pin = (ROOT / "lean-toolchain").read_text().strip()
    version = check("lake", "env", "lean", "--version").strip()
    if pin != "leanprover/lean4:v4.33.0" or not version.startswith("Lean (version 4.33.0,"):
        raise ValueError(f"Unexpected toolchain: {pin} / {version}")
    check("lake", "build", target)
    output = check("lake", "env", "lean", proof.as_posix())
    namespace = module + "."
    prefixes = ("DiffInterface.ClosureStep.", "DiffInterface.ThreePoint.") if mode == "three-point" else (namespace,)
    pattern = r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
    audit = {name: [dep.strip() for dep in deps.split(",")] if deps else []
             for name, deps in re.findall(pattern, output, re.M) if name.startswith(prefixes)}
    sources = {}
    def visit(path):
        key = path.as_posix()
        if key in sources:
            return
        data = (ROOT / path).read_bytes().replace(b"\r\n", b"\n")
        sources[key] = hashlib.sha256(data).hexdigest()
        for line in check("lake", "env", "lean", "--src-deps", key).splitlines():
            child = Path(line).resolve()
            if child.is_relative_to(core):
                continue
            visit(child.relative_to(ROOT))
    visit(proof)
    if mode == "native" and set(sources) != NATIVE_SOURCES:
        raise ValueError(f"Unexpected native source closure: {sorted(sources)}")
    if mode in ("factors", "pairs", "compression", "witness", "occurrence", "collision", "stage") and any("/Derivation/" in path or "/DerivationSources/" in path for path in sources):
        raise ValueError("The maintained target imports recovered sources")
    source = (ROOT / proof).read_text(encoding="utf-8")
    names = re.findall(r"^(?:abbrev|def|structure|theorem) (\w+)", source, re.M)
    if mode == "native":
        names.extend("Observer." + field for field in
                     ("mk", "delta", "Zero", "zero_refl", "zero_symm", "zero_trans"))
    if mode == "passage":
        names.extend(("PassageTrace", "PassageTrace.idle", "PassageTrace.respond", "PassageTrace.attach"))
    if mode == "stage":
        names.extend("Stage." + field for field in ("mk", "live", "retained", "guarded", "obs"))
    expected = {namespace + name for name in names}
    if mode == "three-point":
        expected = set()
        for group in ("ClosureStep", "ThreePoint"):
            block = source.split("namespace " + group + "\n", 1)[1].split("end " + group, 1)[0]
            public = re.findall(r"^(?:def|theorem) (\w+)", block, re.M)
            expected.update("DiffInterface." + group + "." + name for name in public)
    if set(audit) != expected or not expected:
        raise ValueError("Incomplete compiler dependency report")
    allowed = {"Quot.sound", "propext"} if mode in ("factors", "factors-compat", "pairs", "pairs-compat", "compression", "witness", "witness-compat", "occurrence", "occurrence-compat", "collision", "collision-compat", "compression-compat", "stage", "stage-compat", "three-point", "continuation", "fidelity", "supply", "prices", "capacity", "passage", "boundary", "interpreters", "f-classes", "succession", "transport") else {"Quot.sound"}
    for name, deps in audit.items():
        permitted = allowed
        if mode == "factors" and name == namespace + "image_factor_iff":
            permitted = allowed | {"Classical.choice"}
        if set(deps) - permitted:
            raise ValueError(f"Unexpected proof dependencies for {name}: {deps}")
    return {"target": target, "lean_toolchain": pin, "commands": [
        ["lake", "build", target], ["lake", "env", "lean", proof.as_posix()]],
        "exit_codes": [0, 0], "sources_sha256_lf": sources,
        "lakefile_sha256_lf": hashlib.sha256((ROOT / "lakefile.toml").read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
        "compiler_output": output.strip().splitlines(), "axioms": audit}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write fresh compiler evidence")
    parser.add_argument("--target", choices=TARGETS, default="bridge")
    args = parser.parse_args()
    target, _, filename = TARGETS[args.target]
    receipt = HERE / "verification" / filename
    evidence = collect(args.target)
    if args.record:
        if args.target == "bridge" and receipt.exists():
            raise SystemExit("The S1.1 bridge receipt is historical. Omit --record to replay it.")
        receipt.write_text(json.dumps(evidence, indent=2, ensure_ascii=False) + "\n",
                           encoding="utf-8", newline="\n")
    else:
        recorded = json.loads(receipt.read_text(encoding="utf-8"))
        if evidence["lakefile_sha256_lf"] != recorded["lakefile_sha256_lf"]:
            # An older receipt binds a byte-exact prefix. Only an ordered suffix
            # of separately registered Eschaton leaf libraries may follow it.
            lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
            registrations = []
            for name, leaf, _ in TARGETS.values():
                if name == "EschatonRelativeCompression":
                    registrations.append(("EschatonSignatureOwner", "Reasoning.ObserverResolution"))
                if name == "EschatonPointedOccurrence":
                    registrations.append(("EschatonLocalPorts", "WitnessedDifference.EdgeWithoutNodes"))
                if name == "EschatonReportCollisionCompat":
                    registrations.append(("EschatonFrozenSeparationCapacity", "Derivation.SeparationCapacity"))
                if name == "EschatonNetworkFidelity":
                    registrations.extend((
                        ("EschatonFrozenNoOutsideFidelity", "Derivation.NoOutsideFidelity"),
                        ("EschatonFrozenFidelityGenerator", "Derivation.EndogenousFidelityGenerator"),
                    ))
                if name == "EschatonSupplyAndDemand":
                    registrations.extend((lib, info[0]) for lib, info in SUPPLY_DEPENDENCIES.items())
                if name == "EschatonResponsePrices":
                    registrations.append(("EschatonFrozenMinimalityF", "Derivation.MinimalityF"))
                if name == "EschatonWindowCapacity":
                    registrations.extend(("EschatonFrozen" + m, "Derivation." + m) for m in WINDOW_MODULES)
                if name == "EschatonPassageAttachment":
                    registrations.append(("EschatonFrozenHorizon", "Derivation.Horizon"))
                if name == "EschatonBoundaryWeights":
                    registrations.extend(("EschatonFrozen" + m, "Derivation." + m) for m in BOUNDARY_MODULES)
                if name == "EschatonInterpreterLimits":
                    registrations.extend(("EschatonFrozen" + m, "Derivation." + m) for m in INTERPRETER_MODULES)
                if name == "EschatonReadingFClasses":
                    registrations.append(("EschatonResearchFClass", "FClassDistinctness"))
                registrations.append((name, "OmegaCodexEschaton." + leaf))
            for i, (name, _) in enumerate(registrations):
                before, marker, rest = lakefile.partition(f'\n[[lean_lib]]\nname = "{name}"')
                if marker and hashlib.sha256(before.encode()).hexdigest() == recorded["lakefile_sha256_lf"]:
                    suffix = tomllib.loads(marker + rest)
                    expected = []
                    for lib, root in registrations[i:]:
                        source_dir = "lean4"
                        if lib in tuple("EschatonFrozen" + m for m in WINDOW_MODULES + BOUNDARY_MODULES + INTERPRETER_MODULES) + (
                                   "EschatonFrozenSeparationCapacity", "EschatonFrozenNoOutsideFidelity",
                                   "EschatonFrozenFidelityGenerator", "EschatonFrozenMinimalityF", "EschatonFrozenHorizon"):
                            source_dir = "lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/N19L57G1/Lean4"
                        if lib == "EschatonResearchFClass":
                            source_dir = "atlas/eschaton/sources/f7bc4af9/research/f_class_distinctness/lean"
                        if lib in SUPPLY_DEPENDENCIES:
                            source_dir = SUPPLY_DEPENDENCIES[lib][1]
                        expected.append({"name": lib, "srcDir": source_dir, "roots": [root]})
                    if suffix == {"lean_lib": expected}:
                        break
            else:
                raise SystemExit("Historical Lake configuration differs")
            recorded = dict(recorded, lakefile_sha256_lf=evidence["lakefile_sha256_lf"])
        if evidence != recorded:
            raise SystemExit("Compiler or source evidence differs from the recorded slice")
    print(f"{target}: {len(evidence['axioms'])} declarations, {len(evidence['sources_sha256_lf'])} source files")
