"""Check the flat Cosmos Lean package and report repeated source passages."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import tomllib
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from urllib.parse import unquote

PACKAGE = Path(__file__).resolve().parents[1] / "lean"
IMPORT = re.compile(r"^\s*(?:(?:public|private|protected|meta|all)\s+)*import\s+(.+)$")
STAMP = re.compile(r"^(?:import |namespace |section$|end(?: |$)|open |#)")
WINDOW = 8
CHECKPOINT_IMPORT_MOVES = {
    "WitnessedDifference.F2.DyadicSchedules": "WitnessedDifference.DyadicSchedules",
}


def lean_source(module: str) -> str:
    return module.replace(".", "/") + ".lean"


CHECKPOINT_SOURCE_MOVES = {lean_source(old): lean_source(new) for old, new in CHECKPOINT_IMPORT_MOVES.items()}
CHECKPOINT_FORWARDER_MOVES = {"ImportAliases/" + path: "Compatibility/" + path for path in CHECKPOINT_SOURCE_MOVES}
# These five receipt paths keep their recorded names. The placement moved the bytes.
LEAN4_CHECKPOINT_HOMES = {
    "lean4/OmegaCodex/Core.lean": "fm/lean/OmegaCodex/Core.lean",
    "lean4/OmegaCodex/HistogramDescent.lean": "fm/lean/OmegaCodex/HistogramDescent.lean",
    "lean4/OmegaCodexEschaton/Observation.lean": "fm/lean/OmegaCodexEschaton/Observation.lean",
    "lean4/OmegaCodexEschaton/PrimitiveWitness.lean": "fm/lean/OmegaCodexEschaton/PrimitiveWitness.lean",
    "lean4/Tfqm/LggrFiniteResults.lean": "fm/lean/Math/Tfqm/LggrFiniteResults.lean",
}
LEAN4_CHECKPOINT_REVERSE = {dest: source for source, dest in LEAN4_CHECKPOINT_HOMES.items()}


def checkout_path(recorded: str) -> str:
    """Return the placed file for a receipt path that still names lean4/."""
    return LEAN4_CHECKPOINT_HOMES.get(recorded, recorded)
QUANTUM_SOURCE_ROOT = "Sciences/Physics/Quantum"
# Source root, former flat modules, and the dependency that keeps them in SpineReferences.
CHECKPOINT_FLAT_LIBRARIES = {
    "QuantumPhysics": (QUANTUM_SOURCE_ROOT, ("GleasonRationalPlane",), "+GleasonRationalPlane"),
    "GleasonSpheres": ("Math/QuantumInfo", ("GleasonComplexSphere", "GleasonRealSphere"), "GleasonSpheres"),
    "GleasonContinuum": (QUANTUM_SOURCE_ROOT, ("GleasonContinuumDevelopment", "GleasonContinuumShadow"), "GleasonContinuum"),
}
CHECKPOINT_FLAT_HOMES = {
    lean_source(name): f"{source_root}/{lean_source(name)}"
    for source_root, names, _ in CHECKPOINT_FLAT_LIBRARIES.values() for name in names
}
# Loose fm/lean copies whose subject-named Math files already hold the same text.
# The pre-quantum spine listed these flat stems. Restoring that spine puts the lines back.
FLAT_MATH_DUPLICATE_ANCHORS = (
    ("Coefficients", "CoherentPresentation2Groupoid"),
    ("CoherentFilters", "CoherentPresentation2Groupoid"),
    ("ComplexCovectorWedge", "ComplexDimensionAndRungSymmetry"),
    ("CorrelatedSampling", "CountTransport"),
    ("DustCover", "DyadicCircleCharacters"),
    ("EntangledGamesBasic", "EntropyDefs"),
    ("EuclideanPlaneCoordinates", "ExternalWitness"),
    ("FiniteProbability", "FiniteProcessComposition"),
    ("Functor", "FundamentalCalculus"),
    ("HilbertSchmidt", "HilbertSum"),
    ("IncreasingMeasureLimit", "Inertia"),
    ("IntegralLineAbsoluteContinuity", "InterleavedCollarCost"),
    ("LeftExactHomology", "LevelFlowCoordinate"),
    ("LengthArea", "LevelFlowCoordinate"),
    ("LineLIntegralAbsoluteContinuity", "LipschitzArclengthBounds"),
    ("LinearReflection", "LipschitzArclengthBounds"),
    ("MeasurementTransport", "Mention"),
    ("Model", "MomentLawBounds"),
    ("NormalizedArgumentBasic", "Observation"),
    ("Purification", "QuadraticCancellationEq"),
    ("RelativeEntropy", "ReportClosure"),
    ("Resolvent", "ResponsePrices"),
    ("SamplingStrategy", "ScalarQuotientDescent"),
    ("SingularBasic", "SingularPresheaf"),
    ("SpectralBins", "SphereChartLipschitz"),
    ("SpectralEntropy", "SphereChartLipschitz"),
)
FLAT_MATH_DUPLICATE_ROOTS = tuple(name for name, _anchor in FLAT_MATH_DUPLICATE_ANCHORS)
MATH_DUPLICATE_HOME_ROOTS = (
    "AlgebraicTopology.Cohomology.Singular.Coefficients",
    "Probability.EntangledGames.CoherentFilters",
    "Analysis.CircleDomains.Sobolev.ComplexCovectorWedge",
    "Probability.EntangledGames.CorrelatedSampling",
    "Analysis.CircleDomains.Selection.DustCover",
    "Probability.EntangledGames.Basic",
    "Analysis.CircleDomains.Topology.EuclideanPlaneCoordinates",
    "Probability.EntangledGames.FiniteProbability",
    "AlgebraicTopology.Cohomology.Singular.Functor",
    "Probability.EntangledGames.HilbertSchmidt",
    "Analysis.CircleDomains.Probability.IncreasingMeasureLimit",
    "Analysis.CircleDomains.Sobolev.IntegralLineAbsoluteContinuity",
    "AlgebraicTopology.Cohomology.Singular.LeftExactHomology",
    "Analysis.CircleDomains.LengthArea",
    "Analysis.CircleDomains.Sobolev.LineLIntegralAbsoluteContinuity",
    "AlgebraicGeometry.AbelianModuli.ReferenceFamily.LinearReflection",
    "Probability.EntangledGames.MeasurementTransport",
    "Probability.EntangledGames.Model",
    "Analysis.CircleDomains.Modulus.NormalizedArgumentBasic",
    "Probability.EntangledGames.Purification",
    "Probability.EntangledGames.RelativeEntropy",
    "Probability.EntangledGames.Resolvent",
    "Probability.EntangledGames.SamplingStrategy",
    "AlgebraicTopology.Cohomology.Singular.Basic",
    "Probability.EntangledGames.SpectralBins",
    "Probability.EntangledGames.SpectralEntropy",
)
MATH_DUPLICATE_HOMES_BLOCK = (
    b'\n[[lean_lib]]\n'
    b'name = "MathDuplicateHomes"\n'
    b'srcDir = "Math"\n'
    b'roots = ' + json.dumps(list(MATH_DUPLICATE_HOME_ROOTS)).encode() + b'\n'
)
MATH_BODY_NOTICES = frozenset({
    "-- Omega Codex changed the local Lean import names in this file for its flat module layout.",
    "-- Omega Codex shares the closed-component theorem with FinitelySuslinian and Nonseparation.",
    "-- Omega Codex reuses the closed-component theorem from ComponentTopology.",
    "-- Omega Codex flattened the local imports and replaced the import-only Sobolev relay with Mathlib.",
    "-- Omega Codex shares the adjoint-continuity proof between the two local ContinuousStar instances.",
})


def without_comments(source: str) -> str:
    """Keep quoted strings and line breaks, including inside nested block comments."""
    pattern = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.DOTALL)
    result = list(source)
    index = 0
    depth = 0
    while index < len(source):
        if depth:
            if source.startswith("/-", index) or source.startswith("-/", index):
                depth += 1 if source.startswith("/-", index) else -1
                result[index:index + 2] = "  "
                index += 2
            else:
                if source[index] != "\n":
                    result[index] = " "
                index += 1
        else:
            token = pattern.search(source, index)
            if not token:
                break
            if token[0] == "/-":
                result[token.start():token.end()] = "  "
                depth = 1
            elif token[0].startswith("--"):
                result[token.start():token.end()] = " " * len(token[0])
            index = token.end()
    return "".join(result)


def repeated_blocks(lines: dict[str, list[tuple[str, int]]]) -> dict:
    occurrences = defaultdict(list)
    for name, rows in lines.items():
        for i in range(len(rows) - WINDOW + 1):
            key = tuple(text for text, _ in rows[i:i + WINDOW])
            occurrences[key].append((name, i))
    matches = {"within_file": [], "between_files": []}
    for positions in occurrences.values():
        if len(positions) < 2 or len(positions) > 24:
            continue
        for (first, i), (second, j) in combinations(positions, 2):
            same = first == second
            a, b = lines[first], lines[second]
            if same and j - i < WINDOW:
                continue
            if i and j and a[i - 1][0] == b[j - 1][0]:
                continue
            n = WINDOW
            while (i + n < len(a) and j + n < len(b) and (not same or n < j - i)
                   and a[i + n][0] == b[j + n][0]):
                n += 1
            matches["within_file" if same else "between_files"].append(
                {"lines": n, "first": [first, a[i][1]], "second": [second, b[j][1]]}
            )
    return {k: sorted(v, key=lambda r: (-r["lines"], r["first"], r["second"]))
            for k, v in matches.items()}


def current_checkpoint_path(recorded: str) -> str:
    """Resolve source roots recorded by earlier FM checkpoint layouts."""
    if recorded in LEAN4_CHECKPOINT_HOMES:
        return LEAN4_CHECKPOINT_HOMES[recorded]
    prefix = "fm/lean/" if recorded.startswith("fm/lean/") else ""
    relative = recorded.removeprefix(prefix)
    if relative in CHECKPOINT_SOURCE_MOVES:
        return prefix + CHECKPOINT_SOURCE_MOVES[relative]
    if relative in CHECKPOINT_FORWARDER_MOVES:
        return prefix + CHECKPOINT_FORWARDER_MOVES[relative]
    if relative in CHECKPOINT_FLAT_HOMES:
        return prefix + CHECKPOINT_FLAT_HOMES[relative]
    for old, new in (("math/", "Math/"), ("LegacyImports/", "U1/")):
        if relative.startswith(old):
            return prefix + new + relative.removeprefix(old)
    return recorded


def module_name(file: str) -> str:
    """Lean module name relative to its registered checkpoint source root."""
    relative = current_checkpoint_path(file)
    if relative in CHECKPOINT_FLAT_HOMES.values():
        return Path(relative).stem
    for source_root in ("Math/", "U1/", QUANTUM_SOURCE_ROOT + "/"):
        relative = relative.removeprefix(source_root)
    return ".".join(Path(relative).with_suffix("").parts)


def normalized_math_body_sha256(data: bytes) -> str:
    """Hash the source after the leading blank lines, adaptation notices, and imports."""
    text = data.replace(b"\r\n", b"\n").replace(b"\r", b"\n").decode("utf-8")
    lines = text.split("\n")
    index = 0
    while index < len(lines):
        line = lines[index]
        if line.strip() == "" or line in MATH_BODY_NOTICES or IMPORT.match(line):
            index += 1
            continue
        break
    return hashlib.sha256("\n".join(lines[index:]).encode()).hexdigest()


def checkpoint_import_sets(text: str, modules: dict[str, str], shared: dict[str, list[str]]) -> tuple[list[str], list[str]]:
    """Classify one source the way the checkpoint audit records local and host imports."""
    local, host = set(), set()
    for raw in without_comments(text).splitlines():
        match = IMPORT.match(raw)
        if not match:
            continue
        for term in match[1].split():
            if term in {"all", "private", "public", "meta"}:
                continue
            if term in shared:
                local.update(modules[name] for name in shared[term])
            elif term in modules:
                local.add(modules[term])
            else:
                host.add(term)
    return sorted(local), sorted(host)


def lake_sources(package: Path, libs: list[dict]) -> dict[str, Path]:
    owners = {}
    for lib in libs:
        directory = package / lib.get("srcDir", ".")
        for name in lib.get("roots", [lib["name"]]):
            if name in owners:
                raise ValueError(f"Multiple Lake registrations for {name}")
            owners[name] = (directory / Path(*name.split("."))).with_suffix(".lean")
    return owners


def lake_glob_matches(glob: str, module: str) -> bool:
    """Lake 4.33 Glob.ofString? reads the wildcard immediately after the name."""
    wildcard = re.search(r"\.([*+])", glob)
    if wildcard is None:
        return module == glob
    prefix = glob[:wildcard.start()]
    return module.startswith(prefix + ".") or (wildcard[1] == "*" and module == prefix)


def lake_builds_module(lib: dict, module: str) -> bool:
    """LeanLibConfig.isBuildableModule on the public dotted module names."""
    roots = lib.get("roots", [lib["name"]])
    ancestors = [root for root in roots if module == root or module.startswith(root + ".")]
    if "globs" not in lib:
        return bool(ancestors)  # Lake defaults to an exact glob for each root.
    globs = lib["globs"]
    if isinstance(globs, str):
        globs = [globs]
    candidates = {module, *ancestors}
    return any(lake_glob_matches(glob, name) for glob in globs for name in candidates)


def registered_repo_relative(source: Path, repository: Path) -> str:
    """Path of a Lake root relative to the repo, in the spelling the lakefile registered.

    Windows resolve() rewrites a directory to the casing stored on disk, so a
    root registered as U1 is reported as u1. The receipt records the registered
    spelling. The resolved file is still the one that must exist.
    """
    resolved = source.resolve(strict=True)
    repo = repository.resolve()
    fallback = resolved.relative_to(repo).as_posix()
    constructed = source if source.is_absolute() else source.absolute()
    if (len(constructed.parts) != len(resolved.parts)
            or any(left.casefold() != right.casefold() for left, right in zip(constructed.parts, resolved.parts))):
        return fallback
    prefix = len(repo.parts)
    if prefix >= len(constructed.parts):
        return fallback
    if any(left.casefold() != right.casefold() for left, right in zip(constructed.parts[:prefix], repo.parts)):
        return fallback
    return "/".join(constructed.parts[prefix:])


def scoped_sources(package: Path, targets: list[str]) -> set[str]:
    """Follow the selected libraries and their actual imports through every local source root."""
    repository = package.parents[1].resolve()
    config = tomllib.loads((package / "lakefile.toml").read_text())
    libs = config["lean_lib"]
    external = {"Init", "Lean", "Std"}
    if any(dependency["name"] == "mathlib" for dependency in config.get("require", [])):
        external.add("Mathlib")
    by_name = {lib["name"]: lib for lib in libs}
    owners = lake_sources(package, libs)
    pending = list(targets)
    visited = set()
    todo = []
    while pending:
        target = pending.pop()
        if target in visited:
            continue
        visited.add(target)
        if target.startswith("+"):
            todo.append(owners[target[1:]])
        else:
            lib = by_name[target]
            todo.extend(owners[name] for name in lib.get("roots", [target]))
            pending.extend(lib.get("needs", []))
    paths = set()
    while todo:
        source = todo.pop()
        rel = registered_repo_relative(source, repository)
        if rel in paths:
            continue
        paths.add(rel)
        for line in without_comments(source.resolve(strict=True).read_text(encoding="utf-8-sig")).splitlines():
            if match := IMPORT.match(line):
                for dep in match[1].split():
                    if dep in owners:
                        todo.append(owners[dep])
                    elif dep.split(".")[0] not in external:
                        raise ValueError(f"Unregistered scoped import {dep} in {rel}")
    return paths


def check_lake_roots(package: Path, manifest: dict) -> None:
    with (package / "lakefile.toml").open("rb") as stream:
        lake = tomllib.load(stream)
    roots = manifest["roots"]
    replays = roots["bridge_replays"]
    cited = {name for bridge in manifest["bridges"].values() for name in bridge["replay_files"]}
    if len(replays) != 6 or len(set(replays)) != 6 or set(replays) != cited:
        raise ValueError("Expected six distinct bridge replays matching the bridge records")
    required = {"CosmosCheckpoint": [roots["checkpoint"]], "SpineReplays": replays}
    u1_targets = {"U1Foundations", "U1ContactChecks"}
    u1_files = {"U1/" + name + ".lean" for lib in lake["lean_lib"] if lib["name"] in u1_targets
                and lib.get("srcDir") == "U1" for name in lib.get("roots", [lib["name"]])}
    if u1_files != set(roots["u1"]) or not u1_targets.issubset(lake["defaultTargets"]):
        raise ValueError("U1 package roots differ from the registered sources")
    aliases = manifest["u1_import_aliases"]
    owners = lake_sources(package, lake["lean_lib"])
    for name in ("PrimDiff", "PrimitiveCore", "DerivationBasic", "DiffInterface"):
        if owners.get(name) != package / "U1" / (name + ".lean"):
            raise ValueError(f"U1 foundation registered outside U1: {name}")
    for old, new in aliases.items():
        if (owners.get(old) != package / "U1" / (old + ".lean")
                or "U1/" + new + ".lean" not in u1_files):
            raise ValueError(f"Invalid U1 import alias: {old} -> {new}")
    required["GenesisFoundations"] = [name for name in aliases if name != "GenesisPrototype"]
    required["GenesisPrototype"] = ["GenesisPrototype"]
    required["LegacyU1Imports"] = []
    for lib in lake["lean_lib"]:
        if lib["name"] in u1_targets:
            required[lib["name"]] = lib.get("roots", [lib["name"]])
    for target, filenames in required.items():
        libs = [lib for lib in lake["lean_lib"] if lib["name"] == target]
        if len(libs) != 1 or target not in lake["defaultTargets"]:
            raise ValueError(f"Expected one default Lean library named {target}")
        lib = libs[0]
        facets = lib.get("defaultFacets", ["leanArts"])
        if isinstance(facets, str):
            facets = [facets]
        if target == "LegacyU1Imports":
            if (lib.get("roots") != [] or "extraDep" not in facets
                    or set(lib.get("needs", [])) != {"GenesisFoundations", "GenesisPrototype"}):
                raise ValueError("LegacyU1Imports must build both published libraries")
            continue
        if "leanArts" not in facets:
            raise ValueError(f"{target} defaultFacets must include leanArts")
        needed = {Path(name).stem for name in filenames}
        declared = set(lib.get("roots", [target]))
        missing = sorted(needed - declared)
        if missing:
            raise ValueError(f"Missing Lake roots in {target}: {', '.join(missing)}")
        # Explicit Lake globs override the default one-module glob for each root.
        # These modules have flat names, so only Name or Name.* includes Name.
        globs = lib.get("globs", list(declared))
        if isinstance(globs, str):
            globs = [globs]
        excluded = sorted(n for n in needed if n not in globs and f"{n}.*" not in globs)
        if excluded:
            raise ValueError(f"Lake globs in {target} omit: {', '.join(excluded)}")


def review_references(value, location="$", field=""):
    """Collect graph citations even when their contents are malformed."""
    if field == "reviewed_v1_incoming" and (not isinstance(value, dict) or "source" not in value):
        raise ValueError(f"Missing required review reference at {location}.source")
    citation_lists = {"prior_checks", "finite_controls", "component_evidence", "external_theorems"}
    if field in citation_lists or field == "review_evidence":
        if field == "review_evidence" and isinstance(value, str):
            yield location, value
        elif isinstance(value, list):
            for i, ref in enumerate(value):
                yield f"{location}[{i}]", ref
        else:
            raise ValueError(f"Malformed citation field at {location}")
    elif isinstance(value, dict):
        for key, item in value.items():
            path = f"{location}.{key}"
            if field == "reviewed_v1_incoming" and key == "source":
                yield path, item
            else:
                yield from review_references(item, path, key)
    elif isinstance(value, list):
        for i, item in enumerate(value):
            yield from review_references(item, f"{location}[{i}]")
    elif isinstance(value, str) and ".json#" in value:
        yield location, value


def check_review_inputs(directory: Path, graph: dict) -> int:
    documents = {}
    for name, record in graph["review_inputs"].items():
        if Path(name).name != name:
            raise ValueError(f"Expected a sibling review input: {name}")
        raw = (directory / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != record["sha256"]:
            raise ValueError(f"Review input hash mismatch: {name}")
        documents[name] = json.loads(raw)

    for name, digest in documents["bridge_reconciliation.json"]["input_files_sha256"].items():
        if digest != graph["review_inputs"][name]["sha256"]:
            raise ValueError(f"Reconciliation pin differs from graph: {name}")

    count = 0
    for location, reference in review_references(graph):
        if not isinstance(reference, str) or "#" not in reference:
            raise ValueError(f"Malformed review reference at {location}: {reference!r}")
        name, _, fragment = reference.partition("#")
        pointer = unquote(fragment)
        try:
            current = documents[name]
            if pointer and not pointer.startswith("/"):
                raise ValueError("expected a JSON pointer")
            for part in pointer.split("/")[1:]:
                if re.search(r"~(?![01])", part):
                    raise ValueError("invalid pointer escape")
                key = part.replace("~1", "/").replace("~0", "~")
                if isinstance(current, dict):
                    current = current[key]
                elif isinstance(current, list) and re.fullmatch(r"0|[1-9][0-9]*", key):
                    current = current[int(key)]
                else:
                    raise ValueError("invalid pointer traversal")
        except (KeyError, IndexError, ValueError) as exc:
            raise ValueError(f"Unresolved review reference at {location}: {reference}") from exc
        count += 1
    return count



def check_source_walk(package: Path, manifest: dict) -> dict[str, list[str]]:
    """Validate the two directory walks and the four proofs shared with root Lake."""
    walk = manifest["source_walk"]
    sources = walk["sources"]
    roots = walk["roots"]
    prefixes = ("OmegaCodex.", "OmegaCodexEschaton.")
    if len(set(roots)) != len(roots) or set(roots) != {n for n in sources if n.startswith(prefixes)}:
        raise ValueError("Source-walk roots do not match their two package directories")
    lake = tomllib.loads((package / "lakefile.toml").read_text(encoding="utf-8"))
    shared = {n for n, row in sources.items() if row["disposition"] == "shared implementation"}
    lib, = [lib for lib in lake["lean_lib"] if lib["name"] == "SourceWalkShared"]
    if set(lib["roots"]) != shared or lib["srcDir"] != ".":
        raise ValueError("The shared-source Lake roots do not match the source walk")
    registered = lake_sources(package, lake["lean_lib"])
    result = {}
    for name, row in sources.items():
        file = row["file"]
        source = package / current_checkpoint_path(file)
        if registered.get(module_name(file)) != source or not source.is_file():
            raise ValueError(f"Unresolved flat module: {name} -> {file}")
        if not re.fullmatch(r"[a-f0-9]{64}", row["source_sha256"]):
            raise ValueError(f"Invalid upstream digest: {name}")
        if name not in shared:
            continue
        rel = "lean4/" + name.replace(".", "/") + ".lean"
        if row["path"] != rel:
            raise ValueError(f"Unexpected shared source path: {name}")
        raw = (package.parent.parent / LEAN4_CHECKPOINT_HOMES[rel]).read_bytes()
        if hashlib.sha256(raw).hexdigest() != row["source_sha256"]:
            raise ValueError(f"Shared source hash mismatch: {name}")
        if source.read_text(encoding="utf-8").strip() != "import " + name:
            raise ValueError(f"Shared wrapper must import precisely {name}")
        deps = []
        for line in without_comments(raw.decode("utf-8-sig")).splitlines():
            m = IMPORT.match(line)
            if m:
                deps.extend(m[1].split())
        if any(n not in registered or not registered[n].is_file() for n in deps):
            raise ValueError(f"Cannot resolve a shared module dependency: {name}")
        result[name] = deps
    return result


def verify_upstream(package: Path, manifest: dict) -> int:
    """Verify name, revision and bytes against the local Git object database."""
    import subprocess
    walk = manifest["source_walk"]
    git = ["git", "-C", str(package.parent.parent)]
    def read(*args: str) -> bytes:
        return subprocess.check_output([*git, *args])
    directories = ["lean4/OmegaCodex", "lean4/OmegaCodexEschaton"]
    paths = read("ls-tree", "-r", "--name-only", walk["revision"], "--", *directories).decode().splitlines()
    expected = {p for p in paths if p.endswith(".lean")}
    if expected != {walk["sources"][n]["path"] for n in walk["roots"]}:
        raise ValueError("Walk does not cover the pinned upstream directories")
    roots = set(walk["roots"])
    translations = {name: module_name(row["file"]) for name, row in walk["sources"].items()}
    translations.update(walk["root_import_mapping"])
    def imports(text: str) -> list[str]:
        return [dep for line in without_comments(text).splitlines()
                if (match := IMPORT.match(line)) for dep in match[1].split()]
    def body(text: str) -> list[str]:
        return [line for line in text.splitlines() if not IMPORT.match(line)]
    for name, row in [*walk["sources"].items(), ("README", walk["readme"])]:
        ref = row.get("revision", walk["revision"]) + ":" + row["path"]
        raw = read("show", ref)
        if hashlib.sha256(raw).hexdigest() != row["source_sha256"]:
            raise ValueError(f"Upstream bytes differ: {ref}")
        if name not in roots and row.get("disposition") != "adapted":
            continue
        original = raw.decode("utf-8-sig")
        if row["disposition"] == "shared implementation":
            local = (package.parent.parent / checkout_path(row["path"])).read_text(encoding="utf-8-sig")
        else:
            local = (package / current_checkpoint_path(row["file"])).read_text(encoding="utf-8-sig")
        adapted_imports = ([walk["root_import_mapping"][dep] for dep in imports(original)] if name in roots
                           else [translations.get(dep, dep) for dep in imports(original)])
        if adapted_imports != imports(local):
            raise ValueError(f"Ordered import mismatch: {name}")
        if name != "OmegaCodex.Presentation" and body(original) != body(local):
            raise ValueError(f"Changed proof or prose in an import-only adaptation: {name}")
    return len(walk["sources"]) + 1


def check_reviewed_inferences(spine: dict) -> None:
    """Bind the reviewed relationships to both endpoints and their required terms.

    Existence of the target declaration alone cannot establish an inference
    from an arbitrary source. New checked links require review of this table.
    """
    reviewed = {
        ("bridge", "rel", "apart"): (
            "OmegaCodexEschaton.PrimitiveWitness.WitnessedIrrefl",
            "OmegaCodexEschaton.PrimitiveWitness.irrefl_witness_ne",
        ),
        ("bridge", "difference", "nonzero"): (
            "OmegaCodex.Cosmos.PrimitiveVocabulary.Difference",
            "OmegaCodex.Cosmos.PrimitiveVocabulary.noSameness_ne",
        ),
        ("bridge", "rel", "witnessNonzero"): (
            "OmegaCodexEschaton.PrimitiveWitness.WitnessedIrrefl",
            "OmegaCodex.Cosmos.WitnessedComparison.witnessed_nonzero_of_zero_reflects_eq",
        ),
        ("counterexample_to", "missedSwitch", "automaticWitnessDetection"): (
            "OmegaCodex.Cosmos.WitnessedComparison.missed_right_switch",
            "Every witnessed irreflexive difference counts as nonzero under any comparison with diagonal zero.",
        ),
        ("bridge", "maps", "bij"): (
            "PresentationDescent.RoundTripCoherent", "PresentationDescent.coherent_to_bij",
        ),
        ("instance", "standardRay", "sphere"): (
            "FiniteQM.unit_sphere_standard_ray_witness", "FiniteQM.degree4_unit_sphere_basis_identity",
        ),
        ("counterexample_to", "inert", "universalProgress"): (
            "PrimitivePassage.halted_and_unfunded_proposals",
            "Any listed response changes the state and resolves the obstruction.",
        ),
        ("counterexample_to", "cmp", "noOffImageFreedom"): (
            "WitnessedDifference.PresentationIdentity.active_off_image_separation",
            "Fixing images of observed values determines an automorphism on every residual value.",
        ),
    }
    required_terms = {
        "rel": {"relation"}, "apart": {"relation"}, "difference": {"comparison"},
        "nonzero": {"comparison", "diagonal", "chosenNonzero"},
        "witnessNonzero": {"relation", "comparison", "pairZeroReflectsEquality"},
        "maps": {"inverse"}, "bij": {"inverse"}, "classified": {"classical"},
        "classifier": {"pointwiseDecision"}, "inv": {"section"},
        "shortword": {"decision"}, "wordcheck": {"decision"},
        "progress": {"passage", "live"}, "sphere": {"sphere"}, "reading": {"integerModel"},
    }
    seen = set()
    observed_terms = defaultdict(set)
    nodes = spine["nodes"]
    for edge in spine["edges"]:
        kind, src, dst = edge["kind"], edge["from"], edge["to"]
        if kind == "proposed_open":
            continue
        if kind == "holds_on_terms":
            observed_terms[src].add(dst.removeprefix("terms/"))
            continue
        key = kind, src, dst
        target_field = "question" if kind == "counterexample_to" else "declaration"
        endpoints = nodes[src].get("declaration"), nodes[dst].get(target_field)
        if key in seen or reviewed.get(key) != endpoints:
            raise ValueError(f"Unreviewed inference or declaration endpoints: {key}")
        seen.add(key)
        if kind == "instance":
            # The first conjunct proves the unit-sphere premise at (1, 0, 0).
            application = f"{endpoints[1]} 1 0 0 {endpoints[0]}.1"
            if edge.get("arguments") != ["1", "0", "0"] or edge.get("checked_application") != application:
                raise ValueError(f"Incorrect reviewed instance arguments or application: {key}")
    if seen != reviewed.keys():
        raise ValueError(f"Missing reviewed inferences: {reviewed.keys() - seen}")
    for node, terms in required_terms.items():
        if observed_terms[node] != terms:
            raise ValueError(f"Incorrect reviewed terms for {node}: {observed_terms[node]} (expected {terms})")


def check_research_spine(package: Path, manifest: dict) -> None:
    """Resolve the edited evidence and keep open references out of the derived graph."""
    spine = manifest["research_spine"]
    nodes = spine["nodes"]
    kernel = manifest["kernel_spine"]
    lines = {}
    for owner, location in kernel["declaring_sources"].items():
        source = (package.parent.parent / checkout_path(location["file"])).resolve()
        if not source.is_relative_to(package.parent.parent.resolve()):
            raise ValueError(f"Declaring source is outside the checkout: {owner}")
        raw = source.read_bytes()
        if hashlib.sha256(raw).hexdigest() != location["sha256"]:
            raise ValueError(f"Changed kernel declaring source: {owner}")
        lines[owner] = raw.decode("utf-8-sig").splitlines()
    for row in kernel["rows"]:
        start, end = row["lines"]
        source = lines[row["owner"]]
        if not 1 <= start <= end <= len(source):
            raise ValueError(f"Invalid declaration range: {row['name']}")
        if not set(row["body_uses"] + row["type_uses"]) <= kernel["used_constant_owners"].keys():
            raise ValueError(f"Unresolved kernel dependency: {row['name']}")
    supported = {}
    for key, row in nodes.items():
        if "declaration" not in row:
            continue
        # A flat entry point may contain just an import of a shared proof body.
        source = (package.parent.parent / checkout_path(row["source"])) if "source" in row else package / row["file"]
        code = without_comments(source.read_text(encoding="utf-8-sig"))
        leaf = row["declaration"].rsplit(".", 1)[-1]
        pattern = r"(?m)^\s*(?:def|theorem|abbrev|structure|inductive)\s+" + re.escape(leaf) + r"(?=\s|\{|:|\()"
        if not re.search(pattern, code) or not (package / row["file"]).is_file():
            raise ValueError(f"Unresolved research source: {key}")
        supported[key] = row["declaration"]
    graph = {n: [] for n in nodes}
    for edge in spine["edges"]:
        src, dst, kind = edge["from"], edge["to"], edge["kind"]
        if src not in nodes:
            raise ValueError(f"Unknown research source: {src}")
        if kind == "holds_on_terms":
            if not dst.startswith("terms/") or dst[6:] not in spine["terms"]:
                raise ValueError(f"Unknown terms: {dst}")
        elif dst not in nodes:
            raise ValueError(f"Unknown research target: {dst}")
        elif kind == "bridge":
            if src not in supported or dst not in supported or edge.get("witness") != supported[dst]:
                raise ValueError(f"Bridge lacks a result at its target: {src} -> {dst}")
            graph[src].append(dst)
        elif kind == "instance":
            if edge.get("witness") != supported.get(src) or dst not in supported or not edge.get("arguments"):
                raise ValueError(f"Unresolved model instance: {src} -> {dst}")
        elif kind == "counterexample_to":
            if nodes[dst]["status"] != "refuted universal claim" or edge.get("witness") != supported.get(src):
                raise ValueError(f"Counterexample missing its declared control: {src} -> {dst}")
        elif kind != "proposed_open":
            raise ValueError(f"Unknown research edge kind: {kind}")

    check_reviewed_inferences(spine)
    visited, active = set(), set()
    def visit(node: str) -> None:
        if node in active:
            raise ValueError(f"Cycle of derived research edges at {node}")
        if node in visited:
            return
        active.add(node)
        for child in graph[node]:
            visit(child)
        active.remove(node)
        visited.add(node)
    for n in graph:
        visit(n)


def checkpoint_inputs_header(aliases: list[str], source_root: str = "Compatibility") -> bytes:
    """Render the exact Lake header that the scoped receipt binds for these public imports."""
    header = 'name = "CheckpointMathInputs"\n'
    if aliases:
        header += (f'srcDir = "{source_root}"\nroots = {json.dumps(aliases)}\n'
                   'needs = ["CheckpointMathSources"]\n\n[[lean_lib]]\nname = "CheckpointMathSources"\n')
    return header.encode()


def before_quantum_placement(config: bytes) -> bytes:
    """Restore the former SpineReferences block for its byte-pinned scoped build."""
    if MATH_DUPLICATE_HOMES_BLOCK in config:
        if config.count(MATH_DUPLICATE_HOMES_BLOCK) != 1:
            raise ValueError("MathDuplicateHomes block is repeated")
        config = config.replace(MATH_DUPLICATE_HOMES_BLOCK, b"", 1)
    header = b""
    needs = ["SpineReferenceModules"]
    moved = set()
    for library, (source_root, names, dependency) in CHECKPOINT_FLAT_LIBRARIES.items():
        if f'name = "{library}"\n'.encode() in config:
            header += (f'name = "{library}"\nsrcDir = "{source_root}"\n'
                       f'roots = {json.dumps(names)}\n\n[[lean_lib]]\n').encode()
            needs.append(dependency)
            moved.update(names)
    header += (f'name = "SpineReferences"\nroots = []\nneeds = {json.dumps(needs)}\n'
               'defaultFacets = ["extraDep"]\n\n[[lean_lib]]\nname = "SpineReferenceModules"\n').encode()
    gleason_names = ("GleasonBornCompletion", "GleasonComplexSphere", "GleasonContinuumDevelopment",
                     "GleasonContinuumShadow", "GleasonGaussianBridge", "GleasonRationalPlane", "GleasonRealSphere")
    old_rows = "".join(f'  "{name}",\n' for name in gleason_names).encode()
    remaining = "".join(f'  "{name}",\n' for name in gleason_names if name not in moved).encode()
    if config.count(header) != 1 or config.count(remaining) != 1:
        raise ValueError("The quantum library or the SpineReferences targets differ from the recorded transfer")
    config = config.replace(header, b'name = "SpineReferences"\n', 1)
    config = config.replace(remaining, old_rows, 1)
    for name, following in FLAT_MATH_DUPLICATE_ANCHORS:
        row = f'  "{name}",\n'.encode()
        if row in config:
            continue
        anchor = f'  "{following}",\n'.encode()
        if config.count(anchor) != 1:
            raise ValueError(f"Missing or repeated SpineReferences root {following}")
        config = config.replace(anchor, row + anchor, 1)
    return config


def check_scoped_build(package: Path, manifest: dict, receipt: dict) -> None:
    """Bind the last successful scoped run to the project sources that it built."""
    import gzip

    run = receipt["source_walk_verification"]
    cmd = run["command"]
    if run["cwd"] != "fm/lean" or run["exit_code"] != 0 or cmd[:2] != ["lake", "build"]:
        raise ValueError("Missing successful scoped Lake build")
    if run["compressed_log"] != "verification/source_walk_build.log.gz":
        raise ValueError("Unexpected scoped build transcript path")
    log = gzip.decompress((package / run["compressed_log"]).read_bytes())
    if hashlib.sha256(log).hexdigest() != run["log_sha256"]:
        raise ValueError("Scoped build transcript digest differs")
    lines = log.decode("utf-8").splitlines()
    if not lines or lines[0] != " ".join(cmd):
        raise ValueError("Scoped build transcript command differs")
    jobs = run["jobs"]
    if type(jobs) is not int or jobs < 1 or lines[-1] != f"Build completed successfully ({jobs} jobs).":
        raise ValueError("Scoped build transcript lacks the recorded successful job count")
    if any(line.startswith(("error:", "✖ ", "Some required targets logged failures:", "Build failed",
                            "Build completed successfully (")) for line in lines[1:-1]):
        raise ValueError("Scoped build transcript contains a failed or additional build")
    # Reconstruct just the source roots used by this receipt. All other Lake bytes remain bound.
    config = (package / "lakefile.toml").read_bytes()
    for live, former in (
        (b'name = "SourceWalkShared"\nsrcDir = "."', b'name = "SourceWalkShared"\nsrcDir = "../../lean4"'),
        (b'name = "FiniteReportMeasures"\nsrcDir = "Math"', b'name = "FiniteReportMeasures"\nsrcDir = "../../lean4"'),
    ):
        if config.count(live) != 1:
            raise ValueError("Build configuration changed: lakefile.toml")
        config = config.replace(live, former, 1)
    recorded = run["scoped_source_paths"]
    if b'name = "QuantumPhysics"' in config and hashlib.sha256(config).hexdigest() != run["lakefile_sha256"]:
        config = before_quantum_placement(config)
    historical_imports = []
    for old, new in CHECKPOINT_IMPORT_MOVES.items():
        forwarder = package / "Compatibility" / lean_source(old)
        if not forwarder.is_file() or forwarder.read_bytes() != f"import {new}\n".encode():
            raise ValueError(f"{old} compatibility import differs")
        if "fm/lean/" + lean_source(old) in recorded:
            historical_imports.append(old)
    recorded_forwarders = {"fm/lean/" + new: "fm/lean/" + old
                           for old, new in CHECKPOINT_FORWARDER_MOVES.items() if "fm/lean/" + old in recorded}
    if historical_imports or recorded_forwarders:
        live_header = checkpoint_inputs_header(list(CHECKPOINT_IMPORT_MOVES))
        if config.count(live_header) != 1:
            raise ValueError("Build configuration changed: lakefile.toml")
        prior_aliases = [name for name in CHECKPOINT_IMPORT_MOVES if name not in historical_imports]
        prior_root = "ImportAliases" if recorded_forwarders else "Compatibility"
        config = config.replace(live_header, checkpoint_inputs_header(prior_aliases, prior_root), 1)
        for old in historical_imports:
            current_entry = f'  "{CHECKPOINT_IMPORT_MOVES[old]}",\n'.encode()
            if config.count(current_entry) != 1:
                raise ValueError("Build configuration changed: lakefile.toml")
            config = config.replace(current_entry, f'  "{old}",\n'.encode(), 1)
    historical_aliases = any(path.startswith("fm/lean/LegacyImports/") for path in recorded)
    if historical_aliases:
        for library in ("GenesisFoundations", "GenesisPrototype"):
            header = f'name = "{library}"\nsrcDir = '.encode()
            if config.count(header + b'"U1"') != 1:
                raise ValueError("Build configuration changed: lakefile.toml")
            config = config.replace(header + b'"U1"', header + b'"LegacyImports"', 1)
    current_root = b'name = "CheckpointMath"\nsrcDir = "Math"'
    recorded_root = b'name = "CheckpointMath"\nsrcDir = "math"'
    historical_math = hashlib.sha256(config).hexdigest() != run["lakefile_sha256"]
    if historical_math and (config.count(current_root) != 1
            or hashlib.sha256(config.replace(current_root, recorded_root, 1)).hexdigest() != run["lakefile_sha256"]):
        raise ValueError("Build configuration changed: lakefile.toml")
    if hashlib.sha256((package / "lake-manifest.json").read_bytes()).hexdigest() != run["lake_manifest_sha256"]:
        raise ValueError("Build configuration changed: lake-manifest.json")
    if (package / "lean-toolchain").read_text().strip() != run["toolchain"]:
        raise ValueError("Build toolchain changed")
    walk = manifest["source_walk"]
    required = {"+" + Path(walk["sources"][n]["file"]).stem for n in walk["roots"]}
    required.update({
        "CosmosCheckpoint", "SpineReplays", "+InverseMaps", "+PresentationDescent",
        "+PresentationNaturality", "+PresentationIdentity", "+PrimitiveVocabulary",
        "+PrimitiveCore", "+PrimitiveCats", "+PrimitivePassage", "+FiniteQM", "+DerivationDagQMClosure",
    })
    libs = tomllib.loads((package / "lakefile.toml").read_text())["lean_lib"]
    math = next(lib for lib in libs if lib["name"] == "CheckpointMath")
    required.update("+" + name for name in math["roots"])
    required.update({"GenesisFoundations", "GenesisPrototype", "U1ContactChecks", "LegacyU1Imports"})
    if missing := required.difference(cmd[2:]):
        raise ValueError(f"Scoped run omitted required targets: {sorted(missing)}")
    paths = scoped_sources(package, cmd[2:])
    # Earlier builds reached these proofs directly via their former module names.
    for old in historical_imports:
        old_source = lean_source(old)
        live_paths = {"fm/lean/" + CHECKPOINT_SOURCE_MOVES[old_source], "fm/lean/Compatibility/" + old_source}
        if not live_paths <= paths:
            raise ValueError("Scoped source closure differs from the recorded build")
        paths.difference_update(live_paths)
        paths.add("fm/lean/" + old_source)
    paths = {recorded_forwarders.get(path, path) for path in paths}
    if historical_aliases:
        former = {f"fm/lean/U1/{name}.lean": f"fm/lean/LegacyImports/{name}.lean"
                  for name in manifest["u1_import_aliases"]}
        paths = {former.get(path, path) for path in paths}
    paths = {LEAN4_CHECKPOINT_REVERSE.get(path, path) for path in paths}
    if historical_math:
        paths = {p.replace("fm/lean/Math/", "fm/lean/math/", 1) for p in paths}
    if recorded != sorted(paths):
        raise ValueError("Scoped source closure differs from the recorded build")
    root = package.parent.parent
    digest = hashlib.sha256()
    for path in recorded:
        source_hash = hashlib.sha256((root / current_checkpoint_path(path)).read_bytes()).hexdigest()
        digest.update(f"{path}\t{source_hash}\n".encode())
    if digest.hexdigest() != run["source_list_sha256"]:
        raise ValueError("Scoped build source digest differs")

    if run["axiom_sets"] != "public_checkpoint_theorem_axioms" or run["axiom_log"] != "verification/checkpoint_axioms.txt":
        raise ValueError("Unexpected checkpoint axiom evidence")
    axiom_text = (package / run["axiom_log"]).read_text(encoding="utf-8")
    if hashlib.sha256(axiom_text.encode("utf-8")).hexdigest() != run["axiom_log_sha256"]:
        raise ValueError("Checkpoint axiom transcript digest differs")
    pattern = re.compile(r"'([^'\s]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")
    actual = {}
    # Lean wraps long lists across lines. Consume each full answer, including the continuation.
    rest = axiom_text.strip()
    while rest:
        match = pattern.match(rest)
        if not match or match[1] in actual:
            raise ValueError("Unexpected or duplicate checkpoint axiom output")
        actual[match[1]] = sorted(a.strip() for a in match[2].split(",")) if match[2] else []
        rest = rest[match.end():].lstrip()
    expected = {name: sorted(deps) for name, deps in receipt["public_checkpoint_theorem_axioms"].items()}
    if not actual or actual != expected or run["checkpoint_axiom_sets_rechecked"] != len(actual):
        raise ValueError("Checkpoint axiom names, sets, or count differ from Lean output")


def check_selected_declarations(kernel: dict, declared: dict, endpoints: list) -> None:
    """Compare the selected kernel extraction with the compact index by owned name."""
    owners = kernel["used_constant_owners"]
    for selected in kernel["rows"]:
        identity = (selected["owner"], selected["name"])
        row = declared.get(identity)
        if row is None or row["kind"] != selected["kind"] or not row["range"] or (
            row["range"][::2] != selected["lines"]
        ):
            raise ValueError(f"Selected kernel declaration differs: {identity}")
        for field in ("type_uses", "body_uses"):
            expected = {(owners[name], name) for name in selected[field]}
            if {endpoints[i] for i in row[field] or []} != expected:
                raise ValueError(f"Selected kernel {field} differ: {identity}")
        if {endpoints[i][1] for i in row["axioms"]} != set(selected["axioms"]):
            raise ValueError(f"Selected kernel axioms differ: {identity}")


def check_declaration_view(package: Path, manifest: dict) -> None:
    """Validate the artifact, its declared scope, and its overlapping kernel evidence."""
    import gzip

    record = manifest["declaration_view"]
    path = package / "spine_declarations.json.gz"
    compressed = path.read_bytes()
    if (record["file"] != path.name or len(compressed) != record["compressed_bytes"]
            or hashlib.sha256(compressed).hexdigest() != record["sha256"]):
        raise ValueError("Declaration export differs from its source-map digest or size")
    raw = gzip.decompress(compressed)
    if len(raw) != record["uncompressed_bytes"] or hashlib.sha256(raw).hexdigest() != record["uncompressed_sha256"]:
        raise ValueError("Uncompressed declaration export differs from its receipt")
    exporter = package.parent / "code" / "export_spine_declarations.py"
    if (record["source_exporter"] != "../code/" + exporter.name
            or hashlib.sha256(exporter.read_bytes()).hexdigest() != record["source_exporter_sha256"]):
        raise ValueError("Declaration exporter differs from its recorded source")
    data = json.loads(raw)
    walk = manifest["source_walk"]
    if data["schema"] != "omega_codex.elaborated_spine.v1" or data["walk_revision"] != walk["revision"]:
        raise ValueError("Declaration export schema or source walk differs")

    toolchain = (package / "lean-toolchain").read_text(encoding="utf-8").strip()
    version = toolchain.removeprefix("leanprover/lean4:v")
    if not data["lean"].startswith(f"Lean (version {version},"):
        raise ValueError("Declaration export Lean version differs from the pinned toolchain")

    root = package.parent.parent
    kernel = manifest["kernel_spine"]
    # The selected kernel modules, bridge and application modules supplement the source walk.
    extras = set(kernel["modules"]) | {"PrimitiveDifference", "FiniteQM", "DerivationDagQMClosure", "WitnessedComparison"}
    registered = lake_sources(package, tomllib.loads((package / "lakefile.toml").read_text())["lean_lib"])
    sources = {owner: registered[owner] for owner in extras}
    shims = set()
    for owner in walk["roots"]:
        entry = walk["sources"][owner]
        local = Path(entry["file"]).stem
        sources[local] = package / entry["file"]
        if entry["disposition"] == "shared implementation":
            sources[owner] = root / checkout_path(entry["path"])
            shims.add(local)
    if data["modules"].keys() != sources.keys():
        raise ValueError("Declaration export module coverage differs from the scoped source walk")
    for owner, source in sources.items():
        module = data["modules"][owner]
        if (source.relative_to(root).as_posix() != checkout_path(module["source"])
                or hashlib.sha256(source.read_bytes()).hexdigest() != module["source_sha256"]
                or not re.fullmatch(r"[0-9a-f]{64}", module["olean_sha256"])):
            raise ValueError(f"Declaration export source or object identity differs: {owner}")

    endpoints = []
    for endpoint in data["endpoints"]:
        if not (isinstance(endpoint, list) and len(endpoint) == 2 and all(isinstance(s, str) and s for s in endpoint)):
            raise ValueError(f"Malformed elaborated declaration endpoint: {endpoint}")
        endpoints.append(tuple(endpoint))
    if len(set(endpoints)) != len(endpoints):
        raise ValueError("Duplicate elaborated declaration endpoint")
    used = set()

    def resolve(i):
        if type(i) is not int or not 0 <= i < len(endpoints):
            raise ValueError(f"Invalid declaration endpoint ID: {i}")
        used.add(i)
        return endpoints[i]

    def resolve_list(ids):
        if not isinstance(ids, list):
            raise ValueError("Expected a list of declaration endpoint IDs")
        for i in ids:
            resolve(i)
        if len(ids) != len(set(ids)):
            raise ValueError("Duplicate declaration endpoint in dependency set")

    declared = {}
    for row in data["declarations"]:
        identity = resolve(row["id"])
        if identity in declared or identity[0] not in sources:
            raise ValueError(f"Duplicate or out-of-scope owned declaration: {identity}")
        declared[identity] = row
        if (type(row["type_capped"]) is not bool or len(row["type"]) > 8192
                or (row["type_capped"] and len(row["type"]) != 8192)):
            raise ValueError(f"Inconsistent declaration type rendering: {identity}")
        if (row["kind"] in {"theorem", "definition"} and row["body_uses"] is None
                or row["kind"] in {"inductive", "constructor", "recursor"} and row["body_uses"] is not None):
            raise ValueError(f"Inconsistent declaration body visibility: {identity}")
        for field in ("type_uses", "axioms", "constructors"):
            resolve_list(row[field])
        if row["body_uses"] is not None:
            resolve_list(row["body_uses"])
        for ctor, refs in row["recursor_rules"]:
            resolve(ctor)
            resolve_list(refs)
    if (len(declared) != record["declarations"] or len(sources) != record["modules"]
            or len(endpoints) != record["named_endpoints"]
            or sum(row["type_capped"] for row in declared.values()) != record["type_renderings_length_capped"]):
        raise ValueError("Declaration export count mismatch")
    if len(used) != len(endpoints) or {owner for owner, _ in declared} != sources.keys() - shims:
        raise ValueError("Declaration export contains unused endpoints or incomplete module ownership")
    for owner, name in endpoints:
        if owner in sources and (owner, name) not in declared:
            raise ValueError(f"Unresolved local declaration: {owner}.{name}")
    check_selected_declarations(kernel, declared, endpoints)
    for row in manifest["research_spine"]["nodes"].values():
        if "declaration" not in row:
            continue
        owner = row.get("owner", Path(row["file"]).stem)
        if (owner, row["declaration"]) not in declared:
            raise ValueError(f"Research declaration absent from elaborated index: {row['declaration']}")


def consolidated_mub_pair(first: dict, second: dict, root: Path) -> bool:
    """Two historical editions of the same export may share a byte-identical destination."""
    current = Path(first["current_path"])
    canonical = Path("atlas/papers/006_quantum_mechanics_and_gravity/006_mub/kits/isolated-wall/lean")
    if not current.is_relative_to(canonical):
        return False
    suffix = Path("public-export/lean") / current.relative_to(canonical)
    archive = Path("experiments/noah_invariant_systems_mub")
    originals = {(archive / edition / suffix).as_posix()
                 for edition in ("0_mub_invariant_systems", "1_mub_omega_extension")}
    if {first["original_path"], second["original_path"]} != originals:
        return False
    if (first["current_path"] != second["current_path"]
            or first["sha256"] != second["sha256"]
            or any(row["role"] != "historical or evidence" for row in (first, second))):
        return False
    source = root / current
    return source.is_file() and hashlib.sha256(source.read_bytes()).hexdigest() == first["sha256"]


def check_mub_source_map(package: Path, mapping: Path) -> tuple[set[Path], set[Path]]:
    """Verify map identities and the MUB sources shared with the math package."""
    root = package.parents[1]
    # The inventory source revision c5735d7f records the root and its 16 imports
    # before relocation. Their bytes and their current locations have separate records.
    receipt_bytes = (root / "dag/derivations/integration/dita_torus_replay/DitaTorus.json").read_bytes()
    if hashlib.sha256(receipt_bytes).hexdigest() != "3f49d6f49d3c088733597205a4c3e6044a8e1ee10597d040fd133eade2d60a48":
        raise ValueError("Shared Dita source receipt differs from the MUB inventory pin")
    receipt = json.loads(receipt_bytes)
    signed = {receipt["source"]: receipt["source_sha256"], **receipt["import_closure"]}
    moves = json.loads((root / "dag/derivations/lean_receipt_relocations.json").read_bytes())
    expected_dita = {}
    for original, digest in signed.items():
        current = (Path("fm/lean/Math") / Path(original).relative_to("lean4")).as_posix()
        if moves.get(original) != current:
            raise ValueError(f"Shared Dita relocation differs for {original}: expected {current}")
        expected_dita[original] = (current, digest)

    original_paths = set()
    current_rows = {}
    registered = set()
    active = set()
    with mapping.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            for field in ("original_path", "current_path"):
                value = row[field]
                path = Path(value or "")
                if (not value or path.is_absolute() or ".." in path.parts or ":" in value
                        or "\\" in value or path.as_posix() != value or path.suffix != ".lean"):
                    raise ValueError(f"Invalid MUB {field}: {value}")
            original, current, digest = row["original_path"], row["current_path"], row["sha256"]
            if original in original_paths:
                raise ValueError(f"Duplicate MUB original_path: {original}")
            original_paths.add(original)
            prior = current_rows.setdefault(current.casefold(), row)
            if prior is not row and not consolidated_mub_pair(prior, row, root):
                raise ValueError(f"Duplicate MUB current_path: {current}")
            path = Path(current)
            if row["role"] == "active Omega MUB library":
                active.add(root / path)
            shared = (path == Path("fm/lean/Math/DitaTorus.lean")
                      or path.is_relative_to("fm/lean/Math/DitaTorus"))
            if original in expected_dita:
                if (current, digest) != expected_dita.pop(original):
                    raise ValueError(f"Shared Dita source registration differs for {original}: {current}")
            elif shared:
                raise ValueError(f"Unexpected shared Dita source registration: {original} -> {current}")
            if current.casefold().startswith("fm/lean/mub/"):
                raise ValueError(f"Retired MUB source path in source_map.tsv: {current}")
            if current.casefold().startswith("fm/lean/math/mub/") and not current.startswith("fm/lean/Math/MUB/"):
                raise ValueError(f"Unexpected case for current MUB source: {current}")
            if current.casefold().startswith("fm/lean/math/") and not current.startswith("fm/lean/Math/"):
                raise ValueError(f"Unexpected case for current Math source: {current}")
            if shared or path.is_relative_to("fm/lean/Math/MUB"):
                source = root / path
                if not source.is_file() or hashlib.sha256(source.read_bytes()).hexdigest() != digest:
                    raise ValueError(f"MUB source missing or changed: {path}")
                if not shared:
                    registered.add(path.relative_to("fm/lean"))
    if expected_dita:
        raise ValueError(f"Missing shared Dita source registrations: {sorted(expected_dita)}")
    return registered, active


def registered_study_sources(package: Path) -> set[Path]:
    """Bind study, replay and source-edition homes to their recorded bytes."""
    inventory = package / "SourceTaxonomy.tsv"
    if not inventory.exists():
        return set()
    root = package.parents[1]
    moves = json.loads((root / "dag/derivations/lean_receipt_relocations.json").read_bytes())
    areas = tuple(Path(p) for p in ("Archive", "U1/Archive", "ProofChecks", "Handoffs", "LGGR"))
    owners = {}
    with inventory.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            if row["placement"] == "removed_external_archive":
                home = Path(row["current_home"])
                if not home.is_relative_to("fm/lean/Archive") or (root / home).is_file():
                    raise ValueError(f"Removed archive source must be an absent path under fm/lean/Archive: {home}")
                continue
            home = Path(row["current_home"])
            if not home.is_relative_to("fm/lean"):
                continue
            relative = home.relative_to("fm/lean")
            if not any(relative.is_relative_to(area) for area in areas):
                continue
            if ".." in relative.parts or moves.get(row["source"]) != home.as_posix():
                raise ValueError(f"Incorrect study source home: {home}")
            digest = row["source_sha256"]
            if relative in owners:
                if owners[relative] != digest:
                    raise ValueError(f"Conflicting study source editions: {home}")
                continue
            source = package / relative
            if not source.is_file() or source.is_symlink():
                raise ValueError(f"Study source missing or changed: {home}")
            file_digest = hashlib.sha256(source.read_bytes()).hexdigest()
            if file_digest != digest:
                # The cohort hash stays on the earlier edition. The placement column
                # records that the current blob is the edition now on disk.
                import subprocess
                actual_blob = subprocess.check_output(
                    ["git", "-C", str(root), "hash-object", "--", source.as_posix()],
                    text=True,
                ).strip()
                if (row["placement"] != "at_original_current_edition_changed"
                        or actual_blob != row["current_blob"]):
                    raise ValueError(f"Study source missing or changed: {home}")
                file_digest = digest
            owners[relative] = file_digest
    # The relocation ledger binds archived DAG editions and independently replayed proofs.
    layout = root / "dag/derivation_layout.tsv"
    if layout.is_file():
        with layout.open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                home = Path(row["current_path"])
                if not (home.is_relative_to("fm/lean/Archive/DagEditions")
                        or home.is_relative_to("fm/lean/Authorization")
                        or home == Path("fm/lean/U1/PartnerWalkObservation.lean")):
                    continue
                source = root / home
                if (".." in home.parts or row["kind"] != "lean-source"
                        or source.is_symlink() or not source.is_file()):
                    raise ValueError(f"Invalid historical DAG source: {home}")
                data = source.read_bytes()
                blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
                if blob != row["previous_git_blob"]:
                    raise ValueError(f"Historical DAG source bytes changed: {home}")
                owners[home.relative_to("fm/lean")] = hashlib.sha256(data).hexdigest()
    return set(owners)


def check_nested_sources(package: Path) -> None:
    """Check nested study roots and the source-bound MUB intake."""
    registered = set()
    repository_lake = package.parents[1] / "lakefile.toml"
    config = tomllib.loads(repository_lake.read_text(encoding="utf-8")) if repository_lake.is_file() else {}
    root_src_dir = repository_lake.parent / config.get("srcDir", ".")
    libs = config.get("lean_lib", [])
    core_libraries = [((root_src_dir / lib.get("srcDir", ".")).resolve(), lib) for lib in libs]
    u0_libs = [lib for lib in libs if lib["name"] == "U0Studies"]
    mub_libs = [lib for lib in libs if lib["name"] == "MUB"]
    pairing_libs = [lib for lib in libs if lib["name"] == "MUBPairingSource"]
    for declarations in (u0_libs, mub_libs, pairing_libs):
        if len(declarations) > 1:
            raise ValueError(f"Multiple Lake libraries named {declarations[0]['name']}")
    u0_sources = lake_sources(root_src_dir, u0_libs)
    public_owners = dict.fromkeys(u0_sources, "U0Studies")
    for module, source in u0_sources.items():
        if source != package / "U0" / Path(*module.split(".")).with_suffix(".lean"):
            raise ValueError(f"Lake U0 source outside its module path: {source}")
        registered.add(source.relative_to(package))
    mub_sources = lake_sources(root_src_dir, mub_libs)
    public_owners.update(dict.fromkeys(mub_sources, "MUB"))
    for name, source in mub_sources.items():
        if not source.is_relative_to(package / "Math/MUB"):
            raise ValueError(f"Lake MUB source outside its package: {source}")
        relative_to_math = source.relative_to(package / "Math")
        expected = module_name(relative_to_math.as_posix())
        if name != expected:
            raise ValueError(f"Expected public MUB import {expected} for {relative_to_math}, found {name}")
        registered.add(source.relative_to(package))
    flat = package / "Math/MUB/SzollosiLaurentPairing.lean"
    if pairing_libs or flat.is_file():
        pairing = "Tfqm.SzollosiLaurentPairing"
        source = package / "Compatibility/Tfqm/SzollosiLaurentPairing.lean"
        implementation = "MUB.SzollosiLaurentPairing"
        implementations = [lib for lib in libs if lib["name"] == "MUBPairingImplementation"]
        if (lake_sources(root_src_dir, pairing_libs) != {pairing: source}
                or lake_sources(root_src_dir, implementations) != {implementation: flat}
                or not source.is_file() or not flat.is_file()
                or source.read_text(encoding="utf-8") != f"import {implementation}\n"):
            raise ValueError(f"Published pairing import differs from the flat MUB source: {pairing}")
        registered.add(source.relative_to(package))
        registered.add(flat.relative_to(package))
        public_owners[implementation] = "MUBPairingImplementation"
        public_owners[pairing] = "MUBPairingSource"
    for module, expected_owner in public_owners.items():
        owners = [lib["name"] for lib in libs if lake_builds_module(lib, module)]
        if expected_owner not in owners:
            raise ValueError(f"Lake library {expected_owner} cannot build its public import {module}")
        if len(owners) > 1:
            raise ValueError(f"Multiple Lake registrations for {module}: {', '.join(owners)}")
    config_file = package / "lakefile.toml"
    if config_file.is_file():
        fm_config = tomllib.loads(config_file.read_text())
        libs = fm_config["lean_lib"]
        fm_src_dir = package / fm_config.get("srcDir", ".")
        core_libraries.extend(((fm_src_dir / lib.get("srcDir", ".")).resolve(), lib) for lib in libs)
        for path in lake_sources(fm_src_dir, libs).values():
            if path.resolve().is_relative_to(package.resolve()):
                rel = path.resolve().relative_to(package.resolve())
                if len(rel.parts) > 1 and rel.parts[0] != "Math":
                    registered.add(rel)
    registered.update(registered_study_sources(package))
    mub = package / "Math/MUB"
    manifest = mub / "lakefile.toml"
    if manifest.is_file():
        isolated_config = tomllib.loads(manifest.read_text(encoding="utf-8"))
        libs = isolated_config["lean_lib"]
        sources = lake_sources(mub / isolated_config.get("srcDir", "."), libs)
        for lib in libs:
            for module in lib.get("roots", [lib["name"]]):
                if not lake_builds_module(lib, module):
                    raise ValueError(f"MUB: {lib['name']} cannot build its declared root {module}")
        for module, path in sources.items():
            source = path.resolve()
            if module in mub_sources:
                if source != mub_sources[module].resolve():
                    raise ValueError(f"MUB must reuse the registered source for {module}")
                continue
            if source.parent not in (mub.resolve(), (mub / "Tfqm").resolve()) or not source.is_file():
                raise ValueError(f"Missing or misplaced Mathlib MUB source: {source}")
            registered.add(source.relative_to(package.resolve()))
            for directory, lib in core_libraries:
                if source.is_relative_to(directory):
                    alias = module_name(source.relative_to(directory).as_posix())
                    if lake_builds_module(lib, alias):
                        raise ValueError(f"Core library {lib['name']} claims isolated source {path} as {alias}")
    mapping = mub / "source_map.tsv"
    if mapping.is_file():
        mapped, active = check_mub_source_map(package, mapping)
        mub_roots = set(mub_sources.values())
        if active != mub_roots:
            raise ValueError(f"Active MUB sources differ from their Lake roots: {sorted(active ^ mub_roots)}")
        registered.update(mapped)
    # The Genesis math collection is a separate Lake package with its own intake map.
    math = package / "Math"
    separate_math = (math / "lakefile.lean").is_file() and (math / "directory_moves.tsv").is_file()
    nested = set()

    def raise_walk_error(error: OSError) -> None:
        raise error

    for directory, subdirs, filenames in os.walk(package, onerror=raise_walk_error):
        path = Path(directory)
        subdirs[:] = [name for name in subdirs if name != ".lake"]
        if path == package:
            if separate_math and "Math" in subdirs:
                subdirs.remove("Math")
            continue
        nested.update((path / name).relative_to(package) for name in filenames if name.endswith(".lean"))
    if separate_math and mub.is_dir():
        for directory, subdirs, filenames in os.walk(mub, onerror=raise_walk_error):
            path = Path(directory)
            subdirs[:] = [name for name in subdirs if name != ".lake"]
            nested.update((path / name).relative_to(package) for name in filenames if name.endswith(".lean"))
    placed = set()
    ledger = package.parents[1] / "dag" / "lean4_fm_placement.tsv"
    if ledger.is_file():
        for line in ledger.read_text(encoding="utf-8").splitlines()[1:]:
            destination = line.split("\t")[1]
            if not (destination.startswith("fm/lean/") and destination.endswith(".lean")):
                continue
            relative = Path(destination).relative_to("fm/lean")
            if separate_math and relative.parts[0] == "Math":
                continue
            placed.add(relative)
    unexpected = nested - registered - placed
    missing = registered - nested
    if unexpected or missing:
        raise ValueError(f"Unexpected nested source inventory: {sorted(unexpected | missing)}")


def checkpoint_sources(package: Path, recorded_names: dict[str, str]) -> dict[str, Path]:
    """Resolve the flat checkpoint's names to the unique physical files Lake owns."""
    sources = {recorded_names.get(p.name, p.name): p for p in sorted(package.glob("*.lean"))}
    forwarders = set(CHECKPOINT_FORWARDER_MOVES.values())
    libs = tomllib.loads((package / "lakefile.toml").read_text())["lean_lib"]
    package_root = package.resolve()
    for constructed in lake_sources(package, libs).values():
        resolved = constructed.resolve()
        if resolved.is_relative_to(package_root) and resolved.parent != package_root:
            if registered_repo_relative(constructed, package.parents[1]) in LEAN4_CHECKPOINT_REVERSE:
                continue
            relative = registered_repo_relative(constructed, package)
            if relative not in forwarders:
                recorded_name = recorded_names.get(relative, relative)
                if recorded_name in sources and sources[recorded_name].resolve() != resolved:
                    raise ValueError(f"Multiple FM sources for {recorded_name}: {sources[recorded_name]} and {resolved}")
                sources[recorded_name] = resolved
    return sources


def inspect(package: Path, transcript: Path | None = None) -> dict:
    raw_map = (package / "flat_sources.json").read_bytes()
    receipt = json.loads((package / "checkpoint_verification.json").read_bytes())
    if hashlib.sha256(raw_map).hexdigest() != receipt["layout_map_sha256"]:
        raise ValueError("Source map differs from the checkpoint receipt")
    manifest = json.loads(raw_map)
    check_lake_roots(package, manifest)
    shared = check_source_walk(package, manifest)
    check_research_spine(package, manifest)
    check_scoped_build(package, manifest, receipt)
    check_declaration_view(package, manifest)
    expected = {row["file"]: row["flat_sha256"] for row in manifest["files"].values()}
    if len(expected) != len(manifest["files"]) or expected.keys() & manifest["added"].keys():
        raise ValueError("More than one manifest entry identifies the same current module")
    expected.update({name: row["flat_sha256"] for name, row in manifest["added"].items()})
    recorded_names = {current_checkpoint_path(name): name for name in expected}
    check_nested_sources(package)
    sources = checkpoint_sources(package, recorded_names)
    modules = {module_name(file): file for file in sources}
    # The historical import graph refers to each proof by its original path.
    for old, new in CHECKPOINT_IMPORT_MOVES.items():
        modules[old] = modules[new]
    if expected.keys() != sources.keys():
        raise ValueError(f"Unexpected source inventory: {expected.keys() ^ sources.keys()}")
    imports, lines, hashes, token_hashes = {}, {}, defaultdict(list), defaultdict(list)
    tokens = re.compile(r'"(?:\\.|[^"\\])*"|«[^»]*»|[\w\']+|:=|=>|<;>|<->|->|::|[^\s]')
    for name, path in sources.items():
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if expected[name] != digest or not re.fullmatch(r"(?:(?:math|U1)/)?(?:[A-Z][A-Za-z0-9]*/)*[A-Z][A-Za-z0-9]*\.lean", name):
            raise ValueError(f"Filename or source hash mismatch: {name}")
        hashes[digest].append(name)
        code = without_comments(data.decode("utf-8-sig"))
        key = hashlib.sha256("\x1f".join(tokens.findall(code)).encode()).hexdigest()
        token_hashes[key].append(name)
        local, host, rows = set(), set(), []
        for i, raw in enumerate(code.splitlines(), 1):
            match = IMPORT.match(raw)
            if match:
                for term in match[1].split():
                    if term in {"all", "private", "public", "meta"}:
                        continue
                    if term in shared:
                        local.update(modules[n] for n in shared[term])
                    elif term in modules:
                        local.add(modules[term])
                    else:
                        host.add(term)
            line = " ".join(raw.split())
            if line and not STAMP.match(line):
                rows.append((line, i))
        if (sorted(local) != manifest["local_imports"].get(name, [])
                or sorted(host) != manifest["host_imports"].get(name, [])):
            raise ValueError(f"Recorded imports differ from the source: {name}")
        imports[name], lines[name] = local, rows
    graph_bytes = (package / manifest["graph"]).read_bytes()
    if hashlib.sha256(graph_bytes).hexdigest() != manifest["graph_sha256"]:
        raise ValueError("Graph bytes differ from the source map")
    graph = json.loads(graph_bytes)
    pointer_count = check_review_inputs((package / manifest["graph"]).parent, graph)
    if transcript is not None and (
        hashlib.sha256(transcript.read_bytes()).hexdigest() != graph["supplied_transcript"]["sha256"]
    ):
        raise ValueError("Supplied discussion transcript hash mismatch")
    ids = [node["id"] for node in graph["nodes"]]
    if (len(set(ids)) != len(ids) or set(ids) != set(manifest["nodes"])
            or set(graph["bridges"]) != set(manifest["bridges"])):
        raise ValueError("Graph nodes or bridges differ from the source map")
    roots = {manifest["roots"]["checkpoint"], *manifest["roots"]["bridge_replays"]}
    for node in manifest["nodes"].values():
        roots.update(node["cited_lean_files"])
        roots.update(node["active_comparisons"])
    seen, visiting = set(), set()

    def visit(name: str) -> None:
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        if name in seen:
            return
        visiting.add(name)
        for dep in imports[name]:
            visit(dep)
        visiting.remove(name)
        seen.add(name)

    roots.update(manifest["source_walk"]["sources"][n]["file"] for n in manifest["source_walk"]["roots"])
    for file in manifest["roots"]["reviewed_interfaces"]:
        if Path(file).stem not in manifest["kernel_spine"]["modules"]:
            raise ValueError(f"Missing kernel review source for {file}")
        roots.add(file)
    roots.update(manifest["roots"]["u1"])
    for old, new in manifest["u1_import_aliases"].items():
        alias = recorded_names[f"U1/{old}.lean"]
        if sources[alias].read_text(encoding="utf-8").strip() != f"import {new}":
            raise ValueError(f"Published import {old} must forward to {new}")
        roots.add(alias)
    for root in roots:
        visit(root)
    if seen != sources.keys():
        raise ValueError(f"Sources unreachable from the graph or package roots: {sources.keys() - seen}")
    raw_duplicates = [v for v in hashes.values() if len(v) > 1]
    token_duplicates = [v for v in token_hashes.values() if len(v) > 1]
    walk = manifest["source_walk"]
    measured = {
        "source_files": len(sources), "raw_duplicate_groups": len(raw_duplicates),
        "whole_token_duplicate_groups": len(token_duplicates), "source_walk_root_count": len(walk["roots"]),
        "upstream_source_records": len(walk["sources"]), "additional_readme_records": int(bool(walk["readme"])),
        "review_pointers_resolved": pointer_count,
    }
    if receipt["source_walk_verification"]["flat_audit"] != measured:
        raise ValueError(f"Scoped receipt census differs from the source audit: {measured}")
    return {"review_pointers": pointer_count, "files": len(sources), "roots": len(roots), "reachable": len(seen),
            "duplicate_files": raw_duplicates, "duplicate_token_streams": token_duplicates,
            "repeated_blocks": repeated_blocks(lines)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Print every matched pair with its source lines")
    parser.add_argument("--transcript", type=Path, help="Verify a separately supplied discussion transcript")
    parser.add_argument("--verify-upstream", action="store_true", help="Compare pinned source paths and bytes with Git")
    args = parser.parse_args()
    if args.verify_upstream:
        import sys
        count = verify_upstream(PACKAGE, json.loads((PACKAGE / "flat_sources.json").read_bytes()))
        print(f"Verified {count} pinned source records", file=sys.stderr)
    audit = inspect(PACKAGE, args.transcript)
    if args.json:
        print(json.dumps(audit, indent=2))
    else:
        print(f"Review references resolved: {audit['review_pointers']}")
        print(f"{audit['reachable']}/{audit['files']} sources reachable from {audit['roots']} roots")
        print(f"Duplicate files: {len(audit['duplicate_files'])} raw, {len(audit['duplicate_token_streams'])} token-identical")
        for kind, groups in audit["repeated_blocks"].items():
            print(kind, {n: sum(g["lines"] >= n for g in groups) for n in (8, 12, 20, 40, 80)})
    raise SystemExit(bool(audit["duplicate_files"] or audit["duplicate_token_streams"]))
