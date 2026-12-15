"""Check the standalone packages against the registered canonical MUB sources."""
import argparse
from collections import deque
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[3]
LEAN = ROOT / "fm/lean"
COVER = ROOT / "code/rust/math/mub"
CODE = HERE / "code"
QUARTET_SHA = "7c1206f17cd9dacd0b9201e29088397254a8436dda6972bb51705524e3193e5c"


def config(path):
    return tomllib.loads(path.read_text(encoding="utf-8"))


def is_lean_flattened():
    return (LEAN / "Math/MUB/DitaTorus.lean").is_file()


def lean_file(module):
    name = Path(*module.split(".")).with_suffix(".lean")
    if is_lean_flattened():
        candidate = LEAN / "Math/MUB" / name
        if candidate.is_file():
            return candidate
        return None
    for base in (LEAN / "Math", LEAN / "Compatibility"):
        if (base / name).is_file():
            return base / name
    return None


def lean_modules(roots):
    found = {}
    queue = deque(roots)
    while queue:
        module = queue.popleft()
        if module in found:
            continue
        path = lean_file(module)
        if path is None:
            raise ValueError(f"missing local Lean module {module}")
        found[module] = path
        for line in path.read_text(encoding="utf-8").splitlines():
            match = re.match(r"^(?:(?:public|private|meta) )*import\s+(.*)", line)
            if match:
                for imported in match[1].split("--")[0].split():
                    if lean_file(imported) or imported.startswith(("MUB.", "Tfqm.")):
                        queue.append(imported)
    return found


def expected_rust_files():
    files = {}
    math_src = COVER / "src"
    if not math_src.is_dir():
        raise ValueError(f"missing canonical MUB src directory: {math_src}")
    for entry in sorted(math_src.iterdir()):
        if entry.is_dir():
            raise ValueError(f"unexpected nested directory under canonical src/: {entry}")
        if entry.suffix == ".rs":
            files[CODE / "rust" / entry.name] = entry
    math_fixtures = COVER / "tests/fixtures"
    for dirpath, dirnames, filenames in os.walk(math_fixtures):
        dirnames.sort()
        for filename in sorted(filenames):
            source = Path(dirpath) / filename
            rel = source.relative_to(math_fixtures)
            files[CODE / "tests/fixtures" / rel] = source
    files[CODE / "DESIGN.md"] = COVER / "DESIGN.md"
    for name in ("LICENSE", "seed-chart.json", "parent-phases.json", "tree.json", "leaves.tar"):
        files[HERE / "evidence/ct/b2312" / name] = (
            ROOT / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/mub6_classification/evidence/b2312" / name
        )
    records = ROOT / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/mub6_classification/evidence"
    for name in ("balls.tsv", "fourier-shell.json", "seed-summary.json", "jaswal-assembly-lists.zip"):
        files[HERE / "evidence/classification" / name] = records / name
    return files


def expected_files():
    files = expected_rust_files()
    standalone = HERE / "lean4"
    bridge = LEAN / "Math/MUB"
    if hashlib.sha256((bridge / "QuaternionicMUB6.lean").read_bytes()).hexdigest() != QUARTET_SHA:
        raise ValueError("the deposited QuaternionicMUB6 source digest differs")

    if is_lean_flattened():
        for entry in sorted(bridge.iterdir()):
            if entry.name in (".lake", "build"):
                continue
            if entry.is_dir():
                for _, _, fns in os.walk(entry):
                    if any(fn.endswith(".lean") for fn in fns):
                        raise ValueError(f"unexpected nested Lean folder under canonical MUB: {entry}")
            elif entry.suffix == ".lean":
                if not (standalone / entry.name).is_file():
                    raise ValueError(f"unregistered canonical module: {entry.relative_to(ROOT).as_posix()}")
                files[standalone / entry.name] = entry
        for name in (
            "lean-toolchain",
            "lake-manifest.json",
            "lakefile.toml",
            "v_eq_iu_compact_cover.json",
            "dita_torus_global_cover.json",
            "dita_torus_lean_slice.json",
        ):
            if (bridge / name).is_file():
                files[standalone / name] = bridge / name
        return files

    core = next(lib for lib in config(ROOT / "lakefile.toml")["lean_lib"] if lib["name"] == "MUB")
    roots = core["roots"]
    packages = config(bridge / "lakefile.toml")
    modules = lean_modules(roots + [m for lib in packages["lean_lib"] for m in lib["roots"]])
    for name, f in modules.items():
        files[standalone / Path(*name.split(".")).with_suffix(".lean")] = f
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        files[standalone / "MUB" / name] = bridge / name
    for binding in packages["input_file"]:
        name = binding["path"]
        files[standalone / "MUB" / name] = bridge / name
    for name in ("dita_torus_global_cover.json", "dita_torus_lean_slice.json"):
        files[standalone / "MUB" / name] = bridge / name
    files[standalone / "lean-toolchain"] = ROOT / "lean-toolchain"
    files[standalone / "lakefile.toml"] = (
        'name = "MUBStandalone"\ndefaultTargets = ["MUB"]\n\n[[lean_lib]]\nname = "MUB"\n'
        + "roots = [\n" + "".join(f"  {json.dumps(m)},\n" for m in roots) + "]\n"
        + "".join(
            f'\n[[lean_lib]]\nname = "{lib["name"]}"\nroots = {json.dumps(lib["roots"])}\n'
            for lib in config(ROOT / "lakefile.toml")["lean_lib"]
            if lib["name"] in ("MUBPairingSource", "MUBPairingImplementation")
        )
    ).encode()
    oracle = Path("MUB/Tests/CubeFibersOracle.lean")
    files[standalone / oracle] = LEAN / "Math" / oracle
    ref_bridge = bridge / "reference/MUB"
    ref_prefix = "fm/lean/Math/MUB/reference/MUB/"
    with (bridge / "source_map.tsv").open(encoding="utf-8", newline="") as stream:
        registered_refs = {
            Path(row["current_path"].removeprefix(ref_prefix))
            for row in csv.DictReader(stream, delimiter="\t")
            if row["current_path"].startswith(ref_prefix)
        }
    seen_refs = set()
    for dirpath, dirnames, filenames in os.walk(ref_bridge):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", "build"))
        for filename in sorted(filenames):
            if not filename.endswith(".lean"):
                continue
            source = Path(dirpath) / filename
            relative = source.relative_to(ref_bridge)
            if relative not in registered_refs:
                raise ValueError(f"unregistered canonical reference module: {source.relative_to(ROOT).as_posix()}")
            if standalone / "MUB" / relative in files:
                raise ValueError(f"reference module collides with active MUB module: {relative.as_posix()}")
            seen_refs.add(relative)
            files[standalone / "reference/MUB" / relative] = source
    missing_refs = sorted(p.as_posix() for p in (registered_refs - seen_refs))
    if missing_refs:
        raise ValueError(f"missing registered canonical reference module(s): {', '.join(missing_refs)}")
    return files


def check(write=False):
    files = expected_files()
    errors = []

    for forbidden_dir in (
        CODE / "crates",
        CODE / "docs",
        ROOT / "code/rust/sciences/physics/quantum_physics/mub",
        COVER / "n6_cover",
    ):
        if forbidden_dir.exists():
            errors.append(f"forbidden obsolete directory exists: {forbidden_dir.relative_to(ROOT)}")

    for dest, source in files.items():
        data = source if isinstance(source, bytes) else source.read_bytes()
        if dest.is_symlink():
            errors.append(f"standalone path is a symlink: {dest}")
        elif not dest.is_file() or dest.read_bytes() != data:
            if write:
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
            else:
                errors.append(f"missing or different: {dest.relative_to(HERE)}")

    for dirpath, dirnames, filenames in os.walk(CODE / "rust"):
        dirnames.sort()
        if dirnames:
            for d in dirnames:
                errors.append(f"unexpected subfolder in standalone code/rust: {d}")
        for filename in sorted(filenames):
            actual = Path(dirpath) / filename
            if actual not in files:
                errors.append(f"unregistered standalone rust file: {actual.relative_to(HERE)}")

    for dirpath, dirnames, filenames in os.walk(HERE / "lean4"):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", "build"))
        for filename in sorted(filenames):
            if not filename.endswith(".lean"):
                continue
            actual = Path(dirpath) / filename
            if actual not in files:
                errors.append(f"unregistered standalone module: {actual.relative_to(HERE)}")

    bridge = LEAN / "Math/MUB"
    registered_canonical = {
        src for src in files.values()
        if isinstance(src, Path) and src.suffix == ".lean" and src.is_relative_to(bridge)
    }
    for dirpath, dirnames, filenames in os.walk(bridge):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", "build"))
        for filename in sorted(filenames):
            if not filename.endswith(".lean"):
                continue
            actual = Path(dirpath) / filename
            if actual not in registered_canonical:
                errors.append(f"unregistered canonical module: {actual.relative_to(ROOT).as_posix()}")

    if errors:
        raise ValueError("\n".join(errors))
    return sum(p.suffix == ".lean" for p in files)


def check_dependencies(metadata, workspace):
    """Audit the resolved dependency graph, including transitive and target dependencies."""
    allowed = {"Apache-2.0", "MIT", "Zlib", "Unicode-3.0", "Unlicense", "0BSD"}
    for package in metadata["packages"]:
        license_terms = set(re.findall(r"[A-Za-z0-9.-]+", package["license"] or "")) - {"AND", "OR"}
        if not license_terms or license_terms - allowed:
            raise ValueError(f"unreviewed package license for {package['name']}: {package['license']}")
        if package["source"] is None:
            manifest = Path(package["manifest_path"])
            if not manifest.resolve().is_relative_to(workspace.resolve()) or package["license"] != "Apache-2.0":
                raise ValueError(f"invalid local dependency: {package['name']}")
    expected = {(workspace.resolve() / "Cargo.toml").resolve()}
    manifests = {package["id"]: Path(package["manifest_path"]).resolve() for package in metadata["packages"]}
    for field in ("workspace_members", "workspace_default_members"):
        if {manifests[member] for member in metadata[field]} != expected:
            raise ValueError(f"{field} must include exactly the single-package standalone crate")
    return len(metadata["packages"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh registered standalone files")
    parser.add_argument("--check-dependencies", action="store_true", help="check Cargo's locked offline graph")
    args = parser.parse_args()
    count = check(args.write)
    if args.check_dependencies:
        workspace = CODE
        metadata = subprocess.check_output(
            ["cargo", "metadata", "--offline", "--locked", "--format-version", "1"],
            cwd=workspace,
        )
        print(f"{check_dependencies(json.loads(metadata), workspace)} permissively licensed Cargo packages")
    print(f"{count} Lean modules, registered Rust verifiers and seed 2312 evidence match")
