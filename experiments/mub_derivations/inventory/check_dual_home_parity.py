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
ROOT = HERE.parents[1]
LEAN = ROOT / "fm/lean"
COVER = ROOT / "code/rust/math/mub"
CODE = HERE / "code"
QUARTET_SHA = "7c1206f17cd9dacd0b9201e29088397254a8436dda6972bb51705524e3193e5c"


def config(path):
    return tomllib.loads(path.read_text(encoding="utf-8"))


def lean_file(module):
    name = Path(*module.split(".")).with_suffix(".lean")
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


def standalone_math_path(relative):
    name = relative.name
    if relative.suffix != ".rs":
        return Path("tests/fixtures") / name
    if name == "lib.rs":
        name = "mub_math.rs"
    elif name in ("cube_fibers_lean.rs", "interval_lean.rs", "published_deposit.rs"):
        name = "test_" + name
    elif name.startswith("quaternionic_") and name not in ("quaternionic_obstructions.rs", "quaternionic_quartet.rs"):
        name = name.removeprefix("quaternionic_")
    return Path("src") / name


def standalone_cover_path(relative):
    name = relative.name.removeprefix("n6_")
    name = {"cover_lib.rs": "mub_n6_cover_lib.rs", "cover_cli.rs": "mub_n6_cover.rs"}.get(name, name)
    return Path("src") / name


def standalone_math_source(source, relative):
    """Keep verifier arithmetic and assertions identical across their dependency namespaces."""
    data = source.read_text(encoding="utf-8")
    namespace = "omega_mub_math::arithmetic::" if standalone_math_path(relative).name.startswith("test_") else "crate::arithmetic::"
    for origin in ("engine_number_theory::", "engine_combinatorics::"):
        data = data.replace(origin, namespace)
    if relative.as_posix() == "lib.rs":
        data = data.replace("pub(crate) mod archive_io;", "pub mod arithmetic;\npub(crate) mod archive_io;")
        data = data.replace("pub mod jaswal_appendix_a2;", "pub mod jaswal_appendix_a2;\npub mod mub_gap_identities;")
    if relative.as_posix() == "interval_lean.rs":
        data = data.replace('.nth(4)\n        .unwrap();', '.nth(3)\n        .unwrap().join("lean4");')
    else:
        data = re.sub(r'(env!\("CARGO_MANIFEST_DIR"\)\)\s*\.ancestors\(\)\s*\.nth\()4(\))', r'\g<1>3\2', data)
    # Package-relative paths are three levels below the detached collection.
    data = data.replace("../../../../experiments/mub_derivations/", "../../../")
    data = re.sub(r'(\.join\(\s*")experiments/mub_derivations/', r'\1', data)
    data = data.replace("../../../../fm/lean/Math/MUB/", "../../../lean4/MUB/")
    data = data.replace("../../../../../lean-toolchain", "../../../../lean4/lean-toolchain")
    if relative == Path("quaternionic_obstructions.rs"):
        data = data.replace('#[path = "quaternionic_', '#[path = "')
    if relative == Path("ct_seed_geometry.rs"):
        data = re.sub(r'^#\[path = ".*?\.rs"\]\n', "", data, flags=re.MULTILINE)
    data = data.replace('include_str!("center_witness.txt")', 'include_str!("../tests/fixtures/center_witness.txt")')
    if relative == Path("cube_fibers_lean.rs"):
        data = data.replace('"cube_fibers_lean.tsv"', '"../tests/fixtures/cube_fibers_lean.tsv"')
        data = data.replace('"../../../lean4/', '"../../lean4/')
        data = data.replace('"../../../../lean-toolchain"', '"../../lean4/lean-toolchain"')
    return data.encode("utf-8")


def standalone_cover_source(source, relative):
    data = source.read_text(encoding="utf-8")
    data = data.replace('include_str!("dita_fourier_tile.json")', 'include_str!("../tests/fixtures/dita_fourier_tile.json")')
    data = data.replace('include_str!("DESIGN.md")', 'include_str!("../DESIGN.md")')
    data = data.replace("../../../../../fm/lean/Math/MUB/", "../../../lean4/MUB/")
    if relative.name != "n6_cover_lib.rs":
        return data.encode("utf-8")
    data = re.sub(r'^#\[path = "n6_.*?\.rs"\]\n', "", data, flags=re.MULTILINE)
    start = data.index('        let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"))')
    end = data.index('        let tok_a', start)
    data = data[:start] + '        let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../src");\n' + data[end:]
    start = data.index('        let mut scanned = 0usize;')
    audit = '''        for name in [
            "mub_n6_cover_lib.rs", "mub_n6_cover.rs", "cover_tree.rs", "dita_torus_global.rs",
            "dita_witness.rs", "fourier_quantitative.rs", "hadamard.rs", "interval.rs",
            "quartet_cover.rs", "tao_collar.rs",
        ] {
            let path = src_dir.join(name);
            let source = std::fs::read_to_string(&path).expect("cover source is readable");
            for token in forbidden {
                assert!(!source.contains(token), "forbidden token {token} in {}", path.display());
            }
        }
    }
}
'''
    return (data[:start] + audit).encode("utf-8")


def expected_files():
    standalone = HERE / "lean4"
    core = next(lib for lib in config(ROOT / "lakefile.toml")["lean_lib"] if lib["name"] == "MUB")
    roots = core["roots"]
    bridge = LEAN / "Math/MUB"
    packages = config(bridge / "lakefile.toml")
    modules = lean_modules(roots + [m for lib in packages["lean_lib"] for m in lib["roots"]])
    files = {standalone / Path(*name.split(".")).with_suffix(".lean"): f for name, f in modules.items()}
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        files[standalone / "MUB" / name] = bridge / name
    for binding in packages["input_file"]:
        name = binding["path"]
        files[standalone / "MUB" / name] = bridge / name
    # The Rust whole-domain test reads the global artifact. The Lean reflected
    # slice records constants from its companion slice in the registered source.
    for name in ("dita_torus_global_cover.json", "dita_torus_lean_slice.json"):
        files[standalone / "MUB" / name] = bridge / name
    files[standalone / "lean-toolchain"] = ROOT / "lean-toolchain"
    files[standalone / "lakefile.toml"] = (
        'name = "MUBStandalone"\ndefaultTargets = ["MUB"]\n\n[[lean_lib]]\nname = "MUB"\n'
        + "roots = [\n" + "".join(f"  {json.dumps(m)},\n" for m in roots) + "]\n"
        + "".join(f'\n[[lean_lib]]\nname = "{lib["name"]}"\nroots = {json.dumps(lib["roots"])}\n'
                  for lib in config(ROOT / "lakefile.toml")["lean_lib"]
                  if lib["name"] in ("MUBPairingSource", "MUBPairingImplementation"))).encode()
    if hashlib.sha256((bridge / "QuaternionicMUB6.lean").read_bytes()).hexdigest() != QUARTET_SHA:
        raise ValueError("the deposited QuaternionicMUB6 source digest differs")
    files[CODE / "DESIGN.md"] = COVER / "DESIGN.md"
    files[CODE / "tests/fixtures/dita_fourier_tile.json"] = COVER / "dita_fourier_tile.json"
    for name in ("LICENSE", "seed-chart.json", "parent-phases.json", "tree.json", "leaves.tar"):
        files[HERE / "evidence/ct/b2312" / name] = ROOT / "experiments/product_paper_ripper/mub6_classification/evidence/b2312" / name
    records = ROOT / "experiments/product_paper_ripper/mub6_classification/evidence"
    for name in ("balls.tsv", "fourier-shell.json", "seed-summary.json", "jaswal-assembly-lists.zip"):
        files[HERE / "evidence/classification" / name] = records / name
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
    registered_refs |= {
        Path("ForcedRays/CheckColors.lean"),
        Path("ForcedRays/CheckDirections.lean"),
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
    math = ROOT / "code/rust/math/mub"
    math_paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", str(math.relative_to(ROOT))], cwd=ROOT
    ).decode().split("\0")
    for name in math_paths:
        source = ROOT / name
        if source.suffix not in (".rs", ".txt", ".tsv"):
            continue
        if not source.is_file():
            raise ValueError(f"missing canonical MUB source: {name}")
        relative = source.relative_to(math)
        if source.name.startswith("n6_") and source.suffix == ".rs":
            files[CODE / standalone_cover_path(relative)] = standalone_cover_source(source, relative)
            continue
        target = CODE / standalone_math_path(relative)
        files[target] = standalone_math_source(source, relative) if source.suffix == ".rs" else source
    return files


def check(write=False):
    files = expected_files()
    errors = []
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
    members = config(workspace / "Cargo.toml")["workspace"]["members"]
    expected = {workspace.resolve() / member / "Cargo.toml" for member in members}
    manifests = {package["id"]: Path(package["manifest_path"]).resolve() for package in metadata["packages"]}
    for field in ("workspace_members", "workspace_default_members"):
        if {manifests[member] for member in metadata[field]} != expected:
            raise ValueError(f"{field} must include exactly the registered MUB crates")
    return len(metadata["packages"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh registered standalone files")
    parser.add_argument("--check-dependencies", action="store_true", help="check Cargo's locked offline graph")
    args = parser.parse_args()
    count = check(args.write)
    if args.check_dependencies:
        workspace = CODE
        metadata = subprocess.check_output(["cargo", "metadata", "--offline", "--locked", "--format-version", "1"],
                                           cwd=workspace)
        print(f"{check_dependencies(json.loads(metadata), workspace)} permissively licensed Cargo packages")
    print(f"{count} Lean modules, registered Rust verifiers and seed 2312 evidence match")
