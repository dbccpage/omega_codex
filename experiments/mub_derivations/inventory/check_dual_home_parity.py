"""Check the standalone packages against the registered canonical MUB sources."""
import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
LEAN = ROOT / "fm/lean"
MATH = ROOT / "code/rust/math/mub"
QUARTET_SHA = "7c1206f17cd9dacd0b9201e29088397254a8436dda6972bb51705524e3193e5c"


def config(path):
    return tomllib.loads(path.read_text(encoding="utf-8"))


def lean_file(module):
    name = Path(*module.split(".")).with_suffix(".lean")
    for base in (LEAN, LEAN / "Compatibility"):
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


def standalone_math_source(source, relative):
    """Keep verifier arithmetic and assertions identical across their dependency namespaces."""
    data = source.read_text(encoding="utf-8")
    namespace = "omega_mub_math::arithmetic::" if relative.stem in {"cube_fibers_lean", "interval_lean", "published_deposit"} else "crate::arithmetic::"
    for origin in ("engine_number_theory::", "engine_combinatorics::"):
        data = data.replace(origin, namespace)
    if relative.as_posix() == "lib.rs":
        data = data.replace("pub(crate) mod archive_io;", "pub mod arithmetic;\npub(crate) mod archive_io;")
    if relative.as_posix() == "interval_lean.rs":
        data = data.replace('.nth(4)\n        .unwrap();', '.nth(3)\n        .unwrap().join("lean4");')
    else:
        data = re.sub(r'(env!\("CARGO_MANIFEST_DIR"\)\)\s*\.ancestors\(\)\s*\.nth\()4(\))', r'\g<1>3\2', data)
    # Package-relative paths are three levels below the detached collection.
    data = data.replace("../../../../experiments/mub_derivations/", "../../../")
    data = re.sub(r'(\.join\(\s*")experiments/mub_derivations/', r'\1', data)
    data = data.replace("../../../../fm/lean/MUB/", "../../../lean4/MUB/")
    data = data.replace("../../../../lean-toolchain", "../../../lean4/lean-toolchain")
    return data.encode("utf-8")


def expected_files():
    standalone = HERE / "lean4"
    core = next(lib for lib in config(ROOT / "lakefile.toml")["lean_lib"] if lib["name"] == "MUB")
    roots = core["roots"]
    bridge = LEAN / "MUB"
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
    cover_home = HERE / "code/rust/mub_n6_cover"
    manifest = (MATH / "n6_cover/Cargo.toml").read_text(encoding="utf-8")
    files[cover_home / "Cargo.toml"] = manifest.replace('path = "../n6_', 'path = "n6_').encode()
    for source in [MATH / "DESIGN.md", MATH / "dita_fourier_tile.json", *MATH.glob("n6_*.rs")]:
        files[cover_home / source.name] = source
    for name in ("LICENSE", "seed-chart.json", "parent-phases.json", "tree.json", "leaves.tar"):
        files[HERE / "evidence/ct/b2312" / name] = ROOT / "experiments/product_paper_ripper/mub6_classification/evidence/b2312" / name
    records = ROOT / "experiments/product_paper_ripper/mub6_classification/evidence"
    for name in ("balls.tsv", "fourier-shell.json", "seed-summary.json", "jaswal-assembly-lists.zip"):
        files[HERE / "evidence/classification" / name] = records / name
    oracle = Path("MUB/Tests/CubeFibersOracle.lean")
    files[standalone / oracle] = LEAN / oracle
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "fm/lean/MUB"], cwd=ROOT).decode().split("\0")
    for name in tracked:
        if not name.endswith(".lean"):
            continue
        source = ROOT / name
        relative = source.relative_to(bridge)
        if standalone / "MUB" / relative not in files:
            files[standalone / "reference/MUB" / relative] = source
    for source in MATH.iterdir():
        if source.name.startswith("n6_"):
            continue
        if source.is_file() and source.suffix in (".rs", ".txt", ".tsv"):
            relative = source.relative_to(MATH)
            target = HERE / "code/rust/mub_math" / relative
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
    for actual in (HERE / "lean4").rglob("*.lean"):
        if ".lake" not in actual.parts and actual not in files:
            errors.append(f"unregistered standalone module: {actual.relative_to(HERE)}")
    cover_home = HERE / "code/rust/mub_n6_cover"
    for actual in cover_home.rglob("*"):
        if "target" in actual.relative_to(cover_home).parts:
            continue
        if actual.is_file() and actual.suffix in (".rs", ".json") and actual not in files:
            errors.append(f"extra standalone cover file: {actual.relative_to(HERE)}")
    math_home = HERE / "code/rust/mub_math"
    for actual in math_home.rglob("*.rs"):
        if actual not in files and actual != math_home / "arithmetic.rs":
            errors.append(f"unregistered standalone Rust source: {actual.relative_to(HERE)}")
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
    expected = {workspace.resolve() / name / "Cargo.toml" for name in ("mub_math", "mub_n6_cover", "omega-comparison")}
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
        workspace = HERE / "code/rust"
        metadata = subprocess.check_output(["cargo", "metadata", "--offline", "--locked", "--format-version", "1"],
                                           cwd=workspace)
        print(f"{check_dependencies(json.loads(metadata), workspace)} permissively licensed Cargo packages")
    print(f"{count} Lean modules, registered Rust verifiers and seed 2312 evidence match")
