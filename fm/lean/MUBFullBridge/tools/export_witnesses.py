"""Build the Rust witness extractor from the commit that produced the deposit.

    python3 tools/export_witnesses.py /tmp/mub-witness-export
    /tmp/mub-witness-export certs/v_eq_iu_compact_cover.json 0 0 2 derived > cells.jsonl

The arguments after the deposit are arc (0–7 or all), start, count (or all),
and base/derived. With all arcs, start and count index the concatenated
deposit order. Every output line is one complete independently replayed cell.
"""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

REVISION = "177c6ee5b2a08698a94d2f17d5f92861bf8efade"
MUB = "code/rust/math/mub"
DEPS = {"engine_number_theory", "flate2", "num_bigint", "num_rational", "num_traits", "serde", "sha2"}
HERE = Path(__file__).resolve().parent


def run(args, cwd):
    return subprocess.check_output(args, cwd=cwd)


def extract_sources(root, build):
    listed = run(["git", "ls-tree", "--name-only", "-r", f"{REVISION}:{MUB}/quaternionic_obstructions"], root)
    paths = [Path("archive_io.rs"), Path("quaternionic_quartet.rs")]
    paths.extend(Path("quaternionic_obstructions") / name
                 for name in listed.decode().splitlines() if name.endswith(".rs"))
    for path in paths:
        target = build / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(run(["git", "show", f"{REVISION}:{MUB}/{path.as_posix()}"], root))
    adapter = build / "quaternionic_obstructions" / "circles_compact_cover.rs"
    with adapter.open("ab") as f:
        f.write(b'\n#[path = "witness_export.rs"] pub(crate) mod witness_export;\n')
    (adapter.parent / "witness_export.rs").write_bytes((HERE / "witness_export.rs").read_bytes())
    (build / "main.rs").write_text(
        "mod archive_io;\nmod quaternionic_quartet;\nmod quaternionic_obstructions;\n"
        "fn main() -> Result<(), String> {\n"
        "    quaternionic_obstructions::circles_compact_cover::witness_export::run()\n}\n",
        encoding="utf-8",
    )


def dependency_libraries(root):
    for p in ("code/rust/Cargo.lock", f"{MUB}/Cargo.toml"):
        if run(["git", "show", f"{REVISION}:{p}"], root) != (root / p).read_bytes():
            raise SystemExit(f"Rust dependency input differs from the deposit revision: {p}")
    messages = run([
        "cargo", "build", "--release", "--locked", "--offline",
        "--manifest-path", "code/rust/Cargo.toml", "-p", "omega_mub_math",
        "--lib", "--message-format=json",
    ], root)
    libraries = {}
    search = set()
    local_inputs = {"code/rust/Cargo.toml"}
    for line in messages.splitlines():
        item = json.loads(line)
        if item.get("reason") != "compiler-artifact":
            continue
        name = item["target"]["name"]
        manifest = Path(item["manifest_path"])
        if manifest.is_relative_to(root) and name != "omega_mub_math":
            local_inputs.add(manifest.parent.relative_to(root).as_posix())
        for filename in item["filenames"]:
            path = Path(filename)
            if path.suffix in {".rlib", ".rmeta", ".so", ".dylib", ".dll"}:
                search.add(path.parent)
            if name in DEPS and path.suffix == ".rlib":
                if name in libraries and path != libraries[name]:
                    raise SystemExit(f"Ambiguous locked dependency: {name}")
                libraries[name] = path
    changed = run(["git", "diff", "--name-only", REVISION, "--", *sorted(local_inputs)], root)
    if changed:
        raise SystemExit("Workspace dependency inputs differ from the deposit revision:\n" + changed.decode())
    if libraries.keys() != DEPS:
        raise SystemExit(f"Missing compiled dependency libraries: {sorted(DEPS - libraries.keys())}")
    return libraries, search


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    root = Path(run(["git", "rev-parse", "--show-toplevel"], HERE).decode().strip())
    libraries, search = dependency_libraries(root)
    with tempfile.TemporaryDirectory() as directory:
        build = Path(directory)
        extract_sources(root, build)
        command = ["rustc", "--edition=2021", "-C", "opt-level=3", "-A", "dead_code"]
        for parent in sorted(search):
            command.extend(["-L", f"dependency={parent}"])
        for name, path in sorted(libraries.items()):
            command.extend(["--extern", f"{name}={path}"])
        command.extend(["main.rs", "-o", str(args.binary.resolve())])
        subprocess.run(command, cwd=build, check=True)


if __name__ == "__main__":
    main()
