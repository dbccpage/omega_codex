"""Export the classical-action manuscript and its replay inputs from an Omega Git commit."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

import yaml


ROOT = Path(__file__).resolve().parents[5]
PAPER = "atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action"
HISTORICAL_PAPER = "experiments/classical_action_waves"


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def members(revision, *directories):
    output = git("ls-tree", "-r", "-z", "--name-only", revision, "--", *directories)
    return set(output.decode("utf-8").strip("\0").split("\0")) if output else set()


def blob(revision, name):
    return git("cat-file", "blob", f"{revision}:{name}")


def replay_paths(revision, source_map):
    rust = source_map["rust"]
    dag = source_map["omega_dag"]
    paper = PurePosixPath(source_map["manuscript"]["map"]).parent
    paths = members(revision, str(paper), rust["crate"])
    paths.update((
        "LICENSE", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        rust["workspace"], str(PurePosixPath(rust["workspace"]).with_name("Cargo.lock")),
        dag["graph"], dag["supplemental_record"], dag["rust_replay_receipt"],
    ))
    paths.update(json.loads(blob(revision, dag["rust_replay_receipt"]))["input_sha256"])
    for record in dag["records"].values():
        paths.update(record[key] for key in ("derivation", "lean", "receipt", "rust") if key in record)
        receipt = json.loads(blob(revision, record["receipt"]))
        paths.update(receipt["direct_imports"])
        paths.update(receipt["import_closure"])
        if "cargo_test_target" in record:
            test = record["cargo_test_target"]
            package = test["package"]
            candidates = members(revision, f"code/rust/checks/{package}", f"code/rust/src/checks/{package}")
            matches = [PurePosixPath(p) for p in candidates if p.endswith(f"/tests/{test['target']}.rs")]
            if len(matches) != 1:
                raise ValueError(f"Expected one Cargo target for {test}")
            target = matches[0]
            paths.update((target.as_posix(), (target.parent.parent / "Cargo.toml").as_posix()))
    return paths


def write_entry(archive, name, content):
    info = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    info.compress_type = ZIP_DEFLATED
    archive.writestr(info, content)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True, help="Git commit containing this edition")
    parser.add_argument("--output", type=Path, required=True, help="Destination ZIP file")
    args = parser.parse_args()
    revision = git("rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}").decode().strip()
    maps = members(revision, f"{PAPER}/source_map.yaml", f"{HISTORICAL_PAPER}/source_map.yaml")
    if len(maps) != 1:
        raise ValueError(f"Expected one manuscript source map in {revision}")
    source_map = yaml.safe_load(blob(revision, maps.pop()))
    paths = replay_paths(revision, source_map)
    with tempfile.TemporaryFile() as stream:
        with ZipFile(stream, "w") as archive:
            archive.comment = revision.encode("ascii")
            hashes = {}
            for name in sorted(paths):
                data = blob(revision, name)
                hashes[name] = hashlib.sha256(data).hexdigest()
                write_entry(archive, name, data)
            manifest = {
                "format": "omega-classical-action-reproduction-v1",
                "edition": source_map["manuscript"]["version"],
                "omega_revision": revision,
                "rust_inputs_revision": source_map["roots"]["omega"]["rust_inputs_revision"],
                "instructions": source_map["manuscript"]["reproduction"],
                "sha256": hashes,
            }
            write_entry(archive, "REPRODUCTION.json", (json.dumps(manifest, indent=2) + "\n").encode())
        stream.seek(0)
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
        stream.seek(0)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        try:
            output = args.output.open("xb")
        except FileExistsError:
            with args.output.open("rb") as existing:
                if hashlib.file_digest(existing, "sha256").hexdigest() != digest:
                    raise ValueError(f"Different archive already exists at {args.output}") from None
        else:
            with output:
                shutil.copyfileobj(stream, output)
    print(f"{len(paths)} Git files from {revision}")
    print(f"SHA256 {digest}  {args.output.name}")


if __name__ == "__main__":
    main()
