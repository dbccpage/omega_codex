"""Check or reconstruct the M5 and c5735d7f source editions from a detached MUB tree."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile

PROJECT = Path(__file__).resolve().parents[1]
PREFIX = "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/"
PIN_PREFIX = "experiments/noah_invariant_systems_mub/"
PIN_MANIFEST = "efda826a0ebb9a7e60c5eddeaa89a3c4a4dbdfeb6b14eae964e51a064f148d3c"
M5_IDENTITIES = "3d74e92626050ea98a07ab8add4c875c6f2e1b4658f68f90ab3d2b75095bed37"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def relative(name, prefix):
    if not name.startswith(prefix):
        raise ValueError(f"Unexpected path {name}")
    path = Path(name[len(prefix):])
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"Invalid relative path {name}")
    return path


def current_path(name):
    if name == PREFIX.rstrip("/"):
        return PROJECT
    path = PROJECT / relative(name, PREFIX)
    if not path.resolve().is_relative_to(PROJECT):
        raise ValueError(f"Source outside the collection: {name}")
    return path


def validate_file(path, sha, size):
    if not path.is_file() or path.stat().st_size != size or file_digest(path) != sha:
        raise ValueError(f"Size or SHA-256 differs: {path} (expected {sha})")


def preserved_original(pin):
    suffix = Path(pin["repository_path"]).suffix.lower()
    kind = suffix[1:] if suffix else "none"
    return PROJECT / "archive/originals" / kind / f"{pin['sha256']}{suffix}"


def load_editions():
    rows = [json.loads(line) for line in (PROJECT / "documentation/monograph_disposition.jsonl").read_bytes().splitlines()]
    identities = sorted((r["path"], r["git_mode"], r["git_blob"], r["sha256"], r["bytes"]) for r in rows)
    if digest(json.dumps(identities, ensure_ascii=False, separators=(",", ":")).encode()) != M5_IDENTITIES:
        raise ValueError("Original M5 paths, modes or blob identities changed")
    manifest = PROJECT / "archive/source_manifest.tsv"
    if file_digest(manifest) != PIN_MANIFEST:
        raise ValueError("Historical PIN manifest changed")
    with manifest.open(encoding="utf-8", newline="") as stream:
        pinned = list(csv.DictReader(stream, delimiter="\t"))
    if sum(r["pinned_manifest_rows"] for r in rows) != len(pinned):
        raise ValueError("PIN and M5 row counts disagree")
    return {relative(r["path"], PREFIX): r for r in rows}, pinned


def pin_owner(path, rows):
    # PIN predates directory and file alias consolidation. Resolve those aliases
    # in the recorded M5 edition, independently of host symlink support.
    for parent in (path, *path.parents):
        row = rows.get(parent)
        if row and row["entry_type"] == "symlink":
            target = Path(os.path.normpath(parent.parent / row["symlink_target"]))
            return pin_owner(target / path.relative_to(parent), rows)
    return rows[path]


def recover(edition, out=None):
    rows, pinned = load_editions()
    unique = set()
    for name, row in rows.items():
        target = current_path(row["current_path"])
        if not target.exists():
            raise ValueError(f"Missing current path for {name}: {target}")
        if "original_bytes_path" in row and file_digest(target) != row["current_sha256"]:
            raise ValueError(f"Current working edition differs: {target}")
        if row["previous_paths"] != [row["path"]]:
            raise ValueError(f"Inconsistent previous path for {name}")
        original = current_path(row.get("original_bytes_path", row["current_path"]))
        dest = out / name if out and edition == "m5" else None
        if dest:
            dest.parent.mkdir(parents=True, exist_ok=True)
        if row["entry_type"] == "symlink":
            link = row["symlink_target"]
            if digest(os.fsencode(link)) != row["sha256"]:
                raise ValueError(f"Changed link text for {name}")
            if row["target_sha256"] and file_digest(target) != row["target_sha256"]:
                raise ValueError(f"Changed link destination for {name}")
            if dest:
                dest.symlink_to(link, target_is_directory=target.is_dir())
        else:
            validate_file(original, row["sha256"], row["bytes"])
            if row["storage"] == "git-lfs":
                pointer = (f"version https://git-lfs.github.com/spec/v1\noid sha256:{row['sha256']}\n"
                           f"size {row['bytes']}\n").encode()
                if digest(pointer) != row["git_lfs_pointer_sha256"]:
                    raise ValueError(f"Changed LFS pointer for {name}")
            if dest:
                shutil.copyfile(original, dest)
                dest.chmod(int(row["git_mode"], 8) & 0o777)
        unique.add(row["sha256"])

    for pin in pinned:
        name = relative(pin["repository_path"], PIN_PREFIX)
        owner = pin_owner(name, rows)
        source = current_path(owner.get("original_bytes_path", owner["current_path"]))
        dest = out / name if out and edition == "pin" else None
        if dest:
            dest.parent.mkdir(parents=True, exist_ok=True)
        if pin["sha256"] == owner["sha256"]:
            if dest:
                shutil.copyfile(source, dest)
            continue
        # The two imports differ in line endings. Accept a conversion only if
        # it reproduces the digest of this particular historical file.
        lf = source.read_bytes().replace(b"\r\n", b"\n")
        for data in (lf, lf.replace(b"\n", b"\r\n")):
            if len(data) == int(pin["bytes"]) and digest(data) == pin["sha256"]:
                if dest:
                    dest.write_bytes(data)
                break
        else:
            preserved = preserved_original(pin)
            validate_file(preserved, pin["sha256"], int(pin["bytes"]))
            if dest:
                shutil.copyfile(preserved, dest)

    return {"m5_paths": len(rows), "m5_unique_sha256": len(unique), "pin_paths": len(pinned),
            "pin_unique_sha256": len({p["sha256"] for p in pinned}), "lost_unique_blobs": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reconstruct", type=Path, metavar="NEW_DIRECTORY")
    parser.add_argument("--edition", choices=("pin", "m5"), default="m5")
    args = parser.parse_args()
    if args.reconstruct is None:
        result = recover(args.edition)
    else:
        dest = args.reconstruct.absolute()
        if dest.exists() or dest.is_symlink():
            parser.error("reconstruction needs a new directory")
        with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
            root = Path(tmp) / "tree"
            result = recover(args.edition, root)
            root.rename(dest)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
