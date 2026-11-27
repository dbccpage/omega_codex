"""Verify this publication's recorded Git objects and declared change scope.

This checks byte custody and path accounting at an exact revision. It does not
establish compilation, mathematical correctness, coverage, or receipt promotion.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
META = "code/rust/physics_inventory/publication_manifest.json"


def git(*args: str, data: bytes | None = None) -> bytes:
    return subprocess.check_output(["git", "-C", str(ROOT), *args], input=data)


def checked_path(value: str) -> str:
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or path.as_posix() != value:
        raise ValueError("noncanonical repository path: " + value)
    return value


def tree(ref: str, scopes: list[str], index: bool) -> dict[str, str]:
    result = {}
    if index:
        raw = git("ls-files", "--stage", "-z", "--", *scopes)
        for item in raw.split(b"\0"):
            if not item:
                continue
            header, name = item.split(b"\t", 1)
            mode, oid, stage = header.decode().split()
            if stage != "0":
                raise ValueError("unmerged index entry: " + name.decode())
            result[name.decode()] = oid
    else:
        raw = git("ls-tree", "-r", "-z", ref, "--", *scopes)
        for item in raw.split(b"\0"):
            if not item:
                continue
            header, name = item.split(b"\t", 1)
            mode, kind, oid = header.decode().split()
            if kind == "blob":
                result[name.decode()] = oid
    return result


def blobs(oids: set[str]) -> dict[str, bytes]:
    ordered = sorted(oids)
    raw = git("cat-file", "--batch", data=("\n".join(ordered) + "\n").encode())
    stream = io.BytesIO(raw)
    result = {}
    for expected in ordered:
        header = stream.readline().decode().split()
        if len(header) != 3 or header[0] != expected or header[1] != "blob":
            raise ValueError("missing or unexpected Git object: " + expected)
        size = int(header[2])
        value = stream.read(size)
        if len(value) != size or stream.read(1) != b"\n":
            raise ValueError("truncated Git object: " + expected)
        result[expected] = value
    return result


def load_json(ref: str, path: str, index: bool) -> dict:
    spec = ":" + path if index else ref + ":" + path
    return json.loads(git("show", spec))


def verify(args: argparse.Namespace) -> dict:
    if args.ref.startswith("-"):
        raise ValueError("invalid revision")
    meta = (
        json.loads(Path(args.manifest).read_text())
        if args.manifest
        else load_json(args.ref, META, args.index)
    )
    records_path = checked_path(meta["records_path"])
    if args.records:
        records_data = Path(args.records).read_bytes()
    else:
        spec = ":" + records_path if args.index else args.ref + ":" + records_path
        records_data = git("show", spec)
    rows = [json.loads(line) for line in records_data.splitlines()]
    if len(rows) != meta["record_count"]:
        raise ValueError("publication record count mismatch")
    scopes = ["code/rust", "governance/policy.json", "governance/rust/math_ownership"]
    scopes.extend(checked_path(p) for p in meta["extra_source_paths"])
    before = tree(meta["base_revision"], scopes, False)
    after = tree(args.ref, scopes, args.index)
    objects = blobs(
        {row[key] for row in rows for key in ("before_git_blob", "after_git_blob") if row[key]}
    )
    errors = []
    sources = set()
    targets = set()
    expected_paths = set(meta["metadata_paths"])
    for row in rows:
        source = row["source"]
        target = checked_path(row["target"])
        if target in targets:
            errors.append("duplicate target: " + target)
        targets.add(target)
        expected_paths.add(target)
        if source is not None:
            source = checked_path(source)
            if source in sources:
                errors.append("duplicate source: " + source)
            sources.add(source)
            expected_paths.add(source)
            if before.get(source) != row["before_git_blob"]:
                errors.append("base identity: " + source)
            else:
                digest = hashlib.sha256(objects[row["before_git_blob"]]).hexdigest()
                if digest != row["before_sha256"]:
                    errors.append("base digest: " + source)
        if after.get(target) != row["after_git_blob"]:
            errors.append("candidate identity: " + target)
        else:
            digest = hashlib.sha256(objects[row["after_git_blob"]]).hexdigest()
            if digest != row["after_sha256"]:
                errors.append("candidate digest: " + target)
        if source and source != target and source in after:
            errors.append("old source remains: " + source)
    forbidden = [
        path for path in after
        if path.startswith("code/rust/") and "src" in PurePosixPath(path).parts[2:]
    ]
    errors.extend("remaining src directory: " + path for path in forbidden)
    command = ["diff", "--no-renames", "--name-only", "-z"]
    if args.index:
        command.extend(["--cached", meta["base_revision"], "--"])
    else:
        command.extend([meta["base_revision"], args.ref, "--"])
    changed = {p.decode() for p in git(*command).split(b"\0") if p}
    if changed != expected_paths:
        errors.extend("unexpected changed path: " + p for p in sorted(changed - expected_paths))
        errors.extend("missing declared change: " + p for p in sorted(expected_paths - changed))
    if errors:
        raise ValueError("\n".join(errors[:40]))
    return {
        "status": "passed",
        "base_revision": meta["base_revision"],
        "candidate": "index" if args.index else args.ref,
        "records": len(rows),
        "relocated_files": sum(r["source"] is not None and r["source"] != r["target"] for r in rows),
        "metadata_paths": len(meta["metadata_paths"]),
        "changed_paths": len(changed),
        "remaining_src_paths": 0,
        "limits": "Git byte custody and declared path scope; compilation and coverage are separate.",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--index", action="store_true")
    parser.add_argument("--manifest")
    parser.add_argument("--records")
    args = parser.parse_args()
    try:
        print(json.dumps(verify(args), indent=2))
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as error:
        print(json.dumps({"status": "failed", "error": str(error)}, indent=2))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
