#!/usr/bin/env python3
"""Install one verified F005 package into a clean shared checkout path."""

from __future__ import annotations

import argparse
import importlib.util
import re
import shutil
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
REL_ROOT = Path("omega_engine_atlas")
TOOL = REPO_ROOT / "omega_engine_atlas/_kits/paper_template/tools/rebuild_release.py"
SPEC = importlib.util.spec_from_file_location("canonical_release_install", TOOL)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"Cannot load release verifier: {TOOL}")
RELEASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(RELEASE)


def install(name: str, checkout: Path, *, replace_verified: bool = False) -> int:
    if not re.fullmatch(r"[a-z0-9_]+", name):
        raise ValueError(f"invalid package name: {name}")
    source = REPO_ROOT / REL_ROOT / name
    target = checkout.resolve() / REL_ROOT / name
    if not source.is_dir() or not target.is_dir() or target.is_symlink():
        raise ValueError("source and destination must be regular package directories")
    source_errors = RELEASE.validate(source)
    if source_errors:
        raise ValueError(f"source release failed validation: {source_errors}")
    status = subprocess.run(
        ["git", "status", "--porcelain", "--", str(REL_ROOT / name)],
        cwd=checkout, capture_output=True, text=True, check=True,
    ).stdout.strip()
    if status:
        if not replace_verified:
            raise ValueError(f"destination package has existing work; refusing to overwrite:\n{status}")
        target_errors = RELEASE.validate(target)
        if target_errors:
            raise ValueError(
                "destination has changed work that is not a verified release; "
                f"refusing to overwrite: {target_errors}\n{status}"
            )
        if RELEASE.archive_path(target).name != RELEASE.archive_path(source).name:
            raise ValueError("verified destination archive has a different release date")
    entries = RELEASE.read_manifest(source / "SHA256SUMS", source)
    count = 0
    for relative, digest in entries:
        source_file = RELEASE.safe_file(source, relative)
        target_file = RELEASE.safe_file(target, relative)
        if RELEASE.sha256_file(source_file) != digest:
            raise ValueError(f"source file changed since verification: {relative}")
        target_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source_file, target_file)
        count += 1
    sums = source / "SHA256SUMS"
    shutil.copyfile(sums, target / sums.name)
    new_archive = RELEASE.archive_path(source)
    for old in target.glob("*.zip"):
        if old.is_symlink() or not re.fullmatch(rf"{re.escape(name)}_\d{{4}}-\d{{2}}-\d{{2}}\.zip", old.name):
            raise ValueError(f"unexpected destination archive: {old}")
        if old.name != new_archive.name:
            old.unlink()
    shutil.copyfile(new_archive, target / new_archive.name)
    errors = RELEASE.validate(target)
    if errors:
        raise ValueError(f"installed release failed validation: {errors}")
    print(f"installed {name}: {count + 1} payload files and {new_archive.name}; manifest and ZIP agree")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("paper")
    parser.add_argument("checkout", type=Path)
    parser.add_argument(
        "--replace-verified", action="store_true",
        help="replace a previously verified release in a dirty destination package",
    )
    args = parser.parse_args()
    return install(args.paper, args.checkout, replace_verified=args.replace_verified)


if __name__ == "__main__":
    raise SystemExit(main())
