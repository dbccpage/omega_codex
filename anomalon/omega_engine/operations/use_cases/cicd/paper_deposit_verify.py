#!/usr/bin/env python3
"""Run deposit verification for paper packages touched by candidate changes.

Part of release gate G3 and Local CI gate paper_deposit_verify_v1.
For each deposit package touched by candidate diffs (or specified explicitly), runs:
    python verify_deposit.py
with cwd set to the package directory.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

from anomalon.omega_engine.operations.infrastructure.cicd.codex_research_root import (
    checkout_root,
    papers_root,
)

REPO_ROOT = checkout_root() or Path(__file__).resolve().parents[5]
PAPERS_ROOT = papers_root() or (REPO_ROOT / "atlas" / "papers")

if __package__ in (None, ""):
    from host_tools import resolve_git_executable as _resolve_git
else:
    from .host_tools import resolve_git_executable as _resolve_git


class ToolUnavailable(RuntimeError):
    """Git could not be resolved after PATH was removed."""


def normalize_path(path: str) -> str:
    p = path.replace("\\", "/").strip()
    return p.lstrip("./") if p.startswith("./") else p


def _diff_target(git_bin: str, base: str | None, head: str | None) -> str | None:
    if base and head:
        return f"{base}...{head}"
    if base:
        return base
    for candidate in ("origin/main...HEAD", "HEAD~1...HEAD", "HEAD"):
        chk = subprocess.run(
            [git_bin, "rev-parse", "--verify", candidate.split("...")[0]],
            cwd=REPO_ROOT,
            capture_output=True,
            check=False,
        )
        if chk.returncode == 0:
            return candidate
    return None


def _add_diff_names(git_bin: str, cmd: list[str], changed: set[str]) -> None:
    res = subprocess.run(
        cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False
    )
    if res.returncode != 0:
        return
    for line in res.stdout.splitlines():
        norm = normalize_path(line)
        if norm:
            changed.add(norm)


def get_changed_paths(base: str | None = None, head: str | None = None) -> list[str]:
    """Collect repository-relative changed paths using git."""
    git = _resolve_git(REPO_ROOT)
    if git is None:
        raise ToolUnavailable("trusted git executable is unavailable")
    git_bin = str(git)
    changed: set[str] = set()
    diff_target = _diff_target(git_bin, base, head)
    cmds = []
    if diff_target:
        cmds.append([git_bin, "diff", "--name-only", diff_target])
    cmds.append([git_bin, "diff", "--name-only", "--cached"])
    cmds.append([git_bin, "diff", "--name-only"])
    for cmd in cmds:
        _add_diff_names(git_bin, cmd, changed)
    return sorted(changed)


def discover_deposit_packages() -> dict[str, Path]:
    """Find all directories containing verify_deposit.py across the repository."""
    packages: dict[str, Path] = {}
    for verifier in PAPERS_ROOT.rglob("verify_deposit.py"):
        pkg_dir = verifier.parent
        try:
            rel = normalize_path(str(pkg_dir.relative_to(REPO_ROOT)))
            packages[rel] = pkg_dir
        except ValueError:
            continue
    return packages


def find_touched_packages(
    changed_paths: list[str], packages: dict[str, Path]
) -> list[tuple[str, Path]]:
    """Determine which deposit packages are touched by the changed paths."""
    touched: dict[str, Path] = {}
    for path in changed_paths:
        norm = normalize_path(path)
        for pkg_rel, pkg_path in packages.items():
            prefix = pkg_rel + "/"
            if norm == pkg_rel or norm.startswith(prefix):
                touched[pkg_rel] = pkg_path

    return sorted(touched.items(), key=lambda item: item[0])


def verify_packages(packages: list[tuple[str, Path]]) -> int:
    if not packages:
        print("paper_deposit_verify: PASS (no deposit packages touched)")
        return 0

    print(f"paper_deposit_verify: verifying {len(packages)} deposit package(s)...")

    for pkg_rel, pkg_path in packages:
        print(f"--- Verifying deposit package: {pkg_rel} ---")
        cmd = [sys.executable, "-B", "verify_deposit.py"]
        proc = subprocess.run(cmd, cwd=pkg_path, check=False)
        if proc.returncode != 0:
            print(
                f"paper_deposit_verify: FAIL (exit {proc.returncode}) on package: {pkg_rel}"
            )
            return proc.returncode

    print(f"paper_deposit_verify: PASS (all {len(packages)} deposit packages verified)")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--base",
        default=None,
        help="Base git reference to diff against",
    )
    parser.add_argument(
        "--head",
        default=None,
        help="Head git reference to diff against",
    )
    parser.add_argument(
        "--paths",
        nargs="*",
        default=None,
        help="Explicit changed paths (bypasses git diff)",
    )
    parser.add_argument(
        "--packages",
        nargs="*",
        default=None,
        help="Explicit deposit package paths to verify",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Verify all deposit packages in the repository",
    )

    args = parser.parse_args(argv)
    all_packages = discover_deposit_packages()

    if args.all:
        selected = sorted(all_packages.items(), key=lambda item: item[0])
    elif args.packages is not None:
        selected = []
        for p in args.packages:
            norm = normalize_path(p)
            pkg_path = REPO_ROOT / norm
            if (pkg_path / "verify_deposit.py").is_file():
                selected.append((norm, pkg_path))
            else:
                print(f"paper_deposit_verify: ERROR ({norm} has no verify_deposit.py)")
                return 1
    else:
        if args.paths is not None:
            changed = args.paths
        else:
            try:
                changed = get_changed_paths(base=args.base, head=args.head)
            except ToolUnavailable as error:
                print(f"paper_deposit_verify: FAIL ({error})")
                return 127
        selected = find_touched_packages(changed, all_packages)

    return verify_packages(selected)


if __name__ == "__main__":
    sys.exit(main())
