#!/usr/bin/env python3
"""Run cargo tests only for crates impacted by candidate changes.

Part of release gate G5 and Local CI gate cargo_impacted_crate_tests_v1.
Derives changed crates from git diff, then runs:
    cargo test -j 1 --manifest-path omega_engine/crates_rs/Cargo.toml -p <crate>
in sequential batches of at most 3 crates without whole-workspace sweeps.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import tomllib

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_MANIFEST = REPO_ROOT / "omega_engine" / "crates_rs" / "Cargo.toml"
CRATES_DIR = REPO_ROOT / "omega_engine" / "crates_rs"

if __package__ in (None, ""):
    from host_tools import resolve_cargo_executable as _resolve_cargo
    from host_tools import resolve_git_executable as _resolve_git
else:
    from .host_tools import resolve_cargo_executable as _resolve_cargo
    from .host_tools import resolve_git_executable as _resolve_git


class ToolUnavailable(RuntimeError):
    """A host tool could not be resolved after PATH was removed."""


def normalize_path(path: str) -> str:
    p = path.replace("\\", "/").strip()
    return p.lstrip("./") if p.startswith("./") else p


def _diff_target(git_bin: str, base: str | None, head: str | None) -> str | None:
    if base and head:
        return f"{base}...{head}"
    if base:
        return base
    # Try origin/main, fallback to HEAD~1, fallback to working tree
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


def discover_crates_in_workspace(manifest_path: Path) -> dict[str, str]:
    """Map crate_name -> relative directory under omega_engine/crates_rs."""
    crates_map: dict[str, str] = {}
    if not manifest_path.is_file():
        return crates_map

    # Read member dirs from crates_rs
    crates_root = manifest_path.parent
    for item in crates_root.iterdir():
        if item.is_dir() and (item / "Cargo.toml").is_file():
            with (item / "Cargo.toml").open("rb") as source:
                crate_name = tomllib.load(source)["package"]["name"]
            if crate_name in crates_map:
                raise ValueError(f"duplicate Cargo package name: {crate_name}")
            crates_map[crate_name] = f"omega_engine/crates_rs/{item.name}"

    return crates_map


def find_impacted_crates(
    changed_paths: list[str], crates_map: dict[str, str]
) -> list[str]:
    """Identify which crates are impacted by changed paths."""
    impacted: set[str] = set()

    for path in changed_paths:
        norm = normalize_path(path)
        for crate_name, crate_rel_dir in crates_map.items():
            prefix = crate_rel_dir + "/"
            if norm == crate_rel_dir or norm.startswith(prefix):
                impacted.add(crate_name)

    return sorted(impacted)


def resolve_cargo_executable() -> Path | None:
    """Find cargo outside the audited tree after PATH has been removed."""

    return _resolve_cargo(REPO_ROOT)


def cargo_subprocess_environment(cargo_executable: Path) -> dict[str, str]:
    """Give the cargo proxy its bin dir and the Windows system directories.

    The inherited gate environment has no PATH. The proxy still needs its own
    directory and System32 so rustc can find the linker.
    """

    environment = dict(os.environ)
    parts = [str(cargo_executable.parent)]
    system_root = os.environ.get("SYSTEMROOT") or os.environ.get("SystemRoot")
    if system_root:
        parts.append(str(Path(system_root) / "System32"))
        parts.append(system_root)
    environment["PATH"] = os.pathsep.join(parts)
    if os.name == "nt":
        environment["PATHEXT"] = ".COM;.EXE;.BAT;.CMD"
    # A host-owned cache survives disposable exact-head worktrees. Cargo tracks
    # source/toolchain fingerprints; candidate flags cannot redirect this cache.
    environment["CARGO_TARGET_DIR"] = str(
        Path(tempfile.gettempdir()) / "omega-local-ci-cargo-v1"
    )
    environment["CARGO_PROFILE_DEV_DEBUG"] = "0"
    environment["CARGO_PROFILE_TEST_DEBUG"] = "0"
    environment["CARGO_INCREMENTAL"] = "0"
    return environment


def run_cargo_tests(
    manifest_path: Path, crates: list[str], batch_size: int = 3
) -> int:
    """Run cargo test in batches of at most batch_size crates."""
    if not crates:
        print("cargo_impacted_crate_tests: PASS (no impacted crates)")
        return 0

    cargo = resolve_cargo_executable()
    if cargo is None:
        print("cargo_impacted_crate_tests: FAIL (trusted cargo executable is unavailable)")
        return 127

    print(
        f"cargo_impacted_crate_tests: testing {len(crates)} impacted crate(s) "
        f"in batches of at most {batch_size}: {', '.join(crates)}"
    )

    for i in range(0, len(crates), batch_size):
        batch = crates[i : i + batch_size]
        cmd = [
            str(cargo),
            "test",
            "--locked",
            "--offline",
            "-j",
            "1",
            "--manifest-path",
            str(manifest_path),
        ]
        for c in batch:
            cmd.extend(["-p", c])

        print(f"Running batch: {' '.join(cmd)}")
        try:
            proc = subprocess.run(
                cmd,
                cwd=REPO_ROOT,
                env=cargo_subprocess_environment(cargo),
                check=False,
            )
        except OSError as error:
            print(f"cargo_impacted_crate_tests: FAIL ({error})")
            return 127
        if proc.returncode != 0:
            print(
                f"cargo_impacted_crate_tests: FAIL (exit {proc.returncode}) "
                f"on batch: {batch}"
            )
            return proc.returncode

    print("cargo_impacted_crate_tests: PASS (all impacted crates passed)")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--manifest-path",
        default=str(DEFAULT_MANIFEST),
        help="Path to workspace Cargo.toml",
    )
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
        "--crates",
        nargs="*",
        default=None,
        help="Explicit crates to test (bypasses path discovery)",
    )
    parser.add_argument(
        "--batch-size",
        type=int,
        default=3,
        help="Maximum number of crates per cargo test invocation",
    )

    args = parser.parse_args(argv)
    manifest = Path(args.manifest_path).resolve()

    if args.crates is not None:
        impacted = args.crates
    else:
        crates_map = discover_crates_in_workspace(manifest)
        if args.paths is not None:
            changed = args.paths
        else:
            try:
                changed = get_changed_paths(base=args.base, head=args.head)
            except ToolUnavailable as error:
                print(f"cargo_impacted_crate_tests: FAIL ({error})")
                return 127
        impacted = find_impacted_crates(changed, crates_map)

    return run_cargo_tests(manifest, impacted, batch_size=args.batch_size)


if __name__ == "__main__":
    sys.exit(main())
