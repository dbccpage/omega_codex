#!/usr/bin/env python3
"""Execute commands declared in RUNBOOK.md files.

Part of release gate G4 and Local CI gate runbook_execution_v1.
Discovers each surface's RUNBOOK.md under ``_docs`` or education documentation
and executes its declared verification
commands exactly as written from the repository root.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parents[3]

if __package__ in (None, ""):
    from host_tools import (
        ensure_symbol_game_host,
        resolve_cargo_executable,
        shared_cargo_target_dir,
    )
else:
    from .host_tools import (
        ensure_symbol_game_host,
        resolve_cargo_executable,
        shared_cargo_target_dir,
    )


def normalize_cmd_for_platform(cmd_str: str) -> list[str]:
    """Map POSIX runbook command tokens to local platform equivalents where needed."""
    parts = shlex.split(cmd_str, posix=False)
    # Clean up outer quotes
    parts = [p.strip('"\'') for p in parts]

    # Map .venv/bin/python -> sys.executable if .venv/bin/python is not directly executable
    if parts and parts[0] == ".venv/bin/python":
        venv_python = REPO_ROOT / ".venv" / "bin" / "python"
        if not venv_python.is_file():
            win_venv = REPO_ROOT / ".venv" / "Scripts" / "python.exe"
            if win_venv.is_file():
                parts[0] = str(win_venv)
            else:
                parts[0] = sys.executable

    return parts


def parse_runbook_commands(runbook_path: Path) -> list[tuple[str, str]]:
    """Extract runnable commands from markdown code blocks in RUNBOOK.md.

    Returns list of (section_title, command_str).
    """
    text = runbook_path.read_text(encoding="utf-8")
    lines = text.splitlines()

    commands: list[tuple[str, str]] = []
    current_section = "General"
    in_code_block = False
    block_type = ""

    for line in lines:
        stripped = line.strip()
        if stripped.startswith("## "):
            current_section = stripped[3:].strip()
            continue

        if stripped.startswith("```"):
            if in_code_block:
                in_code_block = False
                block_type = ""
            else:
                in_code_block = True
                block_type = stripped[3:].strip()
            continue

        if in_code_block and block_type in ("bash", "sh", ""):
            # Skip comments and empty lines
            if stripped and not stripped.startswith("#"):
                commands.append((current_section, stripped))

    return commands



_RUNBOOK_GLOBS = (
    "**/_docs/RUNBOOK.md",
    "omega_engine_education/documentation/**/RUNBOOK.md",
)


def discover_runbooks() -> list[Path]:
    """Find RUNBOOK.md files under ``_docs`` and education documentation."""
    found: set[Path] = set()
    for pattern in _RUNBOOK_GLOBS:
        for path in REPO_ROOT.glob(pattern):
            if path.is_file():
                found.add(path)
    return sorted(found)


def command_environment() -> dict[str, str]:
    """PATH-less local CI still has to find cargo, rustc, and the linker."""

    environment = dict(os.environ)
    parts: list[str] = []
    cargo = resolve_cargo_executable(REPO_ROOT)
    if cargo is not None:
        parts.append(str(cargo.parent))
    system_root = os.environ.get("SYSTEMROOT") or os.environ.get("SystemRoot")
    if system_root:
        parts.append(str(Path(system_root) / "System32"))
        parts.append(system_root)
    if parts:
        environment["PATH"] = os.pathsep.join(parts)
    if os.name == "nt":
        environment["PATHEXT"] = ".COM;.EXE;.BAT;.CMD"
    environment["CARGO_TARGET_DIR"] = str(shared_cargo_target_dir())
    return environment


def rewrite_host_tools(cmd: list[str]) -> list[str]:
    if not cmd or cmd[0] != "cargo":
        return cmd
    cargo = resolve_cargo_executable(REPO_ROOT)
    if cargo is None:
        return cmd
    return [str(cargo), *cmd[1:]]


def execute_runbook(runbook_path: Path) -> int:
    try:
        rel_path = runbook_path.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        rel_path = str(runbook_path)
    print(f"runbook_execution: processing {rel_path}...")
    commands = parse_runbook_commands(runbook_path)
    if not commands:
        print(f"runbook_execution: warning: no commands found in {rel_path}")
        return 0

    executed = 0
    for section, cmd_str in commands:
        # Section 1 is one-time checkout bootstrap
        if "Bootstrap" in section:
            print(f"  [skip bootstrap] {cmd_str}")
            continue

        print(f"  [{section}] running: {cmd_str}")
        cmd = rewrite_host_tools(normalize_cmd_for_platform(cmd_str))
        proc = subprocess.run(
            cmd, cwd=REPO_ROOT, env=command_environment(), check=False
        )
        if proc.returncode != 0:
            print(
                f"runbook_execution: FAIL (command exited {proc.returncode}):\n"
                f"  Section: {section}\n"
                f"  Command: {cmd_str}"
            )
            return proc.returncode
        executed += 1

    print(f"runbook_execution: PASS ({executed} command(s) verified for {rel_path})")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--runbook",
        default=None,
        help="Path to specific RUNBOOK.md to execute",
    )
    args = parser.parse_args(argv)
    binary = ensure_symbol_game_host(REPO_ROOT)
    if binary is not None:
        os.environ["OMEGA_SYMBOL_GAME_HOST"] = str(binary)

    if args.runbook:
        target = Path(args.runbook).resolve()
        if not target.is_file():
            print(f"runbook_execution: ERROR (file not found: {target})")
            return 1
        runbooks = [target]
    else:
        runbooks = discover_runbooks()

    if not runbooks:
        print("runbook_execution: PASS (no RUNBOOK.md files found)")
        return 0

    for rb in runbooks:
        ret = execute_runbook(rb)
        if ret != 0:
            return ret

    print("runbook_execution: PASS (all runbooks executed successfully)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
