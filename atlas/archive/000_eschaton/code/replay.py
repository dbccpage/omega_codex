"""Replay the paper's finite examples and Lean comparisons from a repository checkout."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

EDITION = Path(__file__).resolve().parents[1]
ARCHIVE = EDITION.parent
REPO = EDITION.parents[2]
PRE = ARCHIVE / "010_pregenesis_to_minimal_symbol_systems"
SN = ARCHIVE / "020_symmetric_groups_and_minimal_symbol_systems"
GENESIS = ARCHIVE / "030_genesis"
EDUCATION = REPO / "education/2_symmetric_group_presentations/lean4"
FOUNDATION = REPO / "lean4"


def pin(directory):
    return (directory / "lean-toolchain").read_text(encoding="utf-8").strip()


def compile_module(source_root, module, scratch, toolchain, *, report=False):
    relative = Path(*module.split("."))
    output = (scratch / relative).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    command = ["elan", "run", toolchain, "lean", "-o", str(output), str(relative.with_suffix(".lean"))]
    run = subprocess.run(command, cwd=source_root, env={**os.environ, "LEAN_PATH": str(scratch)},
                         capture_output=True, text=True, encoding="utf-8")
    message = run.stdout + run.stderr
    if run.returncode or "declaration uses 'sorry'" in message:
        raise RuntimeError(f"{source_root / relative} ({toolchain})\n{message}")
    if report:
        lines = [line for line in message.splitlines() if "axioms" in line]
        if not lines:
            raise RuntimeError(f"No axiom report for {module}")
        for line in lines:
            names = re.search(r"depends on axioms: \[([^\]]*)\]", line)
            if names and set(names[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(line)
        print(f"{module} ({toolchain})\n{message.strip()}", flush=True)


def replay_lean():
    archived = pin(PRE / "lean4")
    if any(pin(p / "lean4") != archived for p in (SN, GENESIS)):
        raise ValueError("Archived package toolchains differ")
    # The archived discharge imports the education implementation by module name.
    for module in ("SnSyntax.lean", "SnCarrier.lean"):
        if (EDUCATION / module).read_bytes() != (PRE / "lean4" / module).read_bytes():
            raise ValueError(f"Education and archive sources differ for {module}")
    with TemporaryDirectory(prefix="eschaton-paper-") as directory:
        scratch = Path(directory)
        old = scratch / "archive"
        current = scratch / "current"
        for root, module in ((PRE / "lean4", "Paper"), (SN / "lean4", "Paper001"),
                             (EDUCATION, "SnSyntax"), (EDUCATION, "SnCarrier"),
                             (SN / "lean4", "SnCarrierDischarge"), (GENESIS / "lean4", "Paper000")):
            compile_module(root, module, old, archived)
        for module in ("History", "Presentation", "FiniteGenesis"):
            compile_module(EDITION / "lean4", module, old, archived, report=True)
        maintained = pin(REPO)
        for module in ("PrimitiveDifference", "ZeroEquivalence", "OmegaCodexEschaton.Observation"):
            compile_module(FOUNDATION, module, current, maintained)
        compile_module(EDITION / "lean4", "ObservedPair", current, maintained, report=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--python-only", action="store_true")
    group.add_argument("--lean-only", action="store_true")
    args = parser.parse_args()
    if not args.lean_only:
        subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-v",
                        "-s", str(EDITION / "code/tests")], check=True)
    if not args.python_only:
        replay_lean()


if __name__ == "__main__":
    main()
