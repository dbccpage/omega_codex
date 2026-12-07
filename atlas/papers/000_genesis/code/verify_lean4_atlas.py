"""Self-contained Lean 4 compiler & `#print axioms` runner for `GenesisAtlas`.

Compiles `Ch01`–`Ch08` and `Audit_AllAxioms.lean` into a temporary `.olean` directory
so zero build artifacts are written into `atlas/papers/000_genesis/`.

Always checks the pinned toolchain `leanprover/lean4:v4.33.0` with `-DwarningAsError=true`
and asserts `0 Classical.choice`, `0 sorryAx`, and `0` custom `axiom` declarations across
all `255` public theorems. With `--also-v435`, also compiles all `9` modules on
`leanprover/lean4:v4.35.0` with `-DwarningAsError=true` and reports the exact axiom
breakdown without hiding `Init`-transitive `Classical.choice` differences.
"""

from __future__ import annotations

import argparse
import collections
import os
import pathlib
import subprocess
import sys
import tempfile

ALL_MODULES: tuple[str, ...] = (
    "Ch01_GroundAndDiff",
    "Ch02_FibersAndU1",
    "Ch03_SnMssnCapacity",
    "Ch04_HorizonAndEndogenous",
    "Ch05_ObstructionAndGluing",
    "Ch06_SignedBell",
    "Ch07_AuthTriadOpenTerms",
    "Ch08_WdpInterface",
    "Audit_AllAxioms",
)


def parse_axiom_lines(stdout: str) -> tuple[collections.Counter[str], list[str], list[str]]:
    """Classify `#print axioms` output lines into distribution, choice-free violations, and bad axioms."""
    counts: collections.Counter[str] = collections.Counter()
    choice_hits: list[str] = []
    bad_hits: list[str] = []

    for raw in stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        if "does not depend on any axioms" in line:
            counts["none"] += 1
        elif "depends on axioms:" in line:
            payload = line.split("depends on axioms:", 1)[1].strip()
            axs = sorted(payload.strip("[]").replace(",", " ").split())
            counts[str(axs)] += 1
            if "Classical.choice" in axs:
                choice_hits.append(line)
            if not set(axs).issubset({"propext", "Quot.sound", "Classical.choice"}):
                bad_hits.append(line)
        else:
            bad_hits.append(line)
    return counts, choice_hits, bad_hits


def run_toolchain(lean_dir: pathlib.Path, toolchain: str, require_zero_choice: bool) -> None:
    """Compile all 9 Lean modules and verify `Audit_AllAxioms` output under `toolchain`."""
    with tempfile.TemporaryDirectory(prefix="genesis_atlas_lean_") as tmp_root:
        olean_dir = pathlib.Path(tmp_root)
        (olean_dir / "GenesisAtlas").mkdir(parents=True, exist_ok=True)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(olean_dir)

        audit_stdout = ""
        for mod in ALL_MODULES:
            src = lean_dir / f"GenesisAtlas/{mod}.lean"
            out = olean_dir / f"GenesisAtlas/{mod}.olean"
            res = subprocess.run(
                ["elan", "run", toolchain, "lean", "-DwarningAsError=true", "-R", str(lean_dir), "-o", str(out), str(src)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=env,
                cwd=str(lean_dir),
            )
            if res.returncode != 0:
                raise AssertionError(
                    f"Lean compile failed under {toolchain} for {mod}.lean (exit={res.returncode}):\n{res.stdout}\n{res.stderr}"
                )
            if res.stderr.strip():
                raise AssertionError(f"Unexpected stderr under {toolchain} for {mod}.lean:\n{res.stderr}")
            if mod == "Audit_AllAxioms":
                audit_stdout = res.stdout

        counts, choice_hits, bad_hits = parse_axiom_lines(audit_stdout)
        total = sum(counts.values())
        if total != 255:
            raise AssertionError(f"Expected 255 `#print axioms` lines under {toolchain}, got {total}")
        if bad_hits:
            raise AssertionError(f"Disallowed axioms/output under {toolchain}: {bad_hits}")
        if require_zero_choice and choice_hits:
            raise AssertionError(f"Unexpected `Classical.choice` under pinned {toolchain}: {choice_hits}")

        print(
            f"LEAN_AUDIT_OK toolchain={toolchain} modules={len(ALL_MODULES)} "
            f"theorems={total} choice_hits={len(choice_hits)} counts={dict(counts)}"
        )


def main() -> int:
    parser = argparse.ArgumentParser(description="Compile GenesisAtlas Ch01-Ch08 + Audit_AllAxioms cleanly in a temp olean dir.")
    parser.add_argument("--also-v435", action="store_true", help="Also run -DwarningAsError=true and axiom census on leanprover/lean4:v4.35.0.")
    args = parser.parse_args()

    lean_dir = pathlib.Path(__file__).resolve().parents[1] / "lean4"
    run_toolchain(lean_dir, "leanprover/lean4:v4.33.0", require_zero_choice=True)
    if args.also_v435:
        run_toolchain(lean_dir, "leanprover/lean4:v4.35.0", require_zero_choice=False)
    return 0


if __name__ == "__main__":
    sys.exit(main())

