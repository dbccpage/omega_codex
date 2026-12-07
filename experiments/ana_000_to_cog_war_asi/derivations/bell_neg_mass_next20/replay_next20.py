"""Replay twenty archived BellNegMass declarations with the repo Lean toolchain.

The archived source is read and elaborated unchanged. This script appends
``#print axioms`` for those declarations in a temporary file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SOURCE = (
    ROOT
    / "atlas"
    / "archive"
    / "003_bell_positive_extensions_and_projection_residuals"
    / "docs"
    / "source_inputs"
    / "glm_2026_10_23"
    / "BellNegMass.lean"
)
RECEIPT = Path(__file__).with_name("receipt.json")
TOOLCHAIN = "leanprover/lean4:v4.35.0"
SOURCE_SHA256 = "aa6f88de1acbbb791d426e9e7e3a1e1182d447c23fdac25a251d5e6e94e4ea45"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"'(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])"
)
DECLARATIONS = [
    "qsum_succ",
    "qsum_ext",
    "qsum_add",
    "qsum_one",
    "qsum_const",
    "qsum_mul_left",
    "qsum_mul_right",
    "qsum_le",
    "qsum_nonneg",
    "qsum_comm",
    "ite_as_mul",
    "mul_ite_swap",
    "ite_add_mul",
    "max_split",
    "K_pm1",
    "sumK_zero",
    "cntK_neg",
    "cardC",
    "matchK",
    "sumCoef_zero",
]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    source_bytes = SOURCE.read_bytes()
    digest = hashlib.sha256(source_bytes).hexdigest()
    if digest != SOURCE_SHA256:
        print(f"source digest drift: {digest}", file=sys.stderr)
        return 1
    trailer = "".join(f"#print axioms {name}\n" for name in DECLARATIONS)
    replay = source_bytes + b"\n" + trailer.encode("utf-8")
    with tempfile.TemporaryDirectory(prefix="bell-neg-mass-replay-") as directory:
        replay_path = Path(directory) / "BellNegMassReplay.lean"
        replay_path.write_bytes(replay)
        completed = subprocess.run(
            ["lean", f"+{TOOLCHAIN}", str(replay_path)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    sys.stdout.buffer.write(completed.stdout.encode("utf-8"))
    sys.stderr.buffer.write(completed.stderr.encode("utf-8"))
    reports = {}
    for line in completed.stdout.splitlines():
        match = AXIOM_REPORT.fullmatch(line)
        if not match or match[1] not in DECLARATIONS:
            continue
        name, dependencies = match.groups()
        axioms = {axiom.strip() for axiom in dependencies.split(",")} if dependencies else set()
        if name in reports or not axioms <= ALLOWED_AXIOMS:
            print(f"invalid axiom report for {name}: {line}", file=sys.stderr)
            return 1
        reports[name] = line
    missing = [name for name in DECLARATIONS if name not in reports]
    if completed.returncode != 0 or missing:
        print(f"replay failed: exit {completed.returncode}, missing {missing}", file=sys.stderr)
        return 1

    receipt = {
        "source": SOURCE.relative_to(ROOT).as_posix(),
        "source_sha256": digest,
        "toolchain": TOOLCHAIN,
        "command": "python dag/derivations/bell_neg_mass_next20/replay_next20.py",
        "declarations": [
            {"symbol": name, "axiom_report": reports[name]} for name in DECLARATIONS
        ],
    }
    if args.write_receipt:
        RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    elif receipt != json.loads(RECEIPT.read_text(encoding="utf-8")):
        print("fresh replay differs from the checked-in receipt", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
