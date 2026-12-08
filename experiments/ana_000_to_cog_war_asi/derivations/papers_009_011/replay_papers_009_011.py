"""Replay the Lean modules, finite censuses, and blind experiment of papers 009-011.

Read-only. Exit non-zero on any failure. Prints one JSON object.

Checks:
  1. `WarrantAndDeception.lean` (009), `SituatedInquiry.lean` (010), and
     `InstitutionalCorrection.lean` (011) compile to scratch .olean files.
  2. No `sorryAx` or `sorry` appears in any module; `Classical.choice` appears
     only in the two non-constructive step-trap theorems in `SituatedInquiry`.
  3. Fresh Lean `#print axioms` reports reproduce the committed `*_axioms.txt`
     receipts verbatim and match expected theorem counts (22, 14, 9).
  4. All four Python suites (`epistemic_witnesses.py`, `blind_source_experiment.py`,
     `situated_inquiry_check.py`, `institutional_correction_check.py`) regenerate
     their committed JSON receipts without drift.
"""
from contextlib import contextmanager
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ARCHIVE = ROOT / "atlas/archive"
FROZEN_SOURCE = ROOT / (
    "dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101"
)
PAPER_BOOTSTRAP = (
    "import runpy, sys; sys.path.insert(0, sys.argv[1]); "
    "from replay_papers_009_011 import paper_proof_source\n"
    "with paper_proof_source(): runpy.run_path(sys.argv[2], run_name='__main__')"

)
P9 = ARCHIVE / "009_compressed_assertions_and_epistemic_integrity"
P10 = ARCHIVE / "010_situated_inquiry_coupling_feedback_and_retained_distinctions"
P11 = ARCHIVE / "011_institutions_shared_warrant_and_suppression_of_correction"
LEAN = os.environ.get("PAPER_LEAN", "lean +leanprover/lean4:v4.35.0").split()
CLASSICAL_OK = {
    "SituatedInquiry.proxy_positive_while_objective_declines",
    "SituatedInquiry.persistent_proxy_loop_after_steps",
}
EXPECTED_THEOREM_COUNTS = {
    "WarrantAndDeception": 22,
    "SituatedInquiry": 14,
    "InstitutionalCorrection": 9,
}




@contextmanager
def paper_proof_source():
    # The archived proof checker expects the pre-move lean/ path.
    sys.path.insert(0, str(FROZEN_SOURCE))
    try:
        from witnessed_decisions import proofs
    finally:
        sys.path.pop(0)

    with tempfile.TemporaryDirectory(prefix="paper-institution-proof-") as directory:
        root = Path(directory)
        (root / "lean").mkdir()
        shutil.copyfile(ROOT / "lean4/Institution.lean", root / "lean/Institution.lean")
        original_root = proofs.ROOT
        proofs.ROOT = root
        try:
            yield
        finally:
            proofs.ROOT = original_root

def run(cmd, cwd, env=None):
    r = subprocess.run(
        cmd,
        cwd=cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=600,
        env=env,
    )
    if r.returncode:
        raise SystemExit(f"FAILED {' '.join(map(str, cmd))}\n{r.stdout}{r.stderr}")
    return r.stdout + r.stderr


def axioms(text):
    out = {}
    for name, deps in re.findall(
        r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
        text,
    ):
        out[name] = [d.strip() for d in deps.split(",")] if deps else []
    return out


def _strip_lean_comments(src: str) -> str:
    """Remove Lean 4 line comments (`--`) and nested block comments (`/- ... -/`)."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            if ch == '"':
                in_string = True
            out.append(ch)
            i += 1
    return "".join(out)


def main():
    build = Path(tempfile.mkdtemp(prefix="papers_009_011_lean_"))
    report = {"lean": LEAN, "modules": {}, "python": {}}
    try:
        lean_jobs = [
            ("WarrantAndDeception", P9, "lean/WarrantAndDeception.lean", "receipts/warrant_and_deception_axioms.txt"),
            ("SituatedInquiry", P10, "lean/SituatedInquiry.lean", "receipts/situated_inquiry_axioms.txt"),
            ("InstitutionalCorrection", P11, "lean/InstitutionalCorrection.lean", "receipts/institutional_correction_axioms.txt"),
        ]
        for mod, pkg, src_rel, ax_rel in lean_jobs:
            cmd = LEAN + ["-o", str(build / f"{mod}.olean"), src_rel]
            text = run(cmd, pkg)
            ax = axioms(text)
            src_code = _strip_lean_comments((pkg / src_rel).read_text(encoding="utf-8"))
            if "sorryAx" in text or re.search(r"\b(sorry|admit|native_decide)\b", src_code):
                raise SystemExit(f"{mod}: forbidden keyword or sorryAx present")
            bad = [
                n for n, d in ax.items()
                if "Classical.choice" in d and n not in CLASSICAL_OK
            ]
            if bad:
                raise SystemExit(f"{mod}: unexpected Classical.choice in {bad}")
            expected_count = EXPECTED_THEOREM_COUNTS[mod]
            if len(ax) != expected_count:
                raise SystemExit(
                    f"{mod}: expected {expected_count} axiom-checked theorems, got {len(ax)}"
                )
            committed_ax = (pkg / ax_rel).read_text(encoding="utf-8").strip()
            if text.strip() != committed_ax:
                raise SystemExit(f"{mod}: fresh Lean axiom output differs from {ax_rel}")
            report["modules"][mod] = {"theorems_reported": len(ax), "axioms": ax}

        python_jobs = [
            (P9 / "code", "epistemic_witnesses.py", P9 / "receipts/epistemic_witnesses.json"),
            (P9 / "code", "blind_source_experiment.py", P9 / "receipts/blind_source_experiment.json"),
            (P10 / "code", "situated_inquiry_check.py", P10 / "receipts/situated_inquiry_receipt.json"),
            (P11 / "code", "institutional_correction_check.py", P11 / "receipts/institutional_correction_receipt.json"),
        ]
        for cwd, script, receipt_path in python_jobs:
            out = run(
                [sys.executable, "-I", "-B", "-c", PAPER_BOOTSTRAP, str(Path(__file__).resolve().parent), script],
                cwd,
            )
            committed = receipt_path.read_text(encoding="utf-8")
            if json.loads(out) != json.loads(committed):
                raise SystemExit(f"{receipt_path.name} does not match a fresh run of {script}")
            report["python"][script] = "receipt reproduced"
    finally:
        shutil.rmtree(build, ignore_errors=True)
    print(json.dumps(report, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
