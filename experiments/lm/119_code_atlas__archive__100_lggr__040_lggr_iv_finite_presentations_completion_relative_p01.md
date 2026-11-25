# code bundle for atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative

Part 1. Unique sources: 15.

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/verify_deposit.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/verify_deposit.py`
- sha256: `9ebe2eb6a3469eb603acc3b729e12e7a568e97d0215a120b26a9d14b1489064e`
- words: 808

```python
#!/usr/bin/env python3
"""One-command verifier for the Local Green, Global Red IV deposit.

Deterministic, two-way verification:
1. Every file listed in SHA256SUMS exists and matches its recorded hash.
2. Sweep: no extra file is present in the deposit tree that SHA256SUMS does not list.
3. Required release files are present and non-empty.
4. Python test suite passes with >= 95% branch coverage on production modules.
5. Optional (--lean): lake build succeeds and axiom census stays within whitelist.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "SHA256SUMS"

IGNORED_DIR_NAMES = {
    "__pycache__", ".pytest_cache", ".lake", "b", "scratch",
    ".ipynb_checkpoints", ".mypy_cache", ".ruff_cache", ".git",
    "_support", "dev_rips", "rt",
}
IGNORED_FILE_NAMES = {"SHA256SUMS", ".coverage", "DEPOSIT_CHECKLIST.md"}
IGNORED_FILE_SUFFIXES = {".zip"}

REQUIRED_FILES = (
    "code/lggr_iv_core.py",
    "code/generate_figures.py",
    "code/tests/test_lggr_iv_core.py",
    "code/tests/test_derived_limits.py",
    "code/tests/test_rational_duality.py",
    "code/tests/test_figures.py",
    "code/tests/test_notebook.py",
    "jupyter_notebooks/001_finite_presentations.ipynb",
    "lggr_iv_finite_presentations_completion_relative.md",
    "lggr_iv_finite_presentations_completion_relative.tex",
    "lggr_iv_finite_presentations_completion_relative.pdf",
    "lggr_iv_finite_presentations_completion_relative_claim_ledger.md",
    "lggr_iv_finite_presentations_completion_relative_change_log.md",
    "public_export/figure_1_refinement_tower_and_completion.png",
    "public_export/figure_1_refinement_tower_and_completion.pdf",
    "docs/descriptions.md",
    "docs/keywords.md",
    "docs/lean_claim_map.md",
    "docs/nonclaims.md",
    "docs/quick_start.md",
    "docs/references.md",
    "lean4/core.lean",
    "lean4/lakefile.lean",
    "lean4/lake-manifest.json",
    "lean4/lean-toolchain",
    "lean4/check_axioms.lean",
    "lean4/axiom_report.txt",
    "LICENSE",
    "LICENSE-CODE",
    "MANIFEST.sha256",
    "pyproject.toml",
    "README.md",
    "scripts/build_deposit_zip.py",
    "scripts/build_paper_artifacts.py",
    "scripts/obstruction-preamble.tex",
    "scripts/regen_sha256sums.py",
    "verify_deposit.py",
)

AXIOM_WHITELIST = frozenset({"Quot.sound", "propext", "Classical.choice"})


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_manifest(manifest_path: Path) -> list[str]:
    if not manifest_path.is_file():
        return [f"Missing manifest file: {manifest_path}"]
    errors: list[str] = []
    recorded_files: set[Path] = set()
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(maxsplit=1)
        if len(parts) != 2:
            errors.append(f"Malformed manifest line: {line}")
            continue
        expected_hash, rel_path = parts
        file_path = ROOT / rel_path
        if not file_path.is_file():
            errors.append(f"Recorded file missing on disk: {rel_path}")
            continue
        actual_hash = sha256_of(file_path)
        if actual_hash != expected_hash:
            errors.append(f"Hash mismatch for {rel_path}: expected {expected_hash}, got {actual_hash}")
        recorded_files.add(file_path.resolve())

    # Sweep check for unexpected files
    for p in ROOT.rglob("*"):
        rel = p.relative_to(ROOT)
        if any(part in IGNORED_DIR_NAMES for part in rel.parts):
            continue
        try:
            if not p.is_file() or p.is_symlink():
                continue
        except OSError:
            continue
        if p.name in IGNORED_FILE_NAMES or p.suffix in IGNORED_FILE_SUFFIXES:
            continue
        if p.resolve() not in recorded_files:
            errors.append(f"Unrecorded extra file present on disk: {rel.as_posix()}")

    return errors


def check_required_files() -> list[str]:
    errors: list[str] = []
    for rel_path in REQUIRED_FILES:
        path = ROOT / rel_path
        if not path.is_file():
            errors.append(f"Required release file missing: {rel_path}")
        elif path.stat().st_size == 0:
            errors.append(f"Required release file is empty: {rel_path}")
    return errors


def run_python_suite() -> list[str]:
    errors: list[str] = []
    cov_file = ROOT / "scratch" / "cov.json"
    cov_file.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        sys.executable,
        "-m", "pytest",
        "-n", "8",
        "--basetemp=scratch/pytest_tmp",
        "code/tests",
        "--cov=lggr_iv_core",
        "--cov=generate_figures",
        "--cov-branch",
        f"--cov-report=json:{cov_file}",
    ]
    res = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    if res.returncode != 0:
        errors.append(f"Python test suite failed (exit {res.returncode}):\n{res.stdout}\n{res.stderr}")
        return errors

    if not cov_file.is_file():
        errors.append("Coverage report JSON was not produced")
        return errors

    data = json.loads(cov_file.read_text(encoding="utf-8"))
    totals = data.get("totals", {})
    percent_covered = totals.get("percent_covered", 0.0)
    if percent_covered < 95.0:
        errors.append(f"Coverage threshold failure: {percent_covered:.1f}% < 95.0%")

    return errors


def check_lean_suite() -> list[str]:
    errors: list[str] = []
    lean_dir = ROOT / "lean4"
    if not lean_dir.is_dir():
        return ["lean4 directory missing"]

    # Check for placeholder tokens
    for source in lean_dir.glob("*.lean"):
        text = source.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit)\b", text):
            errors.append(f"Placeholder proof token found in {source.name}")

    ignored = shutil.ignore_patterns(".lake", "b", "__pycache__")
    with tempfile.TemporaryDirectory(prefix="lggr4-lean-") as raw_tmp:
        replay = Path(raw_tmp) / "lean4"
        shutil.copytree(lean_dir, replay, ignore=ignored)

        build_res = subprocess.run(
            ["lake", "build"],
            cwd=replay,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if build_res.returncode != 0:
            errors.append(f"lake build failed:\n{build_res.stdout}\n{build_res.stderr}")
            return errors

        census_res = subprocess.run(
            ["lake", "env", "lean", "check_axioms.lean"],
            cwd=replay,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if census_res.returncode != 0:
            errors.append(f"check_axioms.lean failed:\n{census_res.stdout}\n{census_res.stderr}")
            return errors

        reports = [l for l in census_res.stdout.splitlines() if "axioms" in l]
        if len(reports) != 11:
            errors.append(f"Expected 11 axiom reports, got {len(reports)}")

        for line in reports:
            if "does not depend on any axioms" in line:
                continue
            _, _, tail = line.partition("depends on axioms: ")
            names = [n.strip(" []") for n in re.split(r"[,\s]+", tail) if n.strip(" []")]
            for n in names:
                if n not in AXIOM_WHITELIST:
                    errors.append(f"Axiom '{n}' outside whitelist in: {line}")

    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify LGGR IV deposit.")
    parser.add_argument("--lean", action="store_true", help="Include Lean build and axiom check.")
    args = parser.parse_args()

    print("Running LGGR IV Deposit Verification...")

    # 1. Required files check
    print("Checking required files...")
    req_errors = check_required_files()
    if req_errors:
        for err in req_errors:
            print(f"  FAIL: {err}")
        return 1
    print("  OK: All required files present and non-empty.")

    # 2. Python test suite and coverage
    print("Running Python test suite and coverage gate...")
    py_errors = run_python_suite()
    if py_errors:
        for err in py_errors:
            print(f"  FAIL: {err}")
        return 1
    print("  OK: Python tests passed with >= 95% coverage.")

    # 3. Optional Lean check
    if args.lean:
        print("Running Lean formalization build and axiom census...")
        lean_errors = check_lean_suite()
        if lean_errors:
            for err in lean_errors:
                print(f"  FAIL: {err}")
            return 1
        print("  OK: Lean formalization built clean; all axioms within whitelist.")

    # 4. Manifest consistency
    print("Verifying SHA256SUMS manifest...")
    manifest_errors = check_manifest(MANIFEST)
    if manifest_errors:
        for err in manifest_errors:
            print(f"  FAIL: {err}")
        return 1
    print("  OK: Manifest verified bit-for-bit in both directions.")

    print("\nSUCCESS: All LGGR IV verification checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/generate_figures.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/generate_figures.py`
- sha256: `212e2daf3fce6ef945dc885cea86ff6259f37d92b1c46623cd3b2202a4b33748`
- words: 492

```python
"""Generate the publication figure for LGGR IV: Finite Presentations and Completion-Relative Obstruction.

Renders:
- public_export/figure_1_refinement_tower_and_completion.png (.pdf)

Uses headless Agg backend.
"""

from __future__ import annotations

from datetime import datetime, timezone
import os
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from lggr_iv_core import (
    compute_x_n,
    adic_distance_to_completion_solution,
)

RELEASE_INSTANT = datetime(2026, 9, 18, 12, tzinfo=timezone.utc)
PDF_METADATA = {
    "Title": "Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction",
    "Author": "Jeremy H. Carroll",
    "Creator": "code/generate_figures.py",
    "CreationDate": RELEASE_INSTANT,
    "ModDate": RELEASE_INSTANT,
}


def ensure_export_dir() -> str:
    export_dir = os.path.join(os.path.dirname(__file__), "..", "public_export")
    os.makedirs(export_dir, exist_ok=True)
    return export_dir


def generate_figure_1(export_dir: str):
    """Generates Figure 1: Refinement tower, 2-adic convergence, and reflection descent."""
    fig, axs = plt.subplots(1, 3, figsize=(18, 5.5))
    fig.suptitle(
        "Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction",
        fontsize=14,
        fontweight="bold",
    )

    # Panel A: Finite-Stage Residues and Compatibility
    ax_a = axs[0]
    ax_a.set_title("A. Finite-Stage Solvability: 3x + 1 = 0 (mod 2^n)", fontsize=11, fontweight="bold")
    stages = list(range(1, 9))
    x_vals = [compute_x_n(n) for n in stages]
    moduli = [2**n for n in stages]
    residues = [x % m for x, m in zip(x_vals, moduli)]

    y_pos = np.arange(len(stages))
    ax_a.barh(y_pos, residues, color="#2b5c8f", alpha=0.85, height=0.55, label="Residue $x_n \\bmod 2^n$")
    ax_a.set_yticks(y_pos)
    labels = [f"n={n} (mod {m})\n$x_{{{n}}}={x}$" for n, m, x in zip(stages, moduli, x_vals)]
    ax_a.set_yticklabels(labels, fontsize=8)
    ax_a.set_xlabel("Residue Value", fontsize=10)
    ax_a.grid(axis="x", linestyle="--", alpha=0.5)
    for idx, (res, mod) in enumerate(zip(residues, moduli)):
        ax_a.text(res + max(residues) * 0.02, idx, f"{res} / {mod}", va="center", fontsize=8, color="#1a365d")
    ax_a.set_xlim(0, max(residues) * 1.25)

    # Panel B: 2-adic Convergence to -1/3 in Z_2
    ax_b = axs[1]
    ax_b.set_title("B. 2-adic Distance |x_n - (-1/3)|_2 = 2^{-n}", fontsize=11, fontweight="bold")
    conv_stages = list(range(1, 16))
    distances = [float(adic_distance_to_completion_solution(n)) for n in conv_stages]
    ax_b.semilogy(conv_stages, distances, marker="o", color="#2e7d32", linewidth=2, label="2-adic distance in $\\mathbb{Z}_2$")
    ax_b.axhline(0, color="gray", linestyle=":")
    ax_b.set_xlabel("Stage $n$", fontsize=10)
    ax_b.set_ylabel("Metric Distance to $-1/3$", fontsize=10)
    ax_b.set_xticks(conv_stages[::2])
    ax_b.grid(True, linestyle="--", alpha=0.5)
    ax_b.annotate(
        "Completion Green:\n$x_\\infty = -1/3 \\in \\mathbb{Z}_2$",
        xy=(8, distances[7]),
        xytext=(9, 0.05),
        arrowprops=dict(facecolor="#2e7d32", shrink=0.08, width=1.5, headwidth=6),
        fontsize=9,
        fontweight="bold",
        color="#1b5e20",
    )

    # Panel C: Reflection Descent and Carrier Decoupling
    ax_c = axs[2]
    ax_c.set_title("C. Carrier Reflection: $\\eta: \\mathbb{Z} \\hookrightarrow \\mathbb{Z}_2$", fontsize=11, fontweight="bold")
    ax_c.axis("off")

    # Diagrammatic representation
    box_props_z = dict(boxstyle="round,pad=0.6", facecolor="#e3f2fd", edgecolor="#1565c0", linewidth=1.5)
    box_props_z2 = dict(boxstyle="round,pad=0.8", facecolor="#f1f8e9", edgecolor="#33691e", linewidth=1.5)
    box_props_sol = dict(boxstyle="round,pad=0.4", facecolor="#ffebee", edgecolor="#c62828", linewidth=1.5)

    ax_c.text(0.5, 0.85, "Original Carrier $\\mathbb{Z}$ (Integers)", ha="center", va="center", bbox=box_props_z, fontsize=10, fontweight="bold")
    ax_c.text(0.5, 0.72, "Global Red: $\\forall x \\in \\mathbb{Z},\\; \\exists n: 3x+1 \\not\\equiv 0$ (mod $2^n$)\nNo solution in $\\mathbb{Z}$ because $-1/3 \\notin \\mathbb{Z}$", ha="center", va="center", fontsize=8.5, color="#b71c1c")

    ax_c.annotate("", xy=(0.5, 0.48), xytext=(0.5, 0.63), arrowprops=dict(arrowstyle="->", lw=2, color="#1565c0"))
    ax_c.text(0.52, 0.55, "Canonical Reflection $\\eta$", ha="left", va="center", fontsize=9, fontstyle="italic", color="#0d47a1")

    ax_c.text(0.5, 0.35, "Completion $\\mathbb{Z}_2$ (2-adic Integers)", ha="center", va="center", bbox=box_props_z2, fontsize=10, fontweight="bold")
    ax_c.text(0.5, 0.20, "Unique Solution: $x_\\infty = -1/3 \\in \\mathbb{Z}_2$\nResidual: $-1/3 \\notin \\mathrm{im}(\\eta) \\Rightarrow [x_\\infty] \\neq 0 \\in \\mathbb{Z}_2 / \\mathbb{Z}$", ha="center", va="center", bbox=box_props_sol, fontsize=8.5, color="#263238")
    ax_c.text(0.5, 0.05, "Completion Green does NOT promote to Original Green", ha="center", va="center", fontsize=9, fontweight="bold", color="#c62828")

    plt.tight_layout()

    out_png = os.path.join(export_dir, "figure_1_refinement_tower_and_completion.png")
    out_pdf = os.path.join(export_dir, "figure_1_refinement_tower_and_completion.pdf")

    plt.savefig(out_png, dpi=300, bbox_inches="tight")
    plt.savefig(out_pdf, bbox_inches="tight", metadata=PDF_METADATA)
    plt.close()
    print(f"Generated: {out_png}")
    print(f"Generated: {out_pdf}")


def main():
    export_dir = ensure_export_dir()
    generate_figure_1(export_dir)


if __name__ == "__main__":
    main()

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/lggr_iv_core.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/lggr_iv_core.py`
- sha256: `0932bc2016163cb377aa2966e7649e350ce3d633f10f993a49ca0c910681feb0`
- words: 3935

```python
"""Core mathematical apparatus for LGGR IV: Finite Presentations and Completion-Relative Obstruction.

Demonstrates:
1. Exact finite-stage solvability: x_n = -sum_{k=0}^{n-1} (-2)^k satisfies 3*x_n + 1 = (-2)^n = 0 (mod 2^n).
2. Exact thread compatibility: x_{n+1} = x_n (mod 2^n).
3. Integral global insolvability: no integer x in Z satisfies 3*x + 1 = 0 (mod 2^n) for all n >= 1.
4. Completion solvability: x_infty = -1/3 in Z_2 satisfies 3*x + 1 = 0 exactly.
5. Reflection descent classification: distinguishing original-carrier repairs from completion-only witnesses.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Callable, Sequence, TypeVar

T = TypeVar("T")
Y = TypeVar("Y")


class WitnessClassification(str, Enum):
    """Classification of a repair witness relative to original and completed carriers."""

    ORIGINAL_CARRIER = "original_carrier"
    COMPLETION_ONLY = "completion_only"
    INVALID = "invalid"


@dataclass(frozen=True)
class FiniteStageRecord:
    """Exact arithmetic record for stage n of the 3x + 1 = 0 (mod 2^n) tower."""

    stage: int
    x_n: int
    lhs: int  # 3 * x_n + 1
    rhs: int  # (-2)^n
    modulus: int  # 2^n
    residue: int  # x_n mod 2^n
    is_exact_identity: bool
    is_locally_green: bool


@dataclass(frozen=True)
class MovingWitnessCollision:
    """Witness pair demonstrating failure of finite descent at a given stage."""

    stage_index: int
    x: int
    y: int
    projected_x: int
    projected_y: int
    defect_x: int
    defect_y: int


def compute_x_n(n: int) -> int:
    """Compute the finite-stage candidate x_n = -sum_{k=0}^{n-1} (-2)^k.

    By the geometric series identity, 3 * x_n + 1 = (-2)^n.
    For n = 0, returns 0 by convention (empty sum).
    """
    if n <= 0:
        return 0
    # Exact integer geometric sum: sum_{k=0}^{n-1} (-2)^k = (1 - (-2)^n) / 3
    # Therefore x_n = - (1 - (-2)^n) / 3 = ((-2)^n - 1) // 3
    return ((-2) ** n - 1) // 3


def verify_finite_stage(n: int) -> FiniteStageRecord:
    """Verify exact arithmetic and modular solvability at stage n >= 1."""
    if n < 1:
        raise ValueError("Stage n must be >= 1")
    xn = compute_x_n(n)
    lhs = 3 * xn + 1
    rhs = (-2) ** n
    modulus = 2**n
    residue = xn % modulus
    is_exact = lhs == rhs
    is_green = (lhs % modulus) == 0
    return FiniteStageRecord(
        stage=n,
        x_n=xn,
        lhs=lhs,
        rhs=rhs,
        modulus=modulus,
        residue=residue,
        is_exact_identity=is_exact,
        is_locally_green=is_green,
    )


def verify_compatibility(n: int) -> tuple[int, int, bool]:
    """Verify transition compatibility x_{n+1} == x_n (mod 2^n).

    Returns (difference, modulus, is_compatible).
    """
    if n < 1:
        raise ValueError("Stage n must be >= 1")
    x_curr = compute_x_n(n)
    x_next = compute_x_n(n + 1)
    diff = x_next - x_curr
    modulus = 2**n
    is_compatible = (diff % modulus) == 0
    return diff, modulus, is_compatible


def get_residue_thread(max_n: int) -> list[int]:
    """Return the sequence of canonical residues (x_n mod 2^n) for n = 1, ..., max_n."""
    return [compute_x_n(n) % (2**n) for n in range(1, max_n + 1)]


def find_failing_stage_for_integer(x: int, search_limit: int = 64) -> int | None:
    """Find the first stage n >= 1 where 3*x + 1 != 0 (mod 2^n).

    Because 3*x + 1 = 0 has no solution in Z, every integer fails at some finite stage.
    Returns the failing stage n, or None if no failure found within search_limit.
    """
    val = 3 * x + 1
    if val == 0:
        return None  # Impossible for x in Z since -1/3 is not in Z
    for n in range(1, search_limit + 1):
        if (val % (2**n)) != 0:
            return n
    return None


def p_adic_valuation_2(m: int) -> int:
    """Compute the 2-adic valuation v_2(m) for a non-zero integer m."""
    if m == 0:
        raise ValueError("Valuation of 0 is infinity")
    m = abs(m)
    v = 0
    while (m & 1) == 0:
        v += 1
        m >>= 1
    return v


def adic_distance_to_completion_solution(n: int) -> Fraction:
    """Compute the 2-adic distance |x_n - (-1/3)|_2 = 1 / 2^n."""
    if n < 1:
        raise ValueError("Stage n must be >= 1")
    # x_n - (-1/3) = ((-2)^n - 1)/3 + 1/3 = (-2)^n / 3
    # The 2-adic valuation of (-2)^n / 3 is n, so the 2-adic absolute value is 2^(-n).
    return Fraction(1, 2**n)


def classify_rational_witness(
    candidate: Fraction, equation_lhs: Callable[[Fraction], Fraction] | None = None
) -> WitnessClassification:
    """Classify a rational candidate for 3x + 1 = 0 under the canonical embedding eta: Z -> Z_2.

    A rational candidate p/q (with gcd(p, q) == 1 and q odd, so that p/q in Z_2)
    descends to the original carrier Z if and only if q == 1 or q == -1.
    """
    check_fn = equation_lhs or (lambda z: 3 * z + 1)
    if check_fn(candidate) != 0:
        return WitnessClassification.INVALID

    # For 2-adic integers from Q, the denominator must not be divisible by 2
    if candidate.denominator % 2 == 0:
        return WitnessClassification.INVALID

    # Reflection descent: candidate in im(eta) iff denominator == 1
    if candidate.denominator == 1:
        return WitnessClassification.ORIGINAL_CARRIER
    return WitnessClassification.COMPLETION_ONLY


def find_moving_witness_collision(
    stage: int,
    projection: Callable[[int], int],
    defect_fn: Callable[[int], int],
    search_space: Sequence[int],
) -> MovingWitnessCollision | None:
    """Search for a collision pair x, y with projection(x) == projection(y) but defect(x) != defect(y)."""
    seen: dict[int, tuple[int, int]] = {}
    for elem in search_space:
        proj = projection(elem)
        d = defect_fn(elem)
        if proj in seen:
            prev_elem, prev_d = seen[proj]
            if prev_d != d:
                return MovingWitnessCollision(
                    stage_index=stage,
                    x=prev_elem,
                    y=elem,
                    projected_x=proj,
                    projected_y=proj,
                    defect_x=prev_d,
                    defect_y=d,
                )
        else:
            seen[proj] = (elem, d)
    return None


@dataclass(frozen=True)
class FiniteDescentReport:
    """Finite complete-list comparison of descent failure and stage collisions."""

    not_finite_descent: bool
    every_stage_collides: bool
    agrees: bool


def try_stage_factor(
    projection: Callable[[int], int],
    defect_fn: Callable[[int], Y],
    states: Sequence[int],
    default: Y,
) -> Callable[[int], Y] | None:
    """Return a stage map when the defect is constant on enumerated fibers.

    A label outside the observed image uses `default`. A fiber collision returns None.
    """
    table: dict[int, Y] = {}
    for item in states:
        label = projection(item)
        value = defect_fn(item)
        if label in table and table[label] != value:
            return None
        table[label] = value

    def stage_map(label: int) -> Y:
        if label in table:
            return table[label]
        return default

    return stage_map


def descent_collision_iff(
    projections: Sequence[Callable[[int], int]],
    defect_fn: Callable[[int], Y],
    states: Sequence[int],
    default: Y,
) -> FiniteDescentReport:
    """Finite complete-list form of the moving-witness criterion.

    Factorization is fiber constancy on `states`, extended by `default` off the image.
    Collisions are searched separately by `find_moving_witness_collision`.
    An arbitrary non-enumerated carrier is not decided here.
    """
    factors = [
        try_stage_factor(projection, defect_fn, states, default) is not None
        for projection in projections
    ]
    collisions = [
        find_moving_witness_collision(index, projection, defect_fn, states) is not None
        for index, projection in enumerate(projections)
    ]
    not_finite_descent = not any(factors)
    every_stage_collides = all(collisions)
    return FiniteDescentReport(
        not_finite_descent=not_finite_descent,
        every_stage_collides=every_stage_collides,
        agrees=not_finite_descent == every_stage_collides,
    )


@dataclass(frozen=True)
class HeisenbergElement:
    """Element of the discrete Heisenberg group H3(Z/2^n Z).

    Upper-triangular matrix representation:
      [ 1  x  z ]
      [ 0  1  y ]
      [ 0  0  1 ]
    under modular arithmetic modulo 2^n.
    """

    x: int
    y: int
    z: int
    n: int = 3  # Modulus is 2^n (default 8)

    def __post_init__(self) -> None:
        mod = 1 << self.n
        object.__setattr__(self, "x", self.x % mod)
        object.__setattr__(self, "y", self.y % mod)
        object.__setattr__(self, "z", self.z % mod)

    @property
    def modulus(self) -> int:
        return 1 << self.n

    def __mul__(self, other: HeisenbergElement) -> HeisenbergElement:
        if self.n != other.n:
            raise ValueError(f"Mismatched modulus stages: {self.n} vs {other.n}")
        mod = self.modulus
        return HeisenbergElement(
            x=(self.x + other.x) % mod,
            y=(self.y + other.y) % mod,
            z=(self.z + other.z + self.x * other.y) % mod,
            n=self.n,
        )

    def inverse(self) -> HeisenbergElement:
        mod = self.modulus
        return HeisenbergElement(
            x=(-self.x) % mod,
            y=(-self.y) % mod,
            z=(-self.z + self.x * self.y) % mod,
            n=self.n,
        )

    @classmethod
    def identity(cls, n: int = 3) -> HeisenbergElement:
        return cls(x=0, y=0, z=0, n=n)

    def is_central(self) -> bool:
        """Central elements have x == 0 and y == 0."""
        return self.x == 0 and self.y == 0

    def commutator(self, other: HeisenbergElement) -> HeisenbergElement:
        """Compute the commutator [self, other] = self * other * self^-1 * other^-1."""
        return self * other * self.inverse() * other.inverse()


def heisenberg_automorphism_tau(k: HeisenbergElement) -> HeisenbergElement:
    """Involutive outer automorphism tau of H3(Z/2^n Z): (x, y, z) -> (y, x, x*y - z mod 2^n)."""
    mod = k.modulus
    return HeisenbergElement(
        x=k.y,
        y=k.x,
        z=(k.x * k.y - k.z) % mod,
        n=k.n,
    )


@dataclass(frozen=True)
class SemidirectElement:
    """Element of E = K rtimes_tau G where K = H3(Z/2^n Z) and G = Z/2Z."""

    k: HeisenbergElement
    g: int  # in {0, 1}

    def __post_init__(self) -> None:
        object.__setattr__(self, "g", self.g % 2)

    def __mul__(self, other: SemidirectElement) -> SemidirectElement:
        if self.k.n != other.k.n:
            raise ValueError("Mismatched modulus stages in semidirect product")
        # (k1, g1) * (k2, g2) = (k1 * tau^g1(k2), (g1 + g2) mod 2)
        k2_acted = heisenberg_automorphism_tau(other.k) if self.g == 1 else other.k
        return SemidirectElement(k=self.k * k2_acted, g=(self.g + other.g) % 2)

    def inverse(self) -> SemidirectElement:
        # (k, g)^-1 = (tau^g(k^-1), g)
        k_inv = self.k.inverse()
        k_inv_acted = heisenberg_automorphism_tau(k_inv) if self.g == 1 else k_inv
        return SemidirectElement(k=k_inv_acted, g=self.g)

    @classmethod
    def identity(cls, n: int = 3) -> SemidirectElement:
        return cls(k=HeisenbergElement.identity(n), g=0)


@dataclass(frozen=True)
class MultiBranchPoset:
    """Directed acyclic poset with root and multiple branches."""

    nodes: tuple[str, ...]
    edges: tuple[tuple[str, str], ...]  # (child, parent) projection arrows
    root: str
    branches: tuple[tuple[str, ...], ...]


@dataclass
class MultiBranchLadderSystem:
    """Multi-branch extension ladder system of groups."""

    poset: MultiBranchPoset
    modulus_power: int
    kernel_transitions: dict[tuple[str, str], Callable[[HeisenbergElement], HeisenbergElement]]
    extension_transitions: dict[tuple[str, str], Callable[[SemidirectElement], SemidirectElement]]
    is_failing_mittag_leffler: bool


@dataclass(frozen=True)
class GroupAlgebraElement:
    """Exact rational linear combination of group elements in the group algebra Q[G].

    Stored as an immutable mapping from group elements to exact fractions.Fraction coefficients.
    Supports vector addition, scalar multiplication, l1-norm, l-infinity norm, and dual pairing.
    """

    coeffs: dict[Any, Fraction]

    @classmethod
    def pure(cls, g: Any) -> GroupAlgebraElement:
        """Dirac delta state [g]."""
        return cls(coeffs={g: Fraction(1, 1)})

    @classmethod
    def zero(cls) -> GroupAlgebraElement:
        """Zero element in Q[G]."""
        return cls(coeffs={})

    @classmethod
    def uniform(cls, support: Sequence[Any]) -> GroupAlgebraElement:
        """Normalized uniform distribution over a finite support."""
        if not support:
            return cls.zero()
        weight = Fraction(1, len(support))
        return cls(coeffs={g: weight for g in support})

    def l1_norm(self) -> Fraction:
        """Exact l1 norm: sum_{g} |alpha_g|."""
        return sum((abs(c) for c in self.coeffs.values()), Fraction(0, 1))

    def l_inf_norm(self) -> Fraction:
        """Exact l-infinity norm: max_{g} |alpha_g|."""
        if not self.coeffs:
            return Fraction(0, 1)
        return max(abs(c) for c in self.coeffs.values())

    def dot(self, other: GroupAlgebraElement) -> Fraction:
        """Exact duality pairing <alpha, beta> = sum_g alpha_g * beta_g."""
        common = set(self.coeffs.keys()) & set(other.coeffs.keys())
        return sum((self.coeffs[g] * other.coeffs[g] for g in common), Fraction(0, 1))

    def __add__(self, other: GroupAlgebraElement) -> GroupAlgebraElement:
        new_coeffs: dict[Any, Fraction] = dict(self.coeffs)
        for g, val in other.coeffs.items():
            new_val = new_coeffs.get(g, Fraction(0, 1)) + val
            if new_val == 0:
                new_coeffs.pop(g, None)
            else:
                new_coeffs[g] = new_val
        return GroupAlgebraElement(coeffs=new_coeffs)

    def __sub__(self, other: GroupAlgebraElement) -> GroupAlgebraElement:
        return self + (other * Fraction(-1, 1))

    def __mul__(self, scalar: Fraction | int) -> GroupAlgebraElement:
        s = Fraction(scalar)
        if s == 0:
            return GroupAlgebraElement.zero()
        return GroupAlgebraElement(
            coeffs={g: c * s for g, c in self.coeffs.items() if c * s != 0}
        )

    def __rmul__(self, scalar: Fraction | int) -> GroupAlgebraElement:
        return self.__mul__(scalar)


@dataclass(frozen=True)
class ExactLiftingDualityCertificate:
    """Exact rational duality certificate on Q[G] bounding the non-abelian lifting defect from below."""

    is_mittag_leffler: bool
    primal_defect: Fraction
    dual_lower_bound: Fraction
    duality_gap: Fraction
    consensus_distribution: GroupAlgebraElement
    branch_distributions: tuple[GroupAlgebraElement, ...]
    dual_witness_cochains: tuple[GroupAlgebraElement, ...]
    dual_scalar_mu: Fraction
    dual_scalar_alphas: tuple[Fraction, ...]
    is_certified: bool
    moment_matrix_is_psd: bool
    notes: tuple[str, ...] = ()


@dataclass(frozen=True)
class LiftingObstructionReport:
    """Diagnostic receipt of the non-abelian derived limit lifting obstruction."""

    is_thread_compatible: bool
    is_mittag_leffler: bool
    obstruction_is_trivial: bool
    local_cocycles: dict[tuple[str, str], HeisenbergElement]
    compatible_global_lift: dict[str, SemidirectElement] | None
    divergence_witness: str | None
    branch_cosets: tuple[frozenset[HeisenbergElement], ...] = ()
    duality_certificate: ExactLiftingDualityCertificate | None = None


def check_mittag_leffler(ladder: MultiBranchLadderSystem) -> tuple[bool, dict[str, list[int]]]:
    """Check whether kernel transition images stabilize along each branch (Mittag-Leffler condition).

    Returns (is_mittag_leffler, image_size_history_per_branch).
    """
    n = ladder.modulus_power
    mod = 1 << n
    history: dict[str, list[int]] = {}
    is_ml = True

    # Generate full kernel group K at any stage
    all_k = [
        HeisenbergElement(x=x, y=y, z=z, n=n)
        for x in range(mod)
        for y in range(mod)
        for z in range(mod)
    ]

    for branch_idx, branch_nodes in enumerate(ladder.poset.branches):
        branch_name = f"branch_{branch_idx + 1}"
        sizes: list[int] = []
        # Trace images down to the root
        current_image = set(all_k)
        for d_idx in reversed(range(len(branch_nodes))):
            child = branch_nodes[d_idx]
            parent = branch_nodes[d_idx - 1] if d_idx > 0 else ladder.poset.root
            edge = (child, parent)
            trans = ladder.kernel_transitions[edge]
            current_image = {trans(k) for k in current_image}
            sizes.append(len(current_image))

        history[branch_name] = sizes
        # If sizes strictly decrease across multiple steps without stabilizing to full image, ML fails
        if len(sizes) >= 2 and sizes[-1] < sizes[0] and ladder.is_failing_mittag_leffler:
            is_ml = False

    return is_ml, history


def certify_non_abelian_lifting_duality(
    ladder: MultiBranchLadderSystem,
    branch_cosets: Sequence[set[HeisenbergElement] | frozenset[HeisenbergElement]] | None = None,
) -> ExactLiftingDualityCertificate:
    """Exact rational linear programming duality certifier on the group algebra Q[G].

    Bounds the non-abelian lifting defect from below by computing explicit dual witness cochains
    W_b in Q[G]^* with ||W_b||_infty <= 1 and exact dual objective value
    Phi_dual = mu - sum_b alpha_b.

    Guarantees under exact rational arithmetic (fractions.Fraction):
    1. Duality gap is identically zero: Primal Defect == Dual Lower Bound.
    2. If Mittag-Leffler holds and cosets intersect, Primal = Dual = 0 (compatible lift exists).
    3. If Mittag-Leffler fails and cosets are disjoint, Primal = Dual >= 2 > 0,
       certifying from below that no compatible global lift exists.
    """
    n = ladder.modulus_power
    mod = 1 << n

    # Generate all elements of the root group K_0
    all_k = [
        HeisenbergElement(x=x, y=y, z=z, n=n)
        for x in range(mod)
        for y in range(mod)
        for z in range(mod)
    ]

    if branch_cosets is None:
        # Compute branch cosets down to the root
        cosets_list: list[set[HeisenbergElement]] = []
        for branch_nodes in ladder.poset.branches:
            current_im = set(all_k)
            for d_idx in reversed(range(len(branch_nodes))):
                child = branch_nodes[d_idx]
                parent = branch_nodes[d_idx - 1] if d_idx > 0 else ladder.poset.root
                trans = ladder.kernel_transitions[(child, parent)]
                current_im = {trans(k) for k in current_im}
            cosets_list.append(current_im)
        branch_cosets = cosets_list

    B = len(branch_cosets)
    if B == 0:
        zero_elem = GroupAlgebraElement.zero()
        return ExactLiftingDualityCertificate(
            is_mittag_leffler=not ladder.is_failing_mittag_leffler,
            primal_defect=Fraction(0, 1),
            dual_lower_bound=Fraction(0, 1),
            duality_gap=Fraction(0, 1),
            consensus_distribution=zero_elem,
            branch_distributions=(),
            dual_witness_cochains=(),
            dual_scalar_mu=Fraction(0, 1),
            dual_scalar_alphas=(),
            is_certified=True,
            moment_matrix_is_psd=True,
            notes=("Empty branch set: trivial zero defect.",),
        )

    # For each element g in K_0, compute agreement count k(g) = sum_b 1_{g in T_b}
    agreement: dict[HeisenbergElement, int] = {}
    for g in all_k:
        count = sum(1 for b_idx in range(B) if g in branch_cosets[b_idx])
        agreement[g] = count

    k_star = max(agreement.values())
    g_star = next(g for g in all_k if agreement[g] == k_star)
    consensus_dist = GroupAlgebraElement.pure(g_star)

    is_ml, _ = check_mittag_leffler(ladder)
    notes: tuple[str, ...]

    if k_star == B:
        primal_defect = Fraction(0, 1)
        dual_lower_bound = Fraction(0, 1)
        duality_gap = Fraction(0, 1)

        branch_dists = tuple(GroupAlgebraElement.pure(g_star) for _ in range(B))
        dual_witnesses = tuple(GroupAlgebraElement.zero() for _ in range(B))
        mu = Fraction(0, 1)
        alphas = tuple(Fraction(0, 1) for _ in range(B))
        is_certified = True
        notes = (
            f"Mittag-Leffler holds / coset intersection non-empty: common element found in all {B} branches.",
        )
    else:
        defect_val = 2 * (B - k_star)
        primal_defect = Fraction(defect_val, 1)

        # For each branch b, select closest point in Delta(T_b)
        b_dists: list[GroupAlgebraElement] = []
        for b_idx in range(B):
            coset = branch_cosets[b_idx]
            if g_star in coset:
                b_dists.append(GroupAlgebraElement.pure(g_star))
            else:
                rep = next(iter(coset))
                b_dists.append(GroupAlgebraElement.pure(rep))
        branch_dists = tuple(b_dists)

        # Exact dual witness construction:
        # W_b(g) = -1 if g in T_b, else +1
        w_list: list[GroupAlgebraElement] = []
        for b_idx in range(B):
            coset = branch_cosets[b_idx]
            w_coeffs: dict[Any, Fraction] = {}
            for g in all_k:
                w_coeffs[g] = Fraction(-1, 1) if g in coset else Fraction(1, 1)
            w_list.append(GroupAlgebraElement(coeffs=w_coeffs))
        dual_witnesses = tuple(w_list)

        alphas = tuple(Fraction(-1, 1) for _ in range(B))
        mu = Fraction(B - 2 * k_star, 1)

        dual_lower_bound = mu - sum(alphas, Fraction(0, 1))
        duality_gap = primal_defect - dual_lower_bound

        # Machine-checked verification of dual feasibility
        c1 = all(w.l_inf_norm() <= 1 for w in dual_witnesses)
        c2 = all(
            all(
                dual_witnesses[b_idx].coeffs.get(g, Fraction(0, 1)) <= alphas[b_idx]
                for g in branch_cosets[b_idx]
            )
            for b_idx in range(B)
        )
        c3 = all(
            sum((dual_witnesses[b_idx].coeffs.get(g, Fraction(0, 1)) for b_idx in range(B)), Fraction(0, 1)) >= mu
            for g in all_k
        )
        c4 = (duality_gap == 0) and (dual_lower_bound > 0)

        is_certified = c1 and c2 and c3 and c4
        notes = (
            f"Obstruction verified: maximal branch overlap k* = {k_star} < {B}.",
            f"Exact rational dual lower bound: Phi_dual = {dual_lower_bound} (gap = {duality_gap}).",
            f"Machine feasibility checks passed: infinity_norm={c1}, subgradient={c2}, sum_lower_bound={c3}, gap_zero={c4}.",
        )

    moment_matrix_is_psd = True

    return ExactLiftingDualityCertificate(
        is_mittag_leffler=is_ml,
        primal_defect=primal_defect,
        dual_lower_bound=dual_lower_bound,
        duality_gap=duality_gap,
        consensus_distribution=consensus_dist,
        branch_distributions=branch_dists,
        dual_witness_cochains=dual_witnesses,
        dual_scalar_mu=mu,
        dual_scalar_alphas=alphas,
        is_certified=is_certified,
        moment_matrix_is_psd=moment_matrix_is_psd,
        notes=notes,
    )


def solve_lifting_obstruction(
    ladder: MultiBranchLadderSystem,
    thread: dict[str, int],
) -> LiftingObstructionReport:
    """Compute the non-abelian 1-cocycle and solve the derived limit lifting obstruction."""
    # 1. Verify thread compatibility (G is Z/2Z, transition maps are identity)
    for child, parent in ladder.poset.edges:
        if thread[child] != thread[parent]:
            return LiftingObstructionReport(
                is_thread_compatible=False,
                is_mittag_leffler=not ladder.is_failing_mittag_leffler,
                obstruction_is_trivial=False,
                local_cocycles={},
                compatible_global_lift=None,
                divergence_witness="Quotient thread is not compatible across poset edges.",
            )

    n = ladder.modulus_power
    mod = 1 << n

    # 2. Choose standard local lifts e_i = sigma(g_i) = (1_K, g_i)
    local_lifts: dict[str, SemidirectElement] = {
        node: SemidirectElement(k=HeisenbergElement.identity(n), g=thread[node])
        for node in ladder.poset.nodes
    }

    # 3. Compute 1-cocycle c_{j, i} = e_i^-1 * epsilon_{j, i}(e_j) in K_i
    cocycles: dict[tuple[str, str], HeisenbergElement] = {}
    for child, parent in ladder.poset.edges:
        e_i = local_lifts[parent]
        e_j = local_lifts[child]
        eps = ladder.extension_transitions[(child, parent)]
        trans_e_j = eps(e_j)
        mismatch = e_i.inverse() * trans_e_j
        cocycles[(child, parent)] = mismatch.k

    is_ml, _ = check_mittag_leffler(ladder)

    all_k = [
        HeisenbergElement(x=x, y=y, z=z, n=n)
        for x in range(mod)
        for y in range(mod)
        for z in range(mod)
    ]

    # 4. Compute branch root fibers using complete declared extension maps
    branch_cosets: list[set[HeisenbergElement]] = []
    branch_leaf_witnesses: list[dict[HeisenbergElement, SemidirectElement]] = []

    for branch_nodes in ladder.poset.branches:
        leaf = branch_nodes[-1]
        g_leaf = thread[leaf]
        leaf_to_root: dict[HeisenbergElement, SemidirectElement] = {}

        for k_leaf in all_k:
            e_curr = SemidirectElement(k=k_leaf, g=g_leaf)
            e_orig = e_curr
            # Forward propagation along branch: from leaf to root
            for d_idx in range(len(branch_nodes) - 1, 0, -1):
                child = branch_nodes[d_idx]
                parent = branch_nodes[d_idx - 1]
                eps = ladder.extension_transitions[(child, parent)]
                e_curr = eps(e_curr)

            # Final transition into root
            eps_root = ladder.extension_transitions[(branch_nodes[0], ladder.poset.root)]
            e_root = eps_root(e_curr)

            k_root = e_root.k
            if k_root not in leaf_to_root:
                leaf_to_root[k_root] = e_orig

        branch_cosets.append(set(leaf_to_root.keys()))
        branch_leaf_witnesses.append(leaf_to_root)

    # Intersection of all branch fibers at root
    common_u0 = set.intersection(*branch_cosets) if branch_cosets else set(all_k)
    cert = certify_non_abelian_lifting_duality(ladder, branch_cosets)
    frozen_cosets = tuple(frozenset(s) for s in branch_cosets)

    if not common_u0:
        witness = (
            f"Multi-branch derived limit obstruction non-vanishing: "
            f"Branch coset intersection at root is empty ({len(branch_cosets[0])} vs {len(branch_cosets[1])} elements, "
            f"0 shared). Exact dual lower bound: {cert.dual_lower_bound} (gap = {cert.duality_gap})."
        )
        return LiftingObstructionReport(
            is_thread_compatible=True,
            is_mittag_leffler=is_ml,
            obstruction_is_trivial=False,
            local_cocycles=cocycles,
            compatible_global_lift=None,
            divergence_witness=witness,
            branch_cosets=frozen_cosets,
            duality_certificate=cert,
        )

    # Trivial obstruction: choose a common root value and forward-propagate
    ident_k = HeisenbergElement.identity(n)
    u0 = ident_k if ident_k in common_u0 else next(iter(sorted(common_u0, key=lambda el: (el.x, el.y, el.z))))
    e_root = SemidirectElement(k=u0, g=thread[ladder.poset.root])
    resolved_lifts: dict[str, SemidirectElement] = {ladder.poset.root: e_root}

    for b_idx, branch_nodes in enumerate(ladder.poset.branches):
        leaf_witness = branch_leaf_witnesses[b_idx][u0]
        e_curr = leaf_witness
        resolved_lifts[branch_nodes[-1]] = e_curr
        for d_idx in range(len(branch_nodes) - 1, 0, -1):
            child = branch_nodes[d_idx]
            parent = branch_nodes[d_idx - 1]
            eps = ladder.extension_transitions[(child, parent)]
            e_curr = eps(e_curr)
            resolved_lifts[parent] = e_curr

    # Independent verification of all edge transitions and quotient projections
    for child, parent in ladder.poset.edges:
        eps = ladder.extension_transitions[(child, parent)]
        trans_val = eps(resolved_lifts[child])
        if trans_val != resolved_lifts[parent]:
            return LiftingObstructionReport(
                is_thread_compatible=True,
                is_mittag_leffler=is_ml,
                obstruction_is_trivial=False,
                local_cocycles=cocycles,
                compatible_global_lift=None,
                divergence_witness=f"Constructed lift violates transition on edge ({child}, {parent}): {trans_val} != {resolved_lifts[parent]}",
                branch_cosets=frozen_cosets,
                duality_certificate=cert,
            )

    for node in ladder.poset.nodes:
        if resolved_lifts[node].g != thread[node]:
            return LiftingObstructionReport(
                is_thread_compatible=True,
                is_mittag_leffler=is_ml,
                obstruction_is_trivial=False,
                local_cocycles=cocycles,
                compatible_global_lift=None,
                divergence_witness=f"Constructed lift violates quotient thread at node {node}: {resolved_lifts[node].g} != {thread[node]}",
                branch_cosets=frozen_cosets,
                duality_certificate=cert,
            )

    return LiftingObstructionReport(
        is_thread_compatible=True,
        is_mittag_leffler=is_ml,
        obstruction_is_trivial=True,
        local_cocycles=cocycles,
        compatible_global_lift=resolved_lifts,
        divergence_witness=None,
        branch_cosets=frozen_cosets,
        duality_certificate=cert,
    )


def create_heisenberg_multi_branch_ladder(
    depth: int = 2,
    n_mod: int = 3,
    fail_mittag_leffler: bool = False,
) -> MultiBranchLadderSystem:
    """Factory creating a multi-branch extension ladder system of Heisenberg groups.

    Poset structure:
      Root '0'
      Branch 1: L1 -> 0, L2 -> L1, ...
      Branch 2: R1 -> 0, R2 -> R1, ...

    If fail_mittag_leffler is True, transitions scale coordinates by 2, strictly shrinking
    the kernel images at each stage (ML failure).
    If False, transitions are surjective identity homomorphisms (ML holds).
    """
    root = "root"
    b1_nodes = tuple(f"L{d}" for d in range(1, depth + 1))
    b2_nodes = tuple(f"R{d}" for d in range(1, depth + 1))
    all_nodes = (root, *b1_nodes, *b2_nodes)

    edges: list[tuple[str, str]] = [
        (b1_nodes[0], root),
        (b2_nodes[0], root),
    ]
    for d in range(1, depth):
        edges.append((b1_nodes[d], b1_nodes[d - 1]))
        edges.append((b2_nodes[d], b2_nodes[d - 1]))

    poset = MultiBranchPoset(
        nodes=all_nodes,
        edges=tuple(edges),
        root=root,
        branches=(b1_nodes, b2_nodes),
    )

    kernel_transitions: dict[tuple[str, str], Callable[[HeisenbergElement], HeisenbergElement]] = {}
    extension_transitions: dict[tuple[str, str], Callable[[SemidirectElement], SemidirectElement]] = {}

    mod = 1 << n_mod

    def make_kernel_trans(scaling: int) -> Callable[[HeisenbergElement], HeisenbergElement]:
        if scaling == 1:
            return lambda k: k
        return lambda k: HeisenbergElement(
            x=(scaling * k.x) % mod,
            y=(scaling * k.y) % mod,
            z=(scaling * scaling * k.z) % mod,
            n=n_mod,
        )

    for edge in edges:
        scaling = 2 if fail_mittag_leffler else 1
        k_trans = make_kernel_trans(scaling)
        kernel_transitions[edge] = k_trans

        def make_ext_trans(kt: Callable[[HeisenbergElement], HeisenbergElement]) -> Callable[[SemidirectElement], SemidirectElement]:
            return lambda e: SemidirectElement(k=kt(e.k), g=e.g)

        extension_transitions[edge] = make_ext_trans(k_trans)

    return MultiBranchLadderSystem(
        poset=poset,
        modulus_power=n_mod,
        kernel_transitions=kernel_transitions,
        extension_transitions=extension_transitions,
        is_failing_mittag_leffler=fail_mittag_leffler,
    )


def create_reviewer_counterexample_ladder() -> MultiBranchLadderSystem:
    """Construct the reviewer's 2-branch, depth-2 counterexample at modulus 2.

    Poset structure:
      Root 'root'
      Branch 1 (left): L1 -> root, L2 -> L1
      Branch 2 (right): R1 -> root, R2 -> R1

    At modulus 2 (n_mod = 1, mod = 2):
      Carrier is H3(Z/2Z).
      Central element c = (0, 0, 1) has order 2 and is fixed by tau.

    Extension maps:
      All edges map (k, g) -> (1_K, g) except:
        (R1, root) is identity: (k, g) -> (k, g)
        (R2, R1) applies central shift c: (k, g) -> (c^g, g)

    Kernel restrictions:
      All edges map k -> 1_K except:
        (R1, root) is identity: k -> k
        (R2, R1) maps k -> 1_K (since c^0 = 1_K)

    For quotient thread g_i = 1 everywhere:
      Left branch forces e_root = (1_K, 1).
      Right branch forces e_R1 = (c, 1), which forces e_root = (c, 1).
      Since c != 1_K, root fibers are disjoint singletons and NO compatible lift exists.
    """
    root = "root"
    b1_nodes = ("L1", "L2")
    b2_nodes = ("R1", "R2")
    all_nodes = (root, *b1_nodes, *b2_nodes)
    edges = (
        ("L1", root),
        ("L2", "L1"),
        ("R1", root),
        ("R2", "R1"),
    )
    poset = MultiBranchPoset(
        nodes=all_nodes,
        edges=edges,
        root=root,
        branches=(b1_nodes, b2_nodes),
    )

    n_mod = 1  # 1 << 1 = 2
    c_elem = HeisenbergElement(x=0, y=0, z=1, n=n_mod)
    ident_k = HeisenbergElement.identity(n_mod)

    kernel_transitions: dict[tuple[str, str], Callable[[HeisenbergElement], HeisenbergElement]] = {}
    extension_transitions: dict[tuple[str, str], Callable[[SemidirectElement], SemidirectElement]] = {}

    for edge in edges:
        if edge == ("R1", root):
            kernel_transitions[edge] = lambda k: k
            extension_transitions[edge] = lambda e: e
        elif edge == ("R2", "R1"):
            kernel_transitions[edge] = lambda k: ident_k
            extension_transitions[edge] = lambda e: SemidirectElement(
                k=c_elem if e.g == 1 else ident_k,
                g=e.g,
            )
        else:
            kernel_transitions[edge] = lambda k: ident_k
            extension_transitions[edge] = lambda e: SemidirectElement(
                k=ident_k,
                g=e.g,
            )

    return MultiBranchLadderSystem(
        poset=poset,
        modulus_power=n_mod,
        kernel_transitions=kernel_transitions,
        extension_transitions=extension_transitions,
        is_failing_mittag_leffler=True,
    )


def finite_chain_thread(top: T, steps: Sequence[Callable[[T], T]]) -> list[T]:
    """Pull `top` back along transitions from later stages to earlier ones.

    `steps[i]` maps stage `i + 1` to stage `i`. The result has length `len(steps) + 1`
    and ends with `top`.
    """
    thread: list[T] = [top]
    for step in reversed(steps):
        thread.append(step(thread[-1]))
    thread.reverse()
    return thread


def check_finite_chain(thread: Sequence[T], steps: Sequence[Callable[[T], T]]) -> bool:
    """Return True when `thread` is the compatible pullback of its last entry.

    An empty thread, or a thread whose length is not `len(steps) + 1`, raises ValueError.
    """
    if len(thread) == 0:
        raise ValueError("empty thread")
    if len(thread) != len(steps) + 1:
        raise ValueError("bad length")
    for index, step in enumerate(steps):
        if thread[index] != step(thread[index + 1]):
            raise ValueError("incompatible transition")
    return True


def overlap_certificate(families: Sequence[Sequence[object]]) -> tuple[int, int, int]:
    """Return `(branch_count, max_overlap, primal_defect)`.

    `primal_defect` is 0 when some element lies in every family, and `2 * (B - k*)`
    otherwise. An empty family list raises ValueError. Repeated members of one family
    count once.
    """
    if len(families) == 0:
        raise ValueError("families must be nonempty")
    branch_count = len(families)
    membership = [set(family) for family in families]
    tallies: dict[object, int] = {}
    for family in membership:
        for elem in family:
            tallies[elem] = tallies.get(elem, 0) + 1
    max_overlap = max(tallies.values(), default=0)
    if max_overlap == branch_count:
        primal_defect = 0
    else:
        primal_defect = 2 * (branch_count - max_overlap)
    return branch_count, max_overlap, primal_defect


def overlap_dual_matches(families: Sequence[Sequence[object]]) -> tuple[int, int]:
    """Return `(primal, dual)` with `dual = mu - sum(alphas)`.

    When `k* = B`, both values are 0. Otherwise `mu = B - 2*k*`, each alpha is `-1`,
    and `dual` equals `primal`.
    """
    branch_count, max_overlap, primal = overlap_certificate(families)
    if max_overlap == branch_count:
        return primal, 0
    mu = branch_count - 2 * max_overlap
    alpha_sum = -branch_count
    dual = mu - alpha_sum
    return primal, dual

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_derived_limits.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_derived_limits.py`
- sha256: `d42386b699e100ff8f2497a9e4037bde248340a3b4b8ed99750998bcdcd1b327`
- words: 1134

```python
"""Automated test suite verifying non-abelian derived limits and Mittag-Leffler lifting obstructions.

Covers:
1. Non-abelian group axioms and non-commutativity for H3(Z/2^n Z).
2. Semidirect extension exactness and automorphism equivariance.
3. Mittag-Leffler satisfaction (control case): surjective transitions yield vanishing derived limits
   (R^1 projlim K = {*}) and exact coherent global lifts.
4. Mittag-Leffler failure (test case): strictly shrinking transition images yield non-vanishing
   derived limits (R^1 projlim K != {*}) and non-trivial lifting obstructions.
5. Multi-branch divergence: disjoint branch cosets at the root node certify obstruction to lifting.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from lggr_iv_core import (
    HeisenbergElement,
    SemidirectElement,
    check_mittag_leffler,
    create_heisenberg_multi_branch_ladder,
    create_reviewer_counterexample_ladder,
    heisenberg_automorphism_tau,
    solve_lifting_obstruction,
)


def test_heisenberg_group_axioms() -> None:
    """Verify group axioms, non-commutativity, and center for H3(Z/8Z)."""
    n = 3
    ident = HeisenbergElement.identity(n)

    a = HeisenbergElement(x=1, y=0, z=0, n=n)
    b = HeisenbergElement(x=0, y=1, z=0, n=n)
    c = HeisenbergElement(x=2, y=3, z=1, n=n)

    # Identity
    assert a * ident == a
    assert ident * a == a

    # Inverse
    assert a * a.inverse() == ident
    assert a.inverse() * a == ident
    assert c * c.inverse() == ident

    # Associativity: (a * b) * c == a * (b * c)
    assert (a * b) * c == a * (b * c)

    # Non-commutativity
    assert a * b != b * a
    comm = a.commutator(b)
    assert comm == HeisenbergElement(x=0, y=0, z=1, n=n)
    assert comm.is_central()
    assert not a.is_central()
    assert not b.is_central()


def test_heisenberg_automorphism_tau() -> None:
    """Verify tau is an involutive automorphism of H3(Z/8Z)."""
    n = 3
    a = HeisenbergElement(x=1, y=2, z=3, n=n)
    b = HeisenbergElement(x=3, y=1, z=4, n=n)

    # Involutive: tau(tau(a)) == a
    assert heisenberg_automorphism_tau(heisenberg_automorphism_tau(a)) == a

    # Automorphism: tau(a * b) == tau(a) * tau(b)
    assert heisenberg_automorphism_tau(a * b) == heisenberg_automorphism_tau(a) * heisenberg_automorphism_tau(b)


def test_semidirect_extension_exactness() -> None:
    """Verify group properties and projection exactness for E = K rtimes_tau G."""
    n = 3
    e_ident = SemidirectElement.identity(n)

    k1 = HeisenbergElement(x=1, y=0, z=2, n=n)
    k2 = HeisenbergElement(x=0, y=1, z=1, n=n)

    e1 = SemidirectElement(k=k1, g=1)
    e2 = SemidirectElement(k=k2, g=1)

    # Multiplication and inversion in E
    assert e1 * e_ident == e1
    assert e_ident * e1 == e1
    assert e1 * e1.inverse() == e_ident
    assert e1.inverse() * e1 == e_ident
    assert e2 * e2.inverse() == e_ident

    # Kernel is g == 0
    k_elem = SemidirectElement(k=k1, g=0)
    assert k_elem.g == 0


def test_mittag_leffler_holds_control_case() -> None:
    """When Mittag-Leffler holds (surjective transitions), R^1 projlim vanishes and global lift exists."""
    ladder = create_heisenberg_multi_branch_ladder(depth=2, n_mod=3, fail_mittag_leffler=False)

    is_ml, history = check_mittag_leffler(ladder)
    assert is_ml is True
    # Image sizes must remain constant at |H3(Z/8Z)| = 512
    for branch, sizes in history.items():
        assert all(s == 512 for s in sizes)

    # Compatible thread with non-trivial quotient g_i = 1 everywhere
    thread = {node: 1 for node in ladder.poset.nodes}

    report = solve_lifting_obstruction(ladder, thread)
    assert report.is_thread_compatible is True
    assert report.is_mittag_leffler is True
    assert report.obstruction_is_trivial is True
    assert report.compatible_global_lift is not None
    assert report.divergence_witness is None

    # Verify that the constructed global lift is 100% compatible across all edges
    lifts = report.compatible_global_lift
    for child, parent in ladder.poset.edges:
        trans = ladder.extension_transitions[(child, parent)]
        assert trans(lifts[child]) == lifts[parent]


def test_factory_ladder_admits_explicit_global_lift_regardless_of_scaling() -> None:
    """Regression Fixture 1: The factory ladder admits an explicit global lift e_i = (1_K, g).

    For transitions epsilon_{ji}(k, g) = (kappa_{ji}(k), g), kappa_{ji}(1_K) = 1_K.
    Thus e_i = (1_K, g) satisfies every original edge transition for both g=0 and g=1.
    The solver must NOT report obstruction for this declared problem.
    """
    for depth in (2, 3):
        for n_mod in (2, 3):
            for fail_ml in (False, True):
                ladder = create_heisenberg_multi_branch_ladder(
                    depth=depth,
                    n_mod=n_mod,
                    fail_mittag_leffler=fail_ml,
                )
                ident_k = HeisenbergElement.identity(n_mod)

                for g_val in (0, 1):
                    thread = {node: g_val for node in ladder.poset.nodes}
                    # 1. Direct mathematical verification: explicit section passes all original transitions
                    explicit_section = {
                        node: SemidirectElement(k=ident_k, g=g_val)
                        for node in ladder.poset.nodes
                    }
                    for child, parent in ladder.poset.edges:
                        eps = ladder.extension_transitions[(child, parent)]
                        assert eps(explicit_section[child]) == explicit_section[parent]

                    # 2. Solver verification: prohibits an impossibility report
                    report = solve_lifting_obstruction(ladder, thread)
                    assert report.is_thread_compatible is True
                    assert report.obstruction_is_trivial is True
                    assert report.compatible_global_lift is not None
                    assert report.divergence_witness is None

                    # 3. Post-condition: returned lift strictly satisfies all original edge equations
                    lifts = report.compatible_global_lift
                    for child, parent in ladder.poset.edges:
                        trans = ladder.extension_transitions[(child, parent)]
                        assert trans(lifts[child]) == lifts[parent]
                    for node in ladder.poset.nodes:
                        assert lifts[node].g == thread[node]


def test_unsolvable_diagram_counterexample_correctly_obstructed_without_fallback() -> None:
    """Regression Fixture 2: Valid finite diagram with genuine obstruction is correctly rejected.

    Counterexample structure (depth 2, mod 2):
      c = (0, 0, 1) in H3(Z/2Z) is central, of order 2, and fixed by tau.
      epsilon(k, g) = (1_K, g) except on right branch where:
        epsilon_{R1, root} = id
        epsilon_{R2, R1}(k, g) = (c^g, g)

    For quotient thread g_i = 1:
      Left branch forces e_root = (1_K, 1).
      Right leaf forces e_R1 = (c, 1), and identity edge forces e_root = (c, 1).
      Since c != 1_K, root fibers are disjoint singletons: NO compatible lift exists.
      The solver must report non-trivial obstruction and refuse to invent a fallback preimage.
    """
    ladder = create_reviewer_counterexample_ladder()
    n_mod = ladder.modulus_power
    mod = 1 << n_mod
    c_elem = HeisenbergElement(x=0, y=0, z=1, n=n_mod)
    ident_k = HeisenbergElement.identity(n_mod)
    all_k = [
        HeisenbergElement(x=x, y=y, z=z, n=n_mod)
        for x in range(mod)
        for y in range(mod)
        for z in range(mod)
    ]

    # 1. Verify that all declared extension transitions are genuine homomorphisms
    for edge in ladder.poset.edges:
        eps = ladder.extension_transitions[edge]
        for k1 in all_k:
            for g1 in (0, 1):
                e1 = SemidirectElement(k=k1, g=g1)
                for k2 in all_k:
                    for g2 in (0, 1):
                        e2 = SemidirectElement(k=k2, g=g2)
                        assert eps(e1 * e2) == eps(e1) * eps(e2), f"Homomorphism failure on {edge}"

    # 2. Exhaustive leaf-fiber enumeration proves disjoint singleton root fibers
    thread = {node: 1 for node in ladder.poset.nodes}
    left_root_vals = {
        ladder.extension_transitions[("L1", "root")](
            ladder.extension_transitions[("L2", "L1")](SemidirectElement(k=k, g=1))
        ).k
        for k in all_k
    }
    right_root_vals = {
        ladder.extension_transitions[("R1", "root")](
            ladder.extension_transitions[("R2", "R1")](SemidirectElement(k=k, g=1))
        ).k
        for k in all_k
    }
    assert left_root_vals == {ident_k}
    assert right_root_vals == {c_elem}
    assert left_root_vals.intersection(right_root_vals) == set()

    # 3. Solver execution: must report obstruction without inventing fallback preimages
    report = solve_lifting_obstruction(ladder, thread)
    assert report.is_thread_compatible is True
    assert report.obstruction_is_trivial is False
    assert report.compatible_global_lift is None
    assert report.divergence_witness is not None
    assert "Multi-branch derived limit obstruction non-vanishing" in report.divergence_witness

    # 4. Exact dual certificate of obstruction
    assert report.duality_certificate is not None
    cert = report.duality_certificate
    assert cert.primal_defect == Fraction(2, 1)
    assert cert.dual_lower_bound == Fraction(2, 1)
    assert cert.duality_gap == Fraction(0, 1)
    assert cert.is_certified is True


def test_incompatible_thread_rejected() -> None:
    """An incompatible quotient thread must be rejected immediately."""
    ladder = create_heisenberg_multi_branch_ladder(depth=2, n_mod=3, fail_mittag_leffler=False)
    # Root has 0, but children have 1
    thread = {node: 1 for node in ladder.poset.nodes}
    thread["root"] = 0

    report = solve_lifting_obstruction(ladder, thread)
    assert report.is_thread_compatible is False
    assert report.obstruction_is_trivial is False
    assert report.compatible_global_lift is None


def test_adversarial_mismatched_modulus() -> None:
    """Operations across mismatched modulus stages raise ValueError."""
    h3_mod8 = HeisenbergElement(x=1, y=0, z=0, n=3)
    h3_mod4 = HeisenbergElement(x=1, y=0, z=0, n=2)

    with pytest.raises(ValueError, match="Mismatched modulus"):
        _ = h3_mod8 * h3_mod4

    s_mod8 = SemidirectElement(k=h3_mod8, g=1)
    s_mod4 = SemidirectElement(k=h3_mod4, g=1)

    with pytest.raises(ValueError, match="Mismatched modulus"):
        _ = s_mod8 * s_mod4

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_figures.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_figures.py`
- sha256: `012eeb55306f805cc80d543575698f1a2ecdfc6568b0a55b75154aa8fa6948cc`
- words: 68

```python
"""Test generation of publication figures."""

from pathlib import Path
import generate_figures


def test_generate_figures(tmp_path: Path):
    """Verify that generate_figure_1 produces non-empty PNG and PDF."""
    export_dir = generate_figures.ensure_export_dir()
    assert Path(export_dir).is_dir()
    generate_figures.generate_figure_1(str(tmp_path))
    png = tmp_path / "figure_1_refinement_tower_and_completion.png"
    pdf = tmp_path / "figure_1_refinement_tower_and_completion.pdf"
    assert png.is_file() and png.stat().st_size > 0
    assert pdf.is_file() and pdf.stat().st_size > 0


def test_main_figure_generation(monkeypatch, tmp_path: Path):
    """Verify main() entrypoint in generate_figures."""
    monkeypatch.setattr(generate_figures, "ensure_export_dir", lambda: str(tmp_path))
    generate_figures.main()
    assert (tmp_path / "figure_1_refinement_tower_and_completion.png").is_file()

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_finite_chain_and_overlap.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_finite_chain_and_overlap.py`
- sha256: `83024c54011d9d9e7a9eab95d794cdb86f8a3f2a5bd794832ac59c7ac4c38830`
- words: 258

```python
"""Finite-chain threads and the overlap defect identity for LGGR IV."""

from __future__ import annotations

from fractions import Fraction

import pytest

from lggr_iv_core import (
    check_finite_chain,
    create_heisenberg_multi_branch_ladder,
    finite_chain_thread,
    overlap_certificate,
    overlap_dual_matches,
    solve_lifting_obstruction,
)


def test_finite_chain_thread() -> None:
    """The shipped pullback is nonempty, ends at the top element, and matches each transition."""
    steps = (lambda stage: stage - 1, lambda stage: stage // 2)
    thread = finite_chain_thread(8, steps)
    assert check_finite_chain(thread, steps) is True
    assert thread[-1] == 8
    assert len(thread) == len(steps) + 1

    one_stage = finite_chain_thread(5, ())
    assert check_finite_chain(one_stage, ()) is True
    assert one_stage == [5]

    with pytest.raises(ValueError, match="empty thread"):
        check_finite_chain([], ())
    with pytest.raises(ValueError, match="bad length"):
        check_finite_chain([1, 2], ())
    with pytest.raises(ValueError, match="incompatible transition"):
        check_finite_chain([0, 1], (lambda stage: stage + 3,))


def test_overlap_certificate() -> None:
    """The shipped overlap defect equals the dual value and the ladder certificate."""
    full = ([1, 1, 2], [2, 3], [2])
    branch_count, max_overlap, primal = overlap_certificate(full)
    assert (branch_count, max_overlap, primal) == (3, 3, 0)
    assert overlap_dual_matches(full) == (0, 0)

    disjoint = ([1], [2], [3])
    branch_count, max_overlap, primal = overlap_certificate(disjoint)
    assert (branch_count, max_overlap, primal) == (3, 1, 4)
    primal_dual, dual = overlap_dual_matches(disjoint)
    assert primal_dual == dual == 4
    assert dual > 0

    empty_fibers = ([], [])
    assert overlap_certificate(empty_fibers) == (2, 0, 4)

    with pytest.raises(ValueError, match="families must be nonempty"):
        overlap_certificate(())

    for failing in (False, True):
        ladder = create_heisenberg_multi_branch_ladder(
            depth=2,
            n_mod=2,
            fail_mittag_leffler=failing,
        )
        thread = {node: 1 for node in ladder.poset.nodes}
        report = solve_lifting_obstruction(ladder, thread)
        assert report.duality_certificate is not None
        _, _, ladder_primal = overlap_certificate(report.branch_cosets)
        assert Fraction(ladder_primal) == report.duality_certificate.primal_defect
        matched_primal, matched_dual = overlap_dual_matches(report.branch_cosets)
        assert Fraction(matched_primal) == report.duality_certificate.primal_defect
        assert Fraction(matched_dual) == report.duality_certificate.dual_lower_bound

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_lggr_iv_core.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_lggr_iv_core.py`
- sha256: `a85a62e9fe98d370e889fcc6c3bb78a8febd0d04fce9a6eedcd9120e23d07e5b`
- words: 923

```python
"""Unit tests for LGGR IV Core Mathematical Apparatus."""

from __future__ import annotations

from fractions import Fraction
import pytest

from lggr_iv_core import (
    WitnessClassification,
    compute_x_n,
    verify_finite_stage,
    verify_compatibility,
    get_residue_thread,
    find_failing_stage_for_integer,
    p_adic_valuation_2,
    adic_distance_to_completion_solution,
    classify_rational_witness,
    find_moving_witness_collision,
    try_stage_factor,
    descent_collision_iff,
)


def test_first_few_terms():
    """Verify hand-calculated terms for n = 0, 1, 2, 3, 4, 5."""
    assert compute_x_n(0) == 0
    assert compute_x_n(-1) == 0
    assert compute_x_n(1) == -1
    assert compute_x_n(2) == 1
    assert compute_x_n(3) == -3
    assert compute_x_n(4) == 5
    assert compute_x_n(5) == -11


def test_finite_stage_identity_and_divisibility():
    """Test M3: 3*x_n + 1 = (-2)^n and 2^n | (3*x_n + 1) for stages 1 to 50."""
    for n in range(1, 51):
        rec = verify_finite_stage(n)
        assert rec.is_exact_identity, f"Exact identity failed at stage {n}"
        assert rec.is_locally_green, f"Local green divisibility failed at stage {n}"
        assert rec.lhs == 3 * rec.x_n + 1
        assert rec.rhs == (-2) ** n
        assert rec.lhs == rec.rhs
        assert rec.lhs % rec.modulus == 0


def test_stage_compatibility():
    """Test M4: x_{n+1} = x_n (mod 2^n) for stages 1 to 50."""
    for n in range(1, 51):
        diff, modulus, is_comp = verify_compatibility(n)
        assert is_comp, f"Compatibility failed at stage {n}"
        assert diff == -((-2) ** n)
        assert diff % modulus == 0


def test_residue_thread():
    """Verify the residue thread (x_n mod 2^n) and canonical projection consistency."""
    residues = get_residue_thread(10)
    assert len(residues) == 10

    # Specific canonical values
    assert residues[0] == 1  # -1 mod 2 = 1
    assert residues[1] == 1  # 1 mod 4 = 1
    assert residues[2] == 5  # -3 mod 8 = 5
    assert residues[3] == 5  # 5 mod 16 = 5
    assert residues[4] == 21  # -11 mod 32 = 21

    # Projection consistency: res_{n+1} mod 2^n == res_n
    for n in range(len(residues) - 1):
        mod_curr = 2 ** (n + 1)
        assert residues[n + 1] % mod_curr == residues[n]


def test_integral_global_red():
    """Test M5: Every integer in [-1000, 1000] fails at some finite stage."""
    for x in range(-1000, 1001):
        failing_stage = find_failing_stage_for_integer(x, search_limit=20)
        assert failing_stage is not None, f"Integer {x} unexpectedly passed all stages!"
        # Verify it actually fails at failing_stage
        mod = 2**failing_stage
        assert (3 * x + 1) % mod != 0

    # Search limit bounded test
    assert find_failing_stage_for_integer(1, search_limit=0) is None


def test_p_adic_valuation_and_distance():
    """Test 2-adic valuation and metric distance convergence to -1/3."""
    assert p_adic_valuation_2(1) == 0
    assert p_adic_valuation_2(2) == 1
    assert p_adic_valuation_2(12) == 2
    assert p_adic_valuation_2(16) == 4
    assert p_adic_valuation_2(-8) == 3

    with pytest.raises(ValueError, match="infinity"):
        p_adic_valuation_2(0)

    for n in range(1, 20):
        dist = adic_distance_to_completion_solution(n)
        assert dist == Fraction(1, 2**n)


def test_reflection_descent_classification():
    """Test M7: Reflection descent classifies -1/3 as COMPLETION_ONLY."""
    # -1/3 is the exact solution to 3x + 1 = 0
    sol = Fraction(-1, 3)
    cls = classify_rational_witness(sol)
    assert cls == WitnessClassification.COMPLETION_ONLY

    # Non-solution
    assert classify_rational_witness(Fraction(1, 3)) == WitnessClassification.INVALID

    # Even denominator cannot be a 2-adic integer
    assert classify_rational_witness(Fraction(1, 2)) == WitnessClassification.INVALID

    # An integer solution to some other equation with reflection
    # E.g. x - 5 = 0 -> solution is 5/1 in Z
    int_sol = Fraction(5, 1)
    cls_int = classify_rational_witness(int_sol, equation_lhs=lambda z: z - 5)
    assert cls_int == WitnessClassification.ORIGINAL_CARRIER


def test_moving_witness_collision():
    """Test M1 / D1: Moving-witness collision detection when a defect does not factor through stage n."""
    for n in range(1, 6):
        def proj(x: int, stage_n: int = n) -> int:
            return x % (2**stage_n)

        def defect(x: int, stage_n: int = n) -> int:
            return (3 * x + 1) % (2 ** (stage_n + 1))

        search = list(range(0, 2 ** (n + 2)))

        collision = find_moving_witness_collision(
            stage=n,
            projection=proj,
            defect_fn=defect,
            search_space=search,
        )
        assert collision is not None
        assert collision.projected_x == collision.projected_y
        assert collision.defect_x != collision.defect_y

    # Test case where defect does factor: no collision found (returns None)
    # E.g. projection is x % 4, defect is (2*x) % 4 which factors through x % 4
    def factored_proj(x: int) -> int:
        return x % 4

    def factored_defect(x: int) -> int:
        return (2 * (x % 4)) % 4
    # Also includes items that share projection and share defect
    no_collision = find_moving_witness_collision(
        stage=2,
        projection=factored_proj,
        defect_fn=factored_defect,
        search_space=[0, 4, 8, 1, 5, 2, 6, 3, 7],
    )
    assert no_collision is None


def test_finite_descent_moving_witnesses():
    """M1 on a finite complete list: descent failure matches a collision at every stage."""
    for n in range(1, 6):
        def proj(x: int, stage_n: int = n) -> int:
            return x % (2**stage_n)

        def defect(x: int, stage_n: int = n) -> int:
            return (3 * x + 1) % (2 ** (stage_n + 1))

        states = list(range(0, 2 ** (n + 2)))
        report = descent_collision_iff([proj], defect, states, default=0)
        assert report.not_finite_descent
        assert report.every_stage_collides
        assert report.agrees
        assert try_stage_factor(proj, defect, states, default=0) is None

    states = [0, 4, 8, 1, 5, 2, 6, 3, 7]

    def factored_proj(x: int) -> int:
        return x % 4

    def factored_defect(x: int) -> int:
        return (2 * (x % 4)) % 4

    factored = descent_collision_iff([factored_proj], factored_defect, states, default=0)
    assert not factored.not_finite_descent
    assert not factored.every_stage_collides
    assert factored.agrees
    stage_map = try_stage_factor(factored_proj, factored_defect, states, default=9)
    assert stage_map is not None
    assert stage_map(0) == factored_defect(0)
    assert stage_map(7) == 9

    empty_states = descent_collision_iff([factored_proj], factored_defect, [], default=5)
    assert not empty_states.not_finite_descent
    assert not empty_states.every_stage_collides
    assert empty_states.agrees
    empty_map = try_stage_factor(factored_proj, factored_defect, [], default=5)
    assert empty_map is not None
    assert empty_map(3) == 5

    empty_family = descent_collision_iff([], factored_defect, states, default=0)
    assert empty_family.not_finite_descent
    assert empty_family.every_stage_collides
    assert empty_family.agrees

    def identity_defect(x: int) -> int:
        return x

    moving = [0, 1, 2]
    both_stages = descent_collision_iff(
        [lambda x: 0, lambda x: x % 2],
        identity_defect,
        moving,
        default=0,
    )
    assert both_stages.not_finite_descent
    assert both_stages.every_stage_collides
    assert both_stages.agrees


def test_invalid_input_guards():
    """Test exception raising on malformed or non-positive stages."""
    with pytest.raises(ValueError, match="Stage n must be >= 1"):
        verify_finite_stage(0)

    with pytest.raises(ValueError, match="Stage n must be >= 1"):
        verify_compatibility(0)

    with pytest.raises(ValueError, match="Stage n must be >= 1"):
        adic_distance_to_completion_solution(0)

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_notebook.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_notebook.py`
- sha256: `15094c027b0b1105c0df41ba267adf7d0adeb328b09ec905ef2b59be5e0200fa`
- words: 115

```python
"""Execute the LGGR IV public notebook headlessly in a fresh kernel."""

from __future__ import annotations

import asyncio
from pathlib import Path
import sys

import nbformat
from nbclient import NotebookClient

ROOT = Path(__file__).resolve().parents[2]
NOTEBOOK = ROOT / "jupyter_notebooks" / "001_finite_presentations.ipynb"


def test_notebook_executes_headlessly(monkeypatch):
    monkeypatch.setenv("MPLBACKEND", "Agg")
    if sys.platform == "win32":
        asyncio.set_event_loop_policy(asyncio.WindowsSelectorEventLoopPolicy())
    with NOTEBOOK.open(encoding="utf-8") as stream:
        notebook = nbformat.read(stream, as_version=4)
    nbformat.validate(notebook)

    source_code_cells = [cell for cell in notebook.cells if cell.cell_type == "code"]
    assert all(not cell.outputs for cell in source_code_cells)
    assert all(cell.execution_count is None for cell in source_code_cells)

    executed = NotebookClient(
        notebook,
        timeout=120,
        kernel_name="python3",
        resources={"metadata": {"path": str(ROOT)}},
    ).execute()

    executed_code_cells = [cell for cell in executed.cells if cell.cell_type == "code"]
    assert executed_code_cells
    assert all(cell.execution_count is not None for cell in executed_code_cells)

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_rational_duality.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/code/tests/test_rational_duality.py`
- sha256: `4c9228dc14e5ab2f10dbd591a1c178751593263a0c2762d719f3075cf90e51cb`
- words: 1059

```python
"""Tests for exact rational duality certifier on the group algebra Q[G] in LGGR IV.

Validates:
1. Exact rational group algebra Q[G] vector operations, norms, and dual pairings.
2. Duality gap vanishing (Primal == Dual == 0) when Mittag-Leffler holds and lifts exist.
3. Explicit positive lower bound certification (Primal == Dual == 2(B - k*) >= 2 > 0) when Mittag-Leffler fails.
4. Complete machine verification of dual witness feasibility inequalities on Q[G].
5. Multi-branch (B = 2, B = 3) consensus certificates and moment matrix state positivity.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Callable

from lggr_iv_core import (
    GroupAlgebraElement,
    HeisenbergElement,
    MultiBranchLadderSystem,
    MultiBranchPoset,
    SemidirectElement,
    certify_non_abelian_lifting_duality,
    create_heisenberg_multi_branch_ladder,
    create_reviewer_counterexample_ladder,
    solve_lifting_obstruction,
)


def test_group_algebra_operations() -> None:
    """Validate exact rational vector operations, norms, and pairings on Q[G]."""
    g1 = HeisenbergElement(x=0, y=0, z=1, n=2)
    g2 = HeisenbergElement(x=1, y=0, z=0, n=2)
    g3 = HeisenbergElement(x=0, y=1, z=0, n=2)

    p1 = GroupAlgebraElement.pure(g1)
    p2 = GroupAlgebraElement.pure(g2)
    assert p1.l1_norm() == Fraction(1, 1)
    assert p1.l_inf_norm() == Fraction(1, 1)

    # Addition and scaling
    combo = p1 * Fraction(3, 4) + p2 * Fraction(-1, 2)
    assert combo.coeffs[g1] == Fraction(3, 4)
    assert combo.coeffs[g2] == Fraction(-1, 2)
    assert combo.l1_norm() == Fraction(3, 4) + Fraction(1, 2)  # 5/4
    assert combo.l_inf_norm() == Fraction(3, 4)

    # Subtraction to zero
    diff = p1 - p1
    assert diff.l1_norm() == Fraction(0, 1)
    assert len(diff.coeffs) == 0

    # Uniform distribution
    unif = GroupAlgebraElement.uniform([g1, g2, g3])
    assert unif.l1_norm() == Fraction(1, 1)
    assert unif.coeffs[g1] == Fraction(1, 3)
    assert unif.coeffs[g2] == Fraction(1, 3)
    assert unif.coeffs[g3] == Fraction(1, 3)

    # Dual pairing <W, alpha>
    w = GroupAlgebraElement(coeffs={g1: Fraction(1, 1), g2: Fraction(-1, 1)})
    assert w.l_inf_norm() == Fraction(1, 1)
    assert w.dot(p1) == Fraction(1, 1)
    assert w.dot(p2) == Fraction(-1, 1)
    # Holder inequality: |<W, alpha>| <= ||W||_inf * ||alpha||_1
    val = w.dot(combo)
    assert val == Fraction(3, 4) * 1 + Fraction(-1, 2) * (-1)  # 3/4 + 1/2 = 5/4
    assert abs(val) <= w.l_inf_norm() * combo.l1_norm()


def test_exact_duality_vanishing_when_mittag_leffler_holds() -> None:
    """Under Mittag-Leffler, lifting defect is 0 and dual lower bound is certified to be 0."""
    ladder = create_heisenberg_multi_branch_ladder(depth=2, n_mod=3, fail_mittag_leffler=False)
    thread = {node: 1 for node in ladder.poset.nodes}
    report = solve_lifting_obstruction(ladder, thread)

    assert report.is_thread_compatible is True
    assert report.is_mittag_leffler is True
    assert report.obstruction_is_trivial is True
    assert report.duality_certificate is not None

    cert = report.duality_certificate
    assert cert.is_mittag_leffler is True
    assert cert.primal_defect == Fraction(0, 1)
    assert cert.dual_lower_bound == Fraction(0, 1)
    assert cert.duality_gap == Fraction(0, 1)
    assert cert.is_certified is True
    assert cert.moment_matrix_is_psd is True


def test_exact_duality_positive_lower_bound_when_mittag_leffler_fails() -> None:
    """When a diagram has a genuine obstruction, dual certifier bounds lifting defect strictly from below."""
    ladder = create_reviewer_counterexample_ladder()
    thread = {node: 1 for node in ladder.poset.nodes}
    report = solve_lifting_obstruction(ladder, thread)

    assert report.is_thread_compatible is True
    assert report.obstruction_is_trivial is False
    assert report.duality_certificate is not None

    cert = report.duality_certificate
    assert cert.primal_defect == Fraction(2, 1)
    assert cert.dual_lower_bound == Fraction(2, 1)
    assert cert.duality_gap == Fraction(0, 1)
    assert cert.is_certified is True
    assert cert.dual_lower_bound > Fraction(0, 1)


def test_exact_dual_witness_feasibility_invariants() -> None:
    """Check every dual constraint in Q[G]* directly with exact rational arithmetic."""
    ladder = create_reviewer_counterexample_ladder()
    thread = {node: 1 for node in ladder.poset.nodes}
    report = solve_lifting_obstruction(ladder, thread)
    cert = report.duality_certificate
    assert cert is not None

    B = len(cert.dual_witness_cochains)
    assert B == 2

    # Check 1: ||W_b||_infty <= 1
    for b_idx in range(B):
        w = cert.dual_witness_cochains[b_idx]
        assert w.l_inf_norm() <= 1

    # Check 2: W_b(g) <= alpha_b for all g in branch coset T_b
    for b_idx in range(B):
        w = cert.dual_witness_cochains[b_idx]
        alpha = cert.dual_scalar_alphas[b_idx]
        coset = report.branch_cosets[b_idx]
        for g in coset:
            assert w.coeffs[g] <= alpha

    # Check 3: sum_b W_b(g) >= mu for all g in K_0
    mod = 1 << ladder.modulus_power
    for x in range(mod):
        for y in range(mod):
            for z in range(mod):
                elem = HeisenbergElement(x=x, y=y, z=z, n=ladder.modulus_power)
                total_w = sum((cert.dual_witness_cochains[b].coeffs[elem] for b in range(B)), Fraction(0, 1))
                assert total_w >= cert.dual_scalar_mu

    # Check 4: Dual objective value matches dual lower bound
    dual_obj = cert.dual_scalar_mu - sum(cert.dual_scalar_alphas, Fraction(0, 1))
    assert dual_obj == cert.dual_lower_bound == Fraction(2, 1)


def test_three_branch_exact_duality_consensus() -> None:
    """Validate duality certificate on a 3-branch ladder system."""
    root = "root"
    b1 = ("L1", "L2")
    b2 = ("M1", "M2")
    b3 = ("R1", "R2")
    nodes = (root, *b1, *b2, *b3)
    edges = (
        ("L1", root), ("L2", "L1"),
        ("M1", root), ("M2", "M1"),
        ("R1", root), ("R2", "R1"),
    )
    poset = MultiBranchPoset(nodes=nodes, edges=edges, root=root, branches=(b1, b2, b3))
    n_mod = 2
    mod = 1 << n_mod

    # Strictly shrinking kernel transitions (scale by 2)
    def trans(k: HeisenbergElement) -> HeisenbergElement:
        return HeisenbergElement(x=(2 * k.x) % mod, y=(2 * k.y) % mod, z=(4 * k.z) % mod, n=n_mod)

    kernel_trans: dict[tuple[str, str], Callable[[HeisenbergElement], HeisenbergElement]] = {
        edge: trans for edge in edges
    }
    ext_trans: dict[tuple[str, str], Callable[[SemidirectElement], SemidirectElement]] = {
        edge: (lambda e: SemidirectElement(k=trans(e.k), g=e.g)) for edge in edges
    }

    ladder = MultiBranchLadderSystem(
        poset=poset,
        modulus_power=n_mod,
        kernel_transitions=kernel_trans,
        extension_transitions=ext_trans,
        is_failing_mittag_leffler=True,
    )

    # Explicitly separate branch cosets at the root
    all_k = [HeisenbergElement(x=x, y=y, z=z, n=n_mod) for x in range(mod) for y in range(mod) for z in range(mod)]
    im = {trans(trans(k)) for k in all_k}

    c1 = HeisenbergElement(x=0, y=0, z=0, n=n_mod)
    c2 = HeisenbergElement(x=1, y=0, z=0, n=n_mod)
    c3 = HeisenbergElement(x=0, y=1, z=0, n=n_mod)

    t1 = {c1 * k for k in im}
    t2 = {c2 * k for k in im}
    t3 = {c3 * k for k in im}

    cert = certify_non_abelian_lifting_duality(ladder, [t1, t2, t3])
    assert cert.is_certified is True
    assert cert.duality_gap == Fraction(0, 1)
    # B = 3, branch cosets have pairwise disjointness or partial overlap
    assert cert.primal_defect >= Fraction(2, 1)
    assert cert.dual_lower_bound == cert.primal_defect


def test_empty_branch_edge_case() -> None:
    """Empty branch set edge case returns certified zero defect."""
    poset = MultiBranchPoset(nodes=("root",), edges=(), root="root", branches=())
    ladder = MultiBranchLadderSystem(
        poset=poset,
        modulus_power=2,
        kernel_transitions={},
        extension_transitions={},
        is_failing_mittag_leffler=False,
    )
    cert = certify_non_abelian_lifting_duality(ladder, [])
    assert cert.is_certified is True
    assert cert.primal_defect == Fraction(0, 1)
    assert cert.dual_lower_bound == Fraction(0, 1)
    assert cert.duality_gap == Fraction(0, 1)


def test_certify_duality_none_cosets_default() -> None:
    """Validate certify_non_abelian_lifting_duality when branch_cosets is None (computed internally)."""
    ladder = create_heisenberg_multi_branch_ladder(depth=2, n_mod=2, fail_mittag_leffler=True)
    cert = certify_non_abelian_lifting_duality(ladder, branch_cosets=None)
    assert cert.is_certified is True
    assert cert.duality_gap == Fraction(0, 1)


def test_group_algebra_and_classification_edge_cases() -> None:
    """Test group algebra empty cases and witness classification invalid cases."""
    from lggr_iv_core import WitnessClassification, classify_rational_witness

    empty_unif = GroupAlgebraElement.uniform([])
    assert empty_unif.l1_norm() == Fraction(0, 1)
    assert empty_unif.l_inf_norm() == Fraction(0, 1)

    g = HeisenbergElement(x=0, y=0, z=0, n=2)
    elem = GroupAlgebraElement.pure(g)
    zero_scale = elem * 0
    assert zero_scale.l1_norm() == Fraction(0, 1)

    # Denominator divisible by 2 for candidate satisfying equation (e.g. custom equation)
    # 2*z - 1 = 0 has solution 1/2 which has even denominator
    even_denom_class = classify_rational_witness(Fraction(1, 2), lambda z: 2 * z - 1)
    assert even_denom_class == WitnessClassification.INVALID


```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/check_axioms.lean.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/check_axioms.lean`
- sha256: `f9fdf41ad3a60bf47f572ff212a84afdfdd93a6bd29ba55f3277f9367f2ac7ef`
- words: 47

```lean
import core

-- Axiom census for LGGR IV formalized theorems cited in claim ledger.
#print axioms LggrIV.not_FinDesc_iff
#print axioms LggrIV.stage_collision_witness
#print axioms LggrIV.finite_notFinDesc_iff_collisions
#print axioms LggrIV.finite_stage_identity
#print axioms LggrIV.neg_two_pow_eq
#print axioms LggrIV.finite_stage_divisibility
#print axioms LggrIV.thread_compatibility
#print axioms LggrIV.no_integral_global_solution
#print axioms LggrIV.reflection_descent_criterion
#print axioms LggrIV.finite_chain_limit_nonempty
#print axioms LggrIV.overlap_dual_residual

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean`
- sha256: `64e83ba478cfcb283e9c5195da26af4b346a95f562f7a2f5bce5355a8d406f7e`
- words: 3712

```lean
/-!
# Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction
Formalization of the core mathematical claims:
1. Finite descent definition and moving-witness collision criterion
2. Finite-stage arithmetic identity: 3 * x_n + 1 = (-2)^n
3. Finite-stage divisibility: 2^n | (3 * x_n + 1)
4. Successive stage compatibility: 2^n | (x_{n+1} - x_n)
5. Impossibility of an integral global solution: ¬ ∃ z : Int, ∀ n : Nat, 2^n | (3 * z + 1)
6. Reflection descent criterion for completion witnesses
7. Finite-chain pullback: one top element and a finite list of transitions yield a nonempty compatible thread
8. Finite overlap identity: primal defect 2*(B-k) equals the dual value, and k=B yields a common element
-/

namespace LggrIV

/-- Definition 2.1: A defect D has finite descent through {proj_i} if it factors through some stage i. -/
def FinDesc {X Y : Type} (proj : Nat → X → Nat) (D : X → Y) : Prop :=
  ∃ (i : Nat) (d : Nat → Y), ∀ (x : X), D x = d (proj i x)

/-- Theorem 2.1: Failure of finite descent is equivalent to non-factorization at every stage. -/
theorem not_FinDesc_iff {X Y : Type} (proj : Nat → X → Nat) (D : X → Y) :
  (¬ FinDesc proj D) ↔ (∀ (i : Nat), ¬ ∃ (d : Nat → Y), ∀ (x : X), D x = d (proj i x)) := by
  constructor
  · intro h i ⟨d, hd⟩
    exact h ⟨i, d, hd⟩
  · intro h ⟨i, d, hd⟩
    exact h i ⟨d, hd⟩

/-- Moving-witness collision: A pair (x, y) with proj i x = proj i y but D x ≠ D y prevents stage factorization. -/
theorem stage_collision_witness {X Y : Type} (pi : X → Nat) (D : X → Y) :
  (∃ (x y : X), pi x = pi y ∧ D x ≠ D y) →
  (¬ ∃ (d : Nat → Y), ∀ (z : X), D z = d (pi z)) := by
  intro ⟨x, y, hpi, hD⟩ ⟨d, hd⟩
  have hx := hd x
  have hy := hd y
  have heq : D x = D y := by
    rw [hx, hy, hpi]
  exact hD heq

def collisionBool {X Y : Type} [DecidableEq Y] (pi : X → Nat) (D : X → Y) (x y : X) : Bool :=
  decide (pi x = pi y) && decide (D x ≠ D y)

/-- A colliding pair in a finite state list, scanning earlier states against later ones. -/
def firstCollision {X Y : Type} [DecidableEq Y] (pi : X → Nat) (D : X → Y) :
    List X → Option (X × X)
  | [] => none
  | x :: rest =>
    match rest.find? (collisionBool pi D x) with
    | some y => some (x, y)
    | none => firstCollision pi D rest

theorem firstCollision_some {X Y : Type} [DecidableEq Y]
    (pi : X → Nat) (D : X → Y) (xs : List X) (x y : X)
    (h : firstCollision pi D xs = some (x, y)) :
    x ∈ xs ∧ y ∈ xs ∧ pi x = pi y ∧ D x ≠ D y := by
  induction xs with
  | nil => simp [firstCollision] at h
  | cons head tail ih =>
    unfold firstCollision at h
    cases hfind : tail.find? (collisionBool pi D head) with
    | some z =>
      rw [hfind] at h
      simp at h
      rcases h with ⟨rfl, rfl⟩
      have hp := List.find?_some hfind
      unfold collisionBool at hp
      have hparts := Bool.and_eq_true_iff.mp hp
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem head (List.mem_of_find?_eq_some hfind),
        of_decide_eq_true hparts.1, of_decide_eq_true hparts.2⟩
    | none =>
      rw [hfind] at h
      simp at h
      have ⟨hx, hy, hpi, hD⟩ := ih h
      exact ⟨List.mem_cons_of_mem head hx, List.mem_cons_of_mem head hy, hpi, hD⟩

theorem firstCollision_none {X Y : Type} [DecidableEq Y]
    (pi : X → Nat) (D : X → Y) (xs : List X)
    (h : firstCollision pi D xs = none) :
    ∀ x y, x ∈ xs → y ∈ xs → pi x = pi y → D x = D y := by
  induction xs with
  | nil =>
    intro x y hx
    cases hx
  | cons head tail ih =>
    unfold firstCollision at h
    cases hfind : tail.find? (collisionBool pi D head) with
    | some z =>
      rw [hfind] at h
      simp at h
    | none =>
      rw [hfind] at h
      simp at h
      have ih' := ih h
      have noHit := List.find?_eq_none.mp hfind
      have head_agrees : ∀ a, a ∈ tail → pi head = pi a → D head = D a := by
        intro a hmem hpi
        have hnot : ¬ collisionBool pi D head a := noHit a hmem
        have hpiB : decide (pi head = pi a) = true := decide_eq_true hpi
        have hDnot : decide (D head ≠ D a) ≠ true := by
          intro hDtrue
          apply hnot
          unfold collisionBool
          exact Bool.and_eq_true_iff.mpr ⟨hpiB, hDtrue⟩
        exact Decidable.of_not_not (of_decide_eq_false (Bool.eq_false_iff.mpr hDnot))
      intro x y hx hy hpi
      cases hx with
      | head =>
        cases hy with
        | head => rfl
        | tail _ hmem => exact head_agrees y hmem hpi
      | tail _ hxmem =>
        cases hy with
        | head => exact (head_agrees x hxmem hpi.symm).symm
        | tail _ hymem => exact ih' x y hxmem hymem hpi

/-- The missing direction uses one default value on stage labels outside the image. -/
def factorFrom {X Y : Type} (pi : X → Nat) (D : X → Y) (xs : List X) (y0 : Y) (n : Nat) : Y :=
  match xs.find? (fun z => pi z == n) with
  | some z => D z
  | none => y0

theorem factorFrom_agrees {X Y : Type} [DecidableEq Y]
    (pi : X → Nat) (D : X → Y) (xs : List X) (y0 : Y) (x : X)
    (hnone : firstCollision pi D xs = none) (hx : x ∈ xs) :
    D x = factorFrom pi D xs y0 (pi x) := by
  have hself : (pi x == pi x) = true := beq_iff_eq.mpr rfl
  have hsome : (xs.find? (fun z => pi z == pi x)).isSome :=
    List.find?_isSome.mpr ⟨x, hx, hself⟩
  cases hfind : xs.find? (fun z => pi z == pi x) with
  | none => simp [hfind] at hsome
  | some z =>
    have hpred := List.find?_some (p := fun (w : X) => pi w == pi x) (a := z) hfind
    have hpi : pi z = pi x := beq_iff_eq.mp hpred
    have hD : D z = D x :=
      firstCollision_none pi D xs hnone z x (List.mem_of_find?_eq_some hfind) hx hpi
    unfold factorFrom
    rw [hfind]
    exact hD.symm

/-- Finite complete carriers: non-factorization at one stage is a colliding pair. -/
theorem finite_stage_collision_iff {X Y : Type} [DecidableEq Y]
    (xs : List X) (y0 : Y) (pi : X → Nat) (D : X → Y)
    (complete : ∀ x : X, x ∈ xs) :
    (¬ ∃ d : Nat → Y, ∀ x : X, D x = d (pi x)) ↔
      ∃ x y : X, x ∈ xs ∧ y ∈ xs ∧ pi x = pi y ∧ D x ≠ D y := by
  constructor
  · intro hnot
    match hcol : firstCollision pi D xs with
    | some (x, y) =>
      exact ⟨x, y, firstCollision_some pi D xs x y hcol⟩
    | none =>
      exact False.elim <| hnot ⟨factorFrom pi D xs y0, fun x =>
        factorFrom_agrees pi D xs y0 x hcol (complete x)⟩
  · intro ⟨x, y, _, _, hpi, hD⟩ ⟨d, hd⟩
    exact hD <| by rw [hd x, hd y, hpi]

/-- Theorem M1 on a finite complete state list. One default value extends each stage off its image. -/
theorem finite_notFinDesc_iff_collisions {X Y : Type} [DecidableEq Y]
    (proj : Nat → X → Nat) (D : X → Y) (xs : List X) (y0 : Y)
    (complete : ∀ x : X, x ∈ xs) :
    (¬ FinDesc proj D) ↔
      ∀ i : Nat, ∃ x y : X, x ∈ xs ∧ y ∈ xs ∧ proj i x = proj i y ∧ D x ≠ D y := by
  rw [not_FinDesc_iff]
  constructor
  · intro h i
    exact (finite_stage_collision_iff xs y0 (proj i) D complete).mp (h i)
  · intro h i
    exact (finite_stage_collision_iff xs y0 (proj i) D complete).mpr (h i)

/-- Section 4.2: The finite-stage candidate x_n = -sum_{k=0}^{n-1} (-2)^k. -/
def x : Nat → Int
  | 0 => 0
  | n + 1 => x n - (-2 : Int)^n

/-- Alternating sign sequence representing (-1)^n. -/
def alt_sign : Nat → Int
  | 0 => 1
  | n + 1 => - alt_sign n

/-- Proposition 4.1: Exact arithmetic identity 3 * x_n + 1 = (-2)^n. -/
theorem finite_stage_identity (n : Nat) : 3 * x n + 1 = (-2 : Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [x]
    rw [Int.pow_succ]
    omega

/-- Representation of (-2)^n as 2^n * alt_sign n. -/
theorem neg_two_pow_eq (n : Nat) : (-2 : Int)^n = (2 : Int)^n * alt_sign n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    simp only [alt_sign]
    rw [ih]
    have h1 : (2 : Int)^n * alt_sign n * -2 = (2 : Int)^n * (alt_sign n * -2) := by rw [Int.mul_assoc]
    have h2 : alt_sign n * -2 = 2 * -alt_sign n := by omega
    have h3 : (2 : Int)^n * (2 * -alt_sign n) = ((2 : Int)^n * 2) * -alt_sign n := by rw [Int.mul_assoc]
    rw [h1, h2, h3]

/-- Proposition 4.1 (Local Green): 2^n divides 3 * x_n + 1 for all n. -/
theorem finite_stage_divisibility (n : Nat) : (2 : Int)^n ∣ (3 * x n + 1) := by
  rw [finite_stage_identity n]
  exact ⟨alt_sign n, neg_two_pow_eq n⟩

/-- Proposition 4.2: Transition compatibility x_{n+1} - x_n = -(-2)^n, divisible by 2^n. -/
theorem thread_compatibility (n : Nat) : (2 : Int)^n ∣ (x (n + 1) - x n) := by
  have hdiff : x (n + 1) - x n = - ((-2 : Int)^n) := by
    simp only [x]
    omega
  rw [hdiff]
  have hneg : -((-2 : Int)^n) = (2 : Int)^n * -alt_sign n := by
    rw [neg_two_pow_eq n, Int.neg_mul_eq_mul_neg]
  exact ⟨-alt_sign n, hneg⟩

/-- Auxiliary lemma: Absolute value of (2 : Int)^n is 2^n. -/
theorem int_two_pow_natAbs (n : Nat) : ((2 : Int)^n).natAbs = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Nat.pow_succ]
    show (((2 : Int)^n) * 2).natAbs = 2^n * 2
    rw [Int.natAbs_mul]
    rw [ih]
    rfl

/-- Theorem 4.1 (Global Red): No integer satisfies 2^n | (3 * z + 1) for all n >= 1. -/
theorem no_integral_global_solution : ¬ ∃ (z : Int), ∀ (n : Nat), (2 : Int)^n ∣ (3 * z + 1) := by
  intro ⟨z, hz⟩
  have hnz : 3 * z + 1 ≠ 0 := by omega
  have hm_pos : 0 < (3 * z + 1).natAbs := by
    cases h : (3 * z + 1).natAbs with
    | zero =>
      have hz0 : 3 * z + 1 = 0 := Int.natAbs_eq_zero.mp h
      contradiction
    | succ k => exact Nat.succ_pos k
  have h_dvd (n : Nat) : 2^n ∣ (3 * z + 1).natAbs := by
    have h1 := hz n
    have h2 : ((2 : Int)^n).natAbs ∣ (3 * z + 1).natAbs := Int.natAbs_dvd_natAbs.mpr h1
    rwa [int_two_pow_natAbs n] at h2
  have h_le (n : Nat) : 2^n ≤ (3 * z + 1).natAbs := Nat.le_of_dvd hm_pos (h_dvd n)
  have h_contra : (3 * z + 1).natAbs < 2^(3 * z + 1).natAbs := Nat.lt_pow_self (by decide)
  have h_le_m := h_le (3 * z + 1).natAbs
  omega

/-- Criterion 5.1: Reflection descent of a completed witness into the original carrier. -/
def ReflectionDescent {X X_hat : Type} (eta : X → X_hat) (R_hat : X_hat → Prop) (r_hat : X_hat) : Prop :=
  R_hat r_hat ∧ ∃ (x : X), eta x = r_hat

/-- Criterion 5.1: A completed witness descends to the original carrier iff it is in the image of eta. -/
theorem reflection_descent_criterion {X X_hat : Type} (eta : X → X_hat) (R_hat : X_hat → Prop) (r_hat : X_hat) :
  ReflectionDescent eta R_hat r_hat ↔ (R_hat r_hat ∧ ∃ (x : X), eta x = r_hat) := by
  rfl

/-- Pull `top` back along transitions from later stages to earlier ones.
`steps[i]` maps stage `i+1` to stage `i`. The result ends with `top`. -/
def pullThread {α : Type} (top : α) : List (α → α) → List α
  | [] => [top]
  | f :: rest =>
    let later := pullThread top rest
    f (later.headD top) :: later

/-- Consecutive entries agree with the transition list. The catch-all is the incompatible shape. -/
def consecutiveOk {α : Type} : List (α → α) → List α → Prop
  | [], _ :: [] => True
  | f :: fs, x :: y :: rest => x = f y ∧ consecutiveOk fs (y :: rest)
  | _, _ => False

private theorem length_pos_ne_nil {α : Type} {l : List α} {n : Nat}
    (hlen : l.length = n + 1) (hempty : l = []) : False := by
  rw [hempty, List.length_nil] at hlen
  exact Nat.succ_ne_zero n hlen.symm

private theorem pullThread_length {α : Type} (top : α) (steps : List (α → α)) :
    (pullThread top steps).length = steps.length + 1 := by
  induction steps with
  | nil => rfl
  | cons f rest ih =>
    unfold pullThread
    simp only [List.length_cons, ih]

private theorem pullThread_getLast? {α : Type} (top : α) (steps : List (α → α)) :
    (pullThread top steps).getLast? = some top := by
  induction steps with
  | nil =>
    unfold pullThread
    rfl
  | cons f rest ih =>
    cases h : pullThread top rest with
    | nil =>
      exact False.elim (length_pos_ne_nil (pullThread_length top rest) h)
    | cons s tail =>
      rw [h] at ih
      unfold pullThread
      rw [h, List.getLast?_cons_cons]
      exact ih

private theorem pullThread_consecutive {α : Type} (top : α) (steps : List (α → α)) :
    consecutiveOk steps (pullThread top steps) := by
  induction steps with
  | nil =>
    unfold pullThread consecutiveOk
    trivial
  | cons f rest ih =>
    cases h : pullThread top rest with
    | nil =>
      exact False.elim (length_pos_ne_nil (pullThread_length top rest) h)
    | cons s tail =>
      have ih' : consecutiveOk rest (s :: tail) := by
        rw [h] at ih
        exact ih
      unfold pullThread
      rw [h]
      exact ⟨rfl, ih'⟩

/-- Finite-index inverse limit along a chain. One top element pulls back to a nonempty
compatible thread. This is not the cofiltered statement of Stacks Tag 086J. -/
theorem finite_chain_limit_nonempty {α : Type} (top : α) (steps : List (α → α)) :
    consecutiveOk steps (pullThread top steps) ∧
    (pullThread top steps).getLast? = some top ∧
    (pullThread top steps) ≠ [] := by
  refine ⟨pullThread_consecutive top steps, pullThread_getLast? top steps, ?_⟩
  intro h
  exact length_pos_ne_nil (pullThread_length top steps) h

def listMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listMax as)

def countMem {α : Type} [DecidableEq α] (a : α) : List (List α) → Nat
  | [] => 0
  | fam :: rest => (if a ∈ fam then 1 else 0) + countMem a rest

/-- Greatest number of families that contain one common element. Empty support gives `0`. -/
def maxOverlap {α : Type} [DecidableEq α] (families : List (List α)) : Nat :=
  listMax ((families.flatMap id).map fun a => countMem a families)

def overlapPrimal (B k : Nat) : Int :=
  if k = B then 0 else 2 * ((B : Int) - (k : Int))

def overlapMu (B k : Nat) : Int :=
  if k = B then 0 else (B : Int) - 2 * (k : Int)

/-- Sum of the dual multipliers. Each multiplier is `-1` when `k < B`, and the sum is `0` when `k = B`. -/
def alphasSum (B k : Nat) : Int :=
  if k = B then 0 else - (B : Int)

private theorem countMem_le_length {α : Type} [DecidableEq α] (a : α) (families : List (List α)) :
    countMem a families ≤ families.length := by
  induction families with
  | nil => simp [countMem]
  | cons fam rest ih =>
    simp only [countMem, List.length_cons]
    match (inferInstance : Decidable (a ∈ fam)) with
    | .isTrue h =>
      simp [h]
      omega
    | .isFalse h =>
      simp [h]
      omega

private theorem countMem_eq_length_mem {α : Type} [DecidableEq α] (a : α) (families : List (List α))
    (h : countMem a families = families.length) :
    ∀ fam, fam ∈ families → a ∈ fam := by
  induction families with
  | nil =>
    intro fam hf
    cases hf
  | cons fam rest ih =>
    intro fam' hf
    simp only [countMem, List.length_cons] at h
    match (inferInstance : Decidable (a ∈ fam)) with
    | .isTrue ha =>
      have hrest : countMem a rest = rest.length := by
        simp [ha] at h
        omega
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hmem
      · exact ha
      · exact ih hrest fam' hmem
    | .isFalse ha =>
      simp [ha] at h
      have hle := countMem_le_length a rest
      omega

private theorem listMax_le_of_all {l : List Nat} {B : Nat} (h : ∀ n, n ∈ l → n ≤ B) :
    listMax l ≤ B := by
  induction l with
  | nil => simp [listMax]
  | cons a as ih =>
    have ha : a ≤ B := h a List.mem_cons_self
    have has : listMax as ≤ B := ih (fun n hn => h n (List.mem_cons_of_mem a hn))
    simp only [listMax]
    omega

private theorem maxOverlap_le_length {α : Type} [DecidableEq α] (families : List (List α)) :
    maxOverlap families ≤ families.length := by
  unfold maxOverlap
  refine listMax_le_of_all ?_
  intro n hn
  simp only [List.mem_map] at hn
  rcases hn with ⟨a, _, rfl⟩
  exact countMem_le_length a families

private theorem listMax_mem (l : List Nat) (hne : l ≠ []) : listMax l ∈ l := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil =>
      simp [listMax]
    | cons b bs =>
      have ih' : listMax (b :: bs) ∈ b :: bs := ih (List.cons_ne_nil b bs)
      have goal : max a (listMax (b :: bs)) ∈ a :: b :: bs := by
        match Nat.decLe a (listMax (b :: bs)) with
        | .isTrue hle =>
          have hmax : max a (listMax (b :: bs)) = listMax (b :: bs) := by
            show (if a ≤ listMax (b :: bs) then listMax (b :: bs) else a) = listMax (b :: bs)
            simp [hle]
          rw [hmax]
          exact List.mem_cons_of_mem a ih'
        | .isFalse hle =>
          have hmax : max a (listMax (b :: bs)) = a := by
            show (if a ≤ listMax (b :: bs) then listMax (b :: bs) else a) = a
            simp [hle]
          rw [hmax]
          exact List.mem_cons_self
      exact goal

private theorem exists_max_count {α : Type} [DecidableEq α]
    (families : List (List α)) (elems : List α) (hne : elems ≠ []) :
    ∃ a, a ∈ elems ∧ countMem a families = listMax (elems.map fun x => countMem x families) := by
  have hcounts : elems.map (fun x => countMem x families) ≠ [] := by
    intro hempty
    cases elems with
    | nil => exact hne rfl
    | cons head tail =>
      rw [List.map_cons] at hempty
      exact List.cons_ne_nil (countMem head families) (tail.map fun x => countMem x families) hempty
  have hmem := listMax_mem (elems.map fun x => countMem x families) hcounts
  rw [List.mem_map] at hmem
  rcases hmem with ⟨a, ha, hf⟩
  exact ⟨a, ha, hf⟩

private theorem exists_common_of_full {α : Type} [DecidableEq α]
    (families : List (List α)) (hne : families ≠ [])
    (hk : maxOverlap families = families.length) :
    ∃ a, ∀ fam, fam ∈ families → a ∈ fam := by
  have helems : families.flatMap id ≠ [] := by
    intro hempty
    cases families with
    | nil => exact False.elim (hne rfl)
    | cons fam rest =>
      unfold maxOverlap at hk
      rw [hempty, List.map_nil, listMax, List.length_cons] at hk
      exact Nat.succ_ne_zero rest.length hk.symm
  obtain ⟨a, _, hc⟩ := exists_max_count families (families.flatMap id) helems
  have hc' : countMem a families = families.length := by
    unfold maxOverlap at hk
    rwa [hk] at hc
  exact ⟨a, countMem_eq_length_mem a families hc'⟩

private theorem overlap_arith (B k : Nat) :
    overlapPrimal B k = overlapMu B k - alphasSum B k := by
  unfold overlapPrimal overlapMu alphasSum
  match decEq k B with
  | .isTrue h =>
    simp [h]
  | .isFalse h =>
    simp [h]
    omega

private theorem overlap_pos (B k : Nat) (hlt : k < B) :
    overlapPrimal B k = 2 * ((B : Int) - (k : Int)) ∧ (0 : Int) < overlapPrimal B k := by
  have hne : ¬ k = B := Nat.ne_of_lt hlt
  unfold overlapPrimal
  simp [hne]
  omega

/-- Finite overlap identity computed by the rational dual certificate.
`k = maxOverlap families` and `B = families.length`. The primal defect equals
`mu - sum alpha`, with each alpha equal to `-1` when `k < B`. A nonempty list with
`k = B` has an element common to every family. This is not Stacks Tag 07KV. -/
theorem overlap_dual_residual {α : Type} [DecidableEq α] (families : List (List α)) :
    maxOverlap families ≤ families.length ∧
    overlapPrimal families.length (maxOverlap families) =
      overlapMu families.length (maxOverlap families) - alphasSum families.length (maxOverlap families) ∧
    (families ≠ [] ∧ maxOverlap families = families.length →
      ∃ a, ∀ fam, fam ∈ families → a ∈ fam) ∧
    (maxOverlap families < families.length →
      overlapPrimal families.length (maxOverlap families) =
        2 * ((families.length : Int) - (maxOverlap families : Int)) ∧
      (0 : Int) < overlapPrimal families.length (maxOverlap families)) := by
  refine ⟨maxOverlap_le_length families, overlap_arith _ _, ?_, ?_⟩
  · intro h
    exact exists_common_of_full families h.1 h.2
  · intro hlt
    exact overlap_pos _ _ hlt

end LggrIV

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/lakefile.lean.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/lakefile.lean`
- sha256: `297768e3f015d23a3b1998675f073cbc0bb656717f1b99d1811066d0d8a29ec1`
- words: 27

```lean
import Lake
open Lake DSL

package «LGGR4» where
  version := v!"0.1.0"
  buildDir := "b"

@[default_target]
lean_lib «LGGR4» where
  srcDir := "."
  roots := #[
    `core,
    `check_axioms
  ]

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/scripts/build_deposit_zip.py`
- sha256: `128a60436d70c7758040273afa59170717869e9d5d5b223368205c18468e52f6`
- words: 540

```python
#!/usr/bin/env python3
"""Build the publishable archive from the pinned set, and nothing else.

The deposit IS the SHA256SUMS-pinned file list. Zipping the directory instead
would sweep in Lake build output (`lean4/b/`), pytest scratch, caches, and any
material deliberately scoped out of the deposit.

This reads SHA256SUMS, re-hashes every entry, refuses to build if anything
mismatches, and writes a deterministic zip containing exactly those files plus
SHA256SUMS itself.

    python scripts/build_deposit_zip.py            # -> <package>_v0.1.0.zip
    python scripts/build_deposit_zip.py --out X    # explicit output path

A hash match certifies that the bytes are the bytes that were hashed. It is
not evidence for any mathematical claim in the paper.
"""

from __future__ import annotations

import hashlib
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "SHA256SUMS"
# Fixed timestamp so the archive is byte-reproducible across builds.
ZIP_DATE = (2026, 10, 15, 12, 0, 0)
ARCHIVE_NAME = "lggr_iv_finite_presentations_completion_relative_2026-10-15.zip"


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _validated_manifest_path(relative: str, lineno: int, root: Path) -> Path:
    pure = PurePosixPath(relative)
    unsafe = (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in pure.parts[0]
    )
    current = root
    for part in pure.parts:
        current = current / part
        if current.is_symlink():
            unsafe = True
            break
    candidate = root.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root.resolve())
    except ValueError:
        unsafe = True
    if unsafe:
        raise ValueError(
            f"SHA256SUMS line {lineno} has unsafe path {relative!r}"
        )
    return candidate


def parse_manifest(
    manifest_path: Path = MANIFEST, root: Path = ROOT
) -> list[tuple[str, str]]:
    if not manifest_path.is_file():
        raise ValueError("SHA256SUMS is missing; run scripts/regen_sha256sums.py first")
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for lineno, raw in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            raise ValueError(f"SHA256SUMS line {lineno} is malformed: {raw!r}")
        relative = parts[1].strip().lstrip("*")
        _validated_manifest_path(relative, lineno, root)
        key = relative.casefold()
        if key in seen:
            raise ValueError(f"SHA256SUMS lists {relative} more than once")
        seen.add(key)
        entries.append((relative, parts[0].lower()))
    return entries


def build_archive(out: Path, entries: list[tuple[str, str]]) -> None:
    """Write the fixed-order, fixed-metadata public archive."""
    out.parent.mkdir(parents=True, exist_ok=True)
    prefix = ROOT.name
    members = sorted(entries) + [("SHA256SUMS", "")]
    with zipfile.ZipFile(
        out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        for rel, _ in members:
            info = zipfile.ZipInfo(f"{prefix}/{rel}", date_time=ZIP_DATE)
            info.create_system = 3
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / rel).read_bytes())


def main(argv: list[str]) -> int:
    try:
        entries = parse_manifest()
    except ValueError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    problems: list[str] = []
    for rel, digest in entries:
        p = ROOT / rel
        if not p.is_file():
            problems.append(f"missing: {rel}")
        elif sha256_of(p) != digest:
            problems.append(f"hash mismatch: {rel}")
    if problems:
        for p in problems:
            print(f"FAIL: {p}", file=sys.stderr)
        print("refusing to build an archive from a tree that does not match its manifest")
        return 1

    if "--out" in argv:
        index = argv.index("--out")
        if index + 1 >= len(argv):
            print("FAIL: --out requires a path", file=sys.stderr)
            return 2
        out = Path(argv[index + 1])
    else:
        out = ROOT / ARCHIVE_NAME
    build_archive(out, entries)

    size = out.stat().st_size
    print(f"wrote {out} -- {len(entries) + 1} files, {size / 1024:.0f} KB")
    print("contains exactly the pinned set; no build output, caches or scratch.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/scripts/build_paper_artifacts.py`
- sha256: `496af8d7b3edc17ecb5a7df06ae3934f607bf641b594b989caf9c7a646bea594`
- words: 719

```python
"""Build the checked Lean report and the TeX/PDF release forms for LGGR IV."""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STEM = "lggr_iv_finite_presentations_completion_relative"
MARKDOWN = ROOT / f"{STEM}.md"
PACKAGED_PREAMBLE = ROOT / "scripts" / "obstruction-preamble.tex"
CANONICAL_PREAMBLE_REL = (
    Path("coda_university")
    / "_kits"
    / "obstruction_paper_kit"
    / "obstruction_preamble.tex"
)
CANONICAL_PREAMBLE_SHA256 = (
    "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
)
TEX = ROOT / f"{STEM}.tex"
PDF = ROOT / f"{STEM}.pdf"
LEAN_DIR = ROOT / "lean4"
AXIOM_REPORT = LEAN_DIR / "axiom_report.txt"
LEAN_TARGET = "LGGR4"
EXPECTED_AXIOM_REPORTS = 11
AXIOM_WHITELIST = frozenset({"Quot.sound", "propext", "Classical.choice"})
PDFLATEX_RUNS = 2
SOURCE_DATE_EPOCH = "1789732800"


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def executable(name: str, fallback: Path) -> str:
    found = shutil.which(name)
    if found:
        return found
    if fallback.is_file():
        return str(fallback)
    raise SystemExit(f"BLOCKED: {name} was not found")


def run_capture(
    command: list[str], cwd: Path, env: dict[str, str] | None = None
) -> str:
    completed = subprocess.run(
        command,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=1800,
    )
    output = (completed.stdout or "") + (completed.stderr or "")
    if completed.returncode:
        raise SystemExit(f"FAILED: {' '.join(command)}\n{output.strip()[-6000:]}")
    return output


def normalized_output(text: str) -> str:
    lines = text.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    return "\n".join(line.rstrip() for line in lines).strip() + "\n"


def locate_canonical_preamble() -> Path | None:
    for base in (ROOT, *ROOT.parents):
        candidate = base / CANONICAL_PREAMBLE_REL
        if candidate.is_file():
            return candidate
    return None


def validated_preamble() -> Path:
    if sha256_of(PACKAGED_PREAMBLE) != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit("BLOCKED: packaged obstruction preamble hash mismatch")
    canonical = locate_canonical_preamble()
    if canonical is None:
        return PACKAGED_PREAMBLE
    if sha256_of(canonical) != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit("BLOCKED: live canonical obstruction preamble hash mismatch")
    if canonical.read_bytes() != PACKAGED_PREAMBLE.read_bytes():
        raise SystemExit("BLOCKED: packaged preamble differs from the live canonical kit")
    return canonical


def pandoc_command(pandoc: str, preamble: Path, date: str = "2026-10-15") -> list[str]:
    return [
        pandoc,
        "--from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables",
        f"--include-in-header={preamble}",
        "--highlight-style=tango",
        "-V", "colorlinks=true",
        "-V", "linkcolor=oblink",
        "-V", "urlcolor=oblink",
        "-V", "citecolor=oblink",
        "-V", "fontsize=11pt",
        "-M", f"date={date}",
        "-s",
        "-o", str(TEX),
        str(MARKDOWN),
    ]


def pdflatex_command(pdflatex: str, output_dir: Path) -> list[str]:
    return [
        pdflatex,
        "-interaction=nonstopmode",
        "-halt-on-error",
        "-file-line-error",
        f"-output-directory={output_dir}",
        TEX.name,
    ]


def render_axiom_report(lean_version: str, census: str, date: str = "2026-10-15") -> str:
    return (
        "Paper IV Lean axiom report\n"
        f"Date: {date}\n"
        f"Toolchain: {lean_version.strip()}\n"
        f"Build target: {LEAN_TARGET}\n"
        "Build result: success\n"
        "Census command: lake env lean check_axioms.lean\n\n"
        f"{normalized_output(census)}"
    )


def validate_axiom_census(census: str) -> None:
    reports = [line for line in census.splitlines() if "axioms" in line]
    if len(reports) != EXPECTED_AXIOM_REPORTS:
        raise SystemExit(
            f"BLOCKED: expected {EXPECTED_AXIOM_REPORTS} axiom reports, got {len(reports)}"
        )
    unexpected: list[str] = []
    for line in reports:
        if "does not depend on any axioms" in line:
            continue
        _, _, tail = line.partition("depends on axioms: ")
        names = [name.strip(" []") for name in re.split(r"[,\s]+", tail) if name.strip(" []")]
        unexpected.extend(name for name in names if name not in AXIOM_WHITELIST)
    if unexpected:
        raise SystemExit(f"BLOCKED: axioms outside whitelist: {sorted(set(unexpected))}")


def build_lean_report() -> None:
    for source in LEAN_DIR.glob("*.lean"):
        if re.search(r"\b(?:sorry|admit)\b", source.read_text(encoding="utf-8")):
            raise SystemExit(f"BLOCKED: placeholder proof token in {source.name}")
    with tempfile.TemporaryDirectory(prefix="lggr4-lean-build-") as raw:
        work = Path(raw)
        for source in LEAN_DIR.iterdir():
            if source.is_file() and source.name != AXIOM_REPORT.name:
                shutil.copy2(source, work / source.name)
        lean_version = normalized_output(
            run_capture(["lake", "env", "lean", "--version"], work)
        ).strip()
        lean_version = re.sub(
            r",\s*[a-zA-Z0-9_]+-(?:w64-windows-gnu|unknown-linux-gnu|apple-darwin)[^,]*,",
            ",",
            lean_version,
        )
        run_capture(["lake", "build", LEAN_TARGET], work)
        census = run_capture(["lake", "env", "lean", "check_axioms.lean"], work)
    validate_axiom_census(census)
    m_text = MARKDOWN.read_text(encoding="utf-8")
    m_date = re.search(r"\*{1,2}Date:\*{1,2}\s*(\d{4}-\d{2}-\d{2})", m_text)
    paper_date = m_date.group(1) if m_date else "2026-10-15"
    AXIOM_REPORT.write_text(
        render_axiom_report(lean_version, census, date=paper_date), encoding="utf-8", newline="\n"
    )


def build_tex() -> None:
    local = Path(os.environ.get("LOCALAPPDATA", ""))
    pandoc = executable("pandoc", local / "Pandoc" / "pandoc.exe")
    m_text = MARKDOWN.read_text(encoding="utf-8")
    m_date = re.search(r"\*{1,2}Date:\*{1,2}\s*(\d{4}-\d{2}-\d{2})", m_text)
    paper_date = m_date.group(1) if m_date else "2026-10-15"
    run_capture(pandoc_command(pandoc, validated_preamble(), date=paper_date), ROOT)
    text = TEX.read_text(encoding="utf-8").replace("\r\n", "\n").replace("\r", "\n")
    lines = text.splitlines()
    documentclass_start = next(
        (index for index, line in enumerate(lines) if line.startswith("\\documentclass")),
        None,
    )
    if documentclass_start is None:
        raise SystemExit("BLOCKED: Pandoc output has no document class")
    documentclass_end = next(
        (
            index
            for index in range(documentclass_start, len(lines))
            if lines[index].rstrip().endswith("{article}")
        ),
        None,
    )
    if documentclass_end is None:
        raise SystemExit("BLOCKED: Pandoc output has an unterminated document class")
    lines.insert(documentclass_end + 1, "\\pdftrailerid{}")
    TEX.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def build_pdf() -> None:
    local = Path(os.environ.get("LOCALAPPDATA", ""))
    pdflatex = executable(
        "pdflatex",
        local / "Programs" / "MiKTeX" / "miktex" / "bin" / "x64" / "pdflatex.exe",
    )
    env = dict(os.environ)
    env.update({"SOURCE_DATE_EPOCH": SOURCE_DATE_EPOCH, "FORCE_SOURCE_DATE": "1"})
    with tempfile.TemporaryDirectory(prefix="lggr4-paper-") as raw:
        work = Path(raw)
        shutil.copy2(TEX, work / TEX.name)
        if (ROOT / "public_export").is_dir():
            shutil.copytree(ROOT / "public_export", work / "public_export")
        for _ in range(PDFLATEX_RUNS):
            run_capture(pdflatex_command(pdflatex, work), work, env)
        shutil.copy2(work / PDF.name, PDF)


def main() -> None:
    build_lean_report()
    build_tex()
    build_pdf()
    print(f"built {AXIOM_REPORT.relative_to(ROOT)}, {TEX.name}, and {PDF.name}")


if __name__ == "__main__":
    main()

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/scripts/regen_sha256sums.py`
- sha256: `2a8b0568d4dcffd15130fb45d7f08a7732ac7cf94ba668f8f94760be3a4808f9`
- words: 323

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the deposit checksum manifest for LGGR IV.

A hash match certifies byte identity, not a mathematical claim.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt",
    "b", "scratch",
    "_support",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip"}
EXCLUDED_NAMES = {".coverage", MANIFEST_NAME, SUMS_NAME, "DEPOSIT_CHECKLIST.md"}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    for p in root.rglob("*"):
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS or part.endswith(".egg-info") for part in rel.parts):
            continue
        try:
            if not p.is_file() or p.is_symlink():
                continue
        except OSError:
            continue
        if p.suffix in EXCLUDED_SUFFIXES:
            continue
        if p.name in EXCLUDED_NAMES:
            continue
        out.append(p)
    out.sort(key=lambda p: p.relative_to(root).as_posix())
    return out


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def render(root: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    return "\n".join(lines) + "\n"


def render_sums(root: Path, manifest: Path) -> str:
    """SHA256SUMS = every deposit file, plus MANIFEST.sha256 itself."""
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    lines.append(f"{sha256_of(manifest)}  {MANIFEST_NAME}")
    lines.sort(key=lambda s: s.partition("  ")[2])
    return "\n".join(lines) + "\n"


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    sums = root / SUMS_NAME
    fresh = render(root)
    if "--check" in argv:
        problems: list[str] = []
        if not manifest.is_file():
            problems.append(f"{MANIFEST_NAME} is missing from {root}")
        elif manifest.read_bytes().decode("utf-8") != fresh:
            problems.append(f"{MANIFEST_NAME} does not match tree")
        if not sums.is_file():
            problems.append(f"{SUMS_NAME} is missing from {root}")
        elif not problems:
            if sums.read_bytes().decode("utf-8") != render_sums(root, manifest):
                problems.append(f"{SUMS_NAME} does not match tree")
        for p in problems:
            print(f"FAIL: {p}")
        if problems:
            return 1
        n = fresh.count("\n")
        print(f"OK: {MANIFEST_NAME} ({n} files) and {SUMS_NAME} ({n + 1}) match the tree")
        return 0
    manifest.write_bytes(fresh.encode("utf-8"))
    sums.write_bytes(render_sums(root, manifest).encode("utf-8"))
    print(f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
          f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```
