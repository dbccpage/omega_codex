# code bundle for atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits

Part 1. Unique sources: 11.

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/verify_deposit.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/verify_deposit.py`
- sha256: `1b42c3ddadc61b2fcbd177d9dcd8b9a25c1971b6b670fe65f83d6ee3e6cc860b`
- words: 859

```python
#!/usr/bin/env python3
"""One-command verifier for the research paper deposit.

Deterministic, two-way verification:
1. Every file listed in SHA256SUMS exists and matches its recorded hash.
2. Sweep: no unrecorded non-excluded file is present in the deposit tree.
3. Fail-closed symlink rejection: rejects any unauthorized symlink.
4. Structural artifacts are present and non-empty.
5. Optional/Default named test files pass (--test).
6. Optional (--lean): lake build succeeds and axiom census stays within whitelist.
"""

from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "code"))
from deposit_paths import read_manifest, safe_path, walk_files

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_NAMES = {"SHA256SUMS", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep"}
EXCLUDED_SUFFIXES = {".zip", ".pyc", ".pyo", ".tmp", ".log"}

REQUIRED_PATTERNS = (
    "*_monograph.md",
    "*_change_log.md",
    "README.md",
    "LICENSE",
    "LICENSE-CODE",
    "MANIFEST.sha256",
    "pyproject.toml",
    "zenodo_metadata.json",
    "docs/descriptions.md",
    "docs/references.md",
    "code/deposit_paths.py",
)

AXIOM_WHITELIST = frozenset({"Quot.sound", "propext", "Classical.choice", "choice"})


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_manifest(manifest_path: Path) -> list[str]:
    errors: list[str] = []
    try:
        excluded_names = set(EXCLUDED_NAMES)
        if manifest_path.name == "MANIFEST.sha256":
            excluded_names.add("MANIFEST.sha256")
        expected_files = walk_files(ROOT, EXCLUDED_DIRS, excluded_names, EXCLUDED_SUFFIXES)
        entries = read_manifest(ROOT, manifest_path)
        recorded = {relative for relative, _ in entries}
        for relative, digest in entries:
            path = safe_path(ROOT, relative)
            if not path.is_file():
                errors.append(f"Recorded file missing: {relative}")
            elif sha256_of(path) != digest:
                errors.append(f"Hash mismatch: {relative}")
        expected = {path.relative_to(ROOT).as_posix() for path in expected_files}
        for relative in sorted(expected - recorded):
            errors.append(f"Unrecorded deposit file: {relative}")
        for relative in sorted(recorded - expected):
            errors.append(f"Excluded file listed in manifest: {relative}")

        # Check required structural files/patterns
        for pattern in REQUIRED_PATTERNS:
            if "/" in pattern:
                target = ROOT / pattern
                if not target.is_file() or not target.stat().st_size:
                    errors.append(f"Required file missing or empty: {pattern}")
            else:
                matches = list(ROOT.glob(pattern))
                if pattern == "*_monograph.md" and not matches:
                    matches = [
                        p for p in ROOT.glob("*.md")
                        if p.name.lower() not in ("readme.md", "review_scope.md")
                        and not p.name.endswith(("_change_log.md", "_claim_ledger.md", "_supplement.md", "supplement.md"))
                    ]
                if pattern == "*_change_log.md" and not matches:
                    matches = list(ROOT.glob("paper_change_log.md"))
                if not matches or not any(m.stat().st_size > 0 for m in matches):
                    errors.append(f"Required file pattern missing or empty: {pattern}")
    except (OSError, ValueError) as error:
        errors.append(str(error))
    return errors


def check_tests(targets: list[str]) -> list[str]:
    if not targets:
        tests_dir = ROOT / "code" / "tests"
        if tests_dir.is_dir():
            targets = [p.relative_to(ROOT).as_posix() for p in tests_dir.glob("test_*.py")]
    if not targets:
        return ["No test files found in code/tests/"]
    errors: list[str] = []
    for target in targets:
        try:
            path = safe_path(ROOT, target)
            if not target.startswith("code/tests/test_") or path.suffix != ".py" or not path.is_file():
                raise ValueError(f"Invalid test target: {target}")
            result = subprocess.run(
                [sys.executable, "-m", "pytest", target, "-q"],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=180,
                check=False,
            )
            if result.returncode:
                errors.append(f"Pytest failure in {target}:\n{result.stdout}\n{result.stderr}")
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            errors.append(str(error))
    return errors


def check_lean() -> list[str]:
    lean_dir = ROOT / "lean4"
    if not (lean_dir / "lakefile.lean").is_file() and not (lean_dir / "lakefile.toml").is_file():
        return ["Missing lean4/lakefile.lean or lakefile.toml"]
    errors: list[str] = []
    build_result = subprocess.run(
        ["lake", "build"], cwd=str(lean_dir), capture_output=True, text=True, encoding="utf-8", timeout=60, check=False
    )
    if build_result.returncode != 0:
        errors.append(f"lake build failed:\n{build_result.stdout}\n{build_result.stderr}")
        return errors

    census_lean = lean_dir / "Census.lean"
    root_lean = lean_dir / "Core.lean"
    target_lean = census_lean if census_lean.is_file() else (root_lean if root_lean.is_file() else None)
    if target_lean is not None:
        census_result = subprocess.run(
            ["lake", "env", "lean", target_lean.name],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=60,
            check=False,
        )
        if census_result.returncode != 0:
            errors.append(f"axiom census failed:\n{census_result.stdout}\n{census_result.stderr}")
            return errors

        for line in census_result.stdout.splitlines():
            line = line.strip()
            if "depends on axioms:" in line:
                axioms_part = line.split("depends on axioms:")[1].strip()
                axioms_part = axioms_part.strip("[]")
                for ax in axioms_part.split(","):
                    ax_name = ax.strip()
                    if ax_name and ax_name not in AXIOM_WHITELIST:
                        errors.append(f"Unauthorized axiom dependency: {ax_name} in '{line}'")

    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean verification and axiom audit.")
    parser.add_argument("--test", action="append", default=[], help="Named test file; repeat as needed.")
    args = parser.parse_args()

    all_errors: list[str] = []

    witness = subprocess.run([sys.executable, str(ROOT / "code/verify_witnesses.py")],
                             cwd=ROOT, capture_output=True, text=True, timeout=30, check=False)
    if witness.returncode:
        all_errors.append("Primal/dual certificate check failed: " + witness.stdout + witness.stderr)
    else:
        print("OK: exact finite primal/dual certificates passed.")

    # A byte-consistent archive may still contain a stale conversion receipt.
    # Check the canonical equation and render bindings without rebuilding them.
    try:
        spine_result = subprocess.run(
            [sys.executable, str(ROOT / "scripts/paper_spine.py"), "verify"],
            cwd=ROOT, capture_output=True, text=True, timeout=180, check=False)
        if spine_result.returncode:
            all_errors.append("Canonical spine/render verification failed: " + spine_result.stdout + spine_result.stderr)
        else:
            print("OK: canonical spine and MD/TeX/text/PDF render bindings passed.")
    except (OSError, subprocess.TimeoutExpired) as error:
        all_errors.append(str(error))

    manifest_target = MANIFEST
    if not manifest_target.is_file() and (ROOT / "MANIFEST.sha256").is_file():
        manifest_target = ROOT / "MANIFEST.sha256"

    manifest_errors = check_manifest(manifest_target)
    all_errors.extend(manifest_errors)
    if manifest_errors:
        print(f"FAIL: Manifest checks failed ({len(manifest_errors)} issues):")
        for err in manifest_errors:
            print(f"  - {err}")
    else:
        print("OK: Manifest and two-way sweep checks passed.")

    if args.test:
        test_errors = check_tests(args.test)
        all_errors.extend(test_errors)
        for error in test_errors:
            print(f"FAIL: {error}")
        if not test_errors:
            print("OK: selected test files passed.")

    if args.lean:
        try:
            lean_errors = check_lean()
        except (OSError, subprocess.TimeoutExpired) as error:
            lean_errors = [f"Lean verification did not complete: {error}"]
        all_errors.extend(lean_errors)
        if lean_errors:
            print("FAIL: Lean checks failed.")
            for err in lean_errors:
                print(f"  - {err}")
        else:
            print("OK: Lean proofs and axiom census verified.")

    if all_errors:
        for error in all_errors:
            print(f"FAIL: {error}")
        print(f"\nVerification FAILED with {len(all_errors)} errors.")
        return 1

    print("\nVerification PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/deposit_paths.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/deposit_paths.py`
- sha256: `37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62`
- words: 394
- also_byte_identical:
  - `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/code/deposit_paths.py`
  - `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/code/deposit_paths.py`
  - `atlas/archive/070_pea/180_the_anomalon_boundary/code/deposit_paths.py`
  - `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/deposit_paths.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/fda/code/deposit_paths.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/foc/code/deposit_paths.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/mur/code/deposit_paths.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/or/code/deposit_paths.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/code/deposit_paths.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/deposit_paths.py`
  - `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/code/deposit_paths.py`

```python
"""Fail-closed paths shared by deposit verification, manifests and ZIP assembly."""

from __future__ import annotations

import hashlib
import os
import re
import stat
from pathlib import Path, PurePosixPath


def _link(path: Path) -> bool:
    return path.is_symlink() or bool(getattr(path, "is_junction", lambda: False)())


def safe_path(root: Path, relative: str) -> Path:
    pure = PurePosixPath(relative)
    reserved = {
        "CON",
        "PRN",
        "AUX",
        "NUL",
        *(f"COM{i}" for i in range(1, 10)),
        *(f"LPT{i}" for i in range(1, 10)),
    }
    if (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in relative
        or any(ord(c) < 32 for c in relative)
        or any(p.rstrip(" .") != p or p.split(".")[0].upper() in reserved for p in pure.parts)
    ):
        raise ValueError(f"unsafe deposit path: {relative!r}")
    root = root.absolute()
    for ancestor in (root, *root.parents):
        if _link(ancestor):
            raise ValueError(f"symlink or junction in deposit root: {ancestor}")
    path = root
    for part in pure.parts:
        path = path / part
        if _link(path):
            raise ValueError(f"symlink or junction in deposit path: {relative}")
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"deposit path escapes root: {relative}")
    return path


def walk_files(
    root: Path, excluded_dirs: set[str], excluded_names: set[str], excluded_suffixes: set[str]
) -> list[Path]:
    safe_path(root, "__root_check__")
    files: list[Path] = []
    seen: set[str] = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        parent = Path(directory)
        for name in (*dirs, *names):
            if _link(parent / name):
                raise ValueError(f"symlink or junction in deposit: {parent / name}")
        dirs[:] = [
            name
            for name in dirs
            if name not in excluded_dirs
            and not name.startswith(".")
            and not name.endswith(".egg-info")
        ]
        for name in names:
            path = parent / name
            if name in excluded_names or path.suffix in excluded_suffixes:
                continue
            relative = path.relative_to(root).as_posix()
            safe_path(root, relative)
            if not stat.S_ISREG(path.stat().st_mode):
                raise ValueError(f"nonregular deposit file: {relative}")
            key = relative.casefold()
            if key in seen:
                raise ValueError(f"case-colliding deposit path: {relative}")
            seen.add(key)
            files.append(path)
    return sorted(files, key=lambda p: p.relative_to(root).as_posix())


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_manifest(root: Path, manifest: Path) -> list[tuple[str, str]]:
    safe_path(root, manifest.absolute().relative_to(root.absolute()).as_posix())
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for number, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        match = re.fullmatch(r"([a-fA-F0-9]{64})  (.+)", line)
        if match is None:
            raise ValueError(f"malformed manifest line {number}")
        digest, relative = match.groups()
        safe_path(root, relative)
        if relative.casefold() in seen:
            raise ValueError(f"duplicate or case-colliding manifest path: {relative}")
        if relative == manifest.name or relative.lower().endswith(".zip"):
            raise ValueError(f"circular manifest entry: {relative}")
        seen.add(relative.casefold())
        entries.append((relative, digest.lower()))
    return entries

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/mod_operator_lifts_core.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/mod_operator_lifts_core.py`
- sha256: `6a6696ad9132aae08411caf41cedf7a7d4daee4604ac538694262607605941f3`
- words: 3223

```python
r"""Reference implementation for Operator Lifts, Trace Metrics, and Representation Limits.

Implements:
- Linear trace-class embedding F_lin: v -> T(v)
- Nonlinear density lift F_den: v -> rho(v) via the classical Mazur map M_{1,2}
- Proof of Lossy Collision Principle: rho(c * v) == rho(v) for all c != 0
- Fiber characterization: Preimage F_den^-1(rho(v)) = {c * v : c in R \ {0}}
- Reconstruction obstruction: recovery requires extrinsic mass M(v) and yields candidate pair {v, -v}
- Local reconstruction charts and orientation functional condition ell(v) != 0
- Trace distance Xi as pseudometric on nonzero cochains and metric on the projective quotient
- Guarded descent evaluator enforcing the declared selection priority on discrete cell complexes
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import List, Optional, Sequence, Tuple, Union

import numpy as np


@dataclass(frozen=True)
class LinearTraceOperator:
    """Diagonal trace-class operator representation of a finite real cochain."""
    _diagonal: np.ndarray

    def __init__(self, diagonal: np.ndarray | Sequence[float]) -> None:
        arr = np.ascontiguousarray(np.asarray(diagonal, dtype=np.float64))
        if arr.ndim != 1:
            raise ValueError("diagonal must be one-dimensional")
        if not np.all(np.isfinite(arr)):
            raise ValueError("diagonal must be finite")
        arr = arr + 0.0  # canonicalise -0.0 to +0.0
        arr.flags.writeable = False
        object.__setattr__(self, "_diagonal", arr)

    @property
    def diagonal(self) -> np.ndarray:
        """Read-only copy of diagonal vector, protected against post-construction mutation."""
        view = self._diagonal.copy()
        view.flags.writeable = False
        return view

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, LinearTraceOperator):
            return False
        return bool(np.array_equal(self._diagonal, other._diagonal))

    def __hash__(self) -> int:
        return hash((type(self), self._diagonal.tobytes()))

    @property
    def trace_norm(self) -> float:
        """Trace norm ||T||_tr = sum |lambda_i|."""
        return float(np.sum(np.abs(self._diagonal)))


@dataclass(frozen=True)
class DensityOperator:
    r"""Rank-1 density operator representation on finite real cochains.

    Represents rho = |psi><psi| where ||psi||_2 = 1.
    The factor psi is defined by the classical Mazur map M_{1,2}:
        psi(v)_i = sgn(v_i) * sqrt(|v_i| / ||v||_1)
    mapping the unit l^1 sphere homeomorphically onto the unit l^2 sphere.
    The internal state vector is canonicalized to positive initial gauge
    so that antipodal unit vectors psi and -psi yield the identical operator,
    matching density matrix equality rho(psi) == rho(-psi).
    """
    _state_vector: np.ndarray

    def __init__(self, state_vector: np.ndarray | Sequence[float]) -> None:
        arr = np.ascontiguousarray(np.asarray(state_vector, dtype=np.float64))
        if arr.ndim != 1:
            raise ValueError("state_vector must be one-dimensional")
        if not np.all(np.isfinite(arr)):
            raise ValueError("state_vector must contain only finite numbers")

        trace_val = float(np.sum(arr ** 2))
        if not math.isclose(trace_val, 1.0, abs_tol=1e-7):
            raise ValueError(f"state_vector must have unit L2 norm (trace = 1); got trace = {trace_val}")

        # Normalize accepted near-unit inputs to exact unit norm for pure-state distance identities
        arr = arr / math.sqrt(trace_val)

        # Gauge canonicalization: first coordinate above tolerance is strictly positive
        nonzero_idx = np.where(np.abs(arr) > 1e-15)[0]
        if len(nonzero_idx) > 0 and arr[nonzero_idx[0]] < 0.0:
            arr = -arr

        # Canonicalize -0.0 to +0.0 AFTER gauge canonicalization so that antipodal
        # inputs with zero coordinates compare equal, hash equally, and deduplicate in sets.
        arr[arr == 0.0] = 0.0

        arr.flags.writeable = False
        object.__setattr__(self, "_state_vector", arr)

    @property
    def state_vector(self) -> np.ndarray:
        """Read-only copy of canonical unit state vector."""
        view = self._state_vector.copy()
        view.flags.writeable = False
        return view

    @property
    def density_matrix(self) -> np.ndarray:
        """Full rank-1 density operator matrix rho = |psi><psi|."""
        mat = np.outer(self._state_vector, self._state_vector)
        mat.flags.writeable = False
        return mat

    @property
    def trace(self) -> float:
        """Trace of density operator, identically 1.0 for valid states."""
        return 1.0

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DensityOperator):
            return False
        return bool(np.array_equal(self._state_vector, other._state_vector))

    def __hash__(self) -> int:
        return hash((type(self), self._state_vector.tobytes()))


class OperatorLifts:
    """Implements F_lin and F_den embeddings, reconstruction analysis, and trace distance."""

    @staticmethod
    def linear_embedding(vector: Sequence[float]) -> LinearTraceOperator:
        """Embed real vector v into diagonal trace-class operator T(v). Preserves l^1 norm."""
        arr = np.array(vector, dtype=float)
        return LinearTraceOperator(diagonal=arr)

    @staticmethod
    def density_lift(vector: Sequence[float]) -> DensityOperator:
        r"""Embed nonzero real vector v into rank-1 density operator rho(v).

        Discards scalar magnitude and unoriented line sign.
        Uses the classical Mazur map M_{1,2} on scale-normalized coordinates
        to prevent floating-point overflow on large inputs (e.g. 1e308)
        and admits any nonzero cochain down to float underflow limits.
        """
        arr = np.ascontiguousarray(np.asarray(vector, dtype=np.float64))
        if arr.ndim != 1:
            raise ValueError("cochain vector must be one-dimensional")
        if not np.all(np.isfinite(arr)):
            raise ValueError("cochain vector must contain only finite numbers")

        max_abs = float(np.max(np.abs(arr)))
        if max_abs == 0.0:
            raise ValueError("Density lift undefined for zero-mass cochains.")

        # Scale by max_abs to prevent intermediate sum overflow
        scaled = arr / max_abs
        scaled_mass = float(np.sum(np.abs(scaled)))
        magnitudes = np.sqrt(np.abs(scaled) / scaled_mass)
        signs = np.where(scaled >= 0.0, 1.0, -1.0)
        psi = signs * magnitudes
        return DensityOperator(state_vector=psi)

    @classmethod
    def attempt_reconstruction(
        cls,
        density: Union[DensityOperator, np.ndarray, Sequence[Sequence[float]]],
        admitted_mass: Optional[float] = None,
        orientation_anchor: Optional[Union[int, float, Sequence[float], np.ndarray]] = None,
    ) -> Tuple[bool, Optional[Union[Tuple[np.ndarray, np.ndarray], np.ndarray]], str]:
        r"""Attempt to reconstruct original cochain from density operator rho.

        The complete preimage fiber is F_den^-1(rho(v)) = {c * v : c in R \ {0}}.
        - Without extrinsic mass M(v): reconstruction fails completely.
        - With admitted mass M(v) > 0 but no orientation anchor: returns candidate pair {v, -v}.
        - With admitted mass M(v) > 0 and orientation anchor (sign +1/-1 or reference vector): returns single cochain.

        Domain requirements for density matrix:
        - Real symmetric (rho^T == rho)
        - Idempotent rank-1 projector (rho^2 == rho)
        - Unit trace (Tr(rho) == 1)
        - All entries finite
        Mixed states (e.g. 0.5 * I_2) are strictly rejected as outside the rank-1 image of F_den.

        Reference anchor requirements:
        - Must contain only finite numbers (no NaN or Inf).
        - Orientation functional ell must not vanish on candidates: |<a, v>| > 0.
          Orthogonal anchors cannot distinguish antipodes and return an unresolved result.
        """
        if admitted_mass is None:
            return (
                False,
                None,
                "Obstruction: Cannot reconstruct cochain without extrinsic mass M(v) (Lossy Collision Principle). Fiber is unoriented line {c * v : c != 0}.",
            )

        if not (isinstance(admitted_mass, (int, float)) and math.isfinite(admitted_mass) and admitted_mass > 0.0):
            raise ValueError(f"Invalid admitted_mass: must be finite and strictly positive (got {admitted_mass}).")

        # Extract and validate density matrix rho
        if isinstance(density, DensityOperator):
            mat = density.density_matrix
        else:
            mat = np.ascontiguousarray(np.asarray(density, dtype=np.float64))

        if mat.ndim != 2 or mat.shape[0] != mat.shape[1]:
            raise ValueError("Density matrix must be square 2D array.")
        if not np.all(np.isfinite(mat)):
            raise ValueError("Density matrix must contain only finite numbers.")

        # Domain verification: rho^T == rho, Tr(rho) == 1, rho^2 == rho
        if not np.allclose(mat, mat.T, atol=1e-8):
            return False, None, "Domain error: Density matrix must be symmetric (rho^T == rho)."

        tr = float(np.trace(mat))
        if not math.isclose(tr, 1.0, abs_tol=1e-6):
            return False, None, f"Domain error: Density matrix must have unit trace (Tr(rho) == 1, got {tr:.7f})."

        mat_sq = mat @ mat
        if not np.allclose(mat_sq, mat, atol=1e-6):
            return (
                False,
                None,
                "Domain error: Density matrix must be idempotent (rho^2 == rho; rank-1 orthogonal projector). Mixed states are outside the rank-1 image of F_den.",
            )

        diag = np.diag(mat)
        nonzero_diag = np.where(diag > 1e-15)[0]
        if len(nonzero_diag) == 0:
            return False, None, "Domain error: Density matrix has zero diagonal; cannot reconstruct."

        # Reconstruct unit vector factor purely from density matrix row
        k = nonzero_diag[0]
        mag_k = math.sqrt(diag[k])
        row_k = mat[k, :]
        psi_recon = row_k / mag_k

        # Candidate pair {v_pos, v_neg} with admitted mass
        v_pos = psi_recon * np.abs(psi_recon) * float(admitted_mass)
        v_neg = -v_pos

        # Postcondition checks: mass and re-lift agreement
        recon_mass = float(np.sum(np.abs(v_pos)))
        if not math.isclose(recon_mass, float(admitted_mass), rel_tol=1e-5, abs_tol=1e-7):
            return (
                False,
                None,
                f"Postcondition error: Reconstructed cochain mass ({recon_mass}) does not match admitted mass ({admitted_mass}).",
            )

        rho_check = OperatorLifts.density_lift(v_pos)
        if not np.allclose(rho_check.density_matrix, mat, atol=1e-6):
            return False, None, "Postcondition error: Re-lifted candidate density matrix does not match input matrix."

        if orientation_anchor is None:
            return (
                True,
                (v_pos, v_neg),
                "Success: Reconstructed candidate pair {v, -v} from density operator and admitted mass.",
            )

        if isinstance(orientation_anchor, (int, float)):
            if not math.isfinite(orientation_anchor):
                return False, None, "Invalid orientation anchor: scalar anchor must be finite."
            if orientation_anchor > 0:
                return (
                    True,
                    v_pos,
                    "Success: Reconstructed cochain with admitted mass and positive orientation anchor relative to canonical gauge convention.",
                )
            elif orientation_anchor < 0:
                return (
                    True,
                    v_neg,
                    "Success: Reconstructed cochain with admitted mass and negative orientation anchor relative to canonical gauge convention.",
                )
            else:
                return False, None, "Invalid orientation anchor: scalar anchor must be non-zero (+1 or -1)."

        # Reference vector anchor: choose candidate with positive inner product
        anchor_arr = np.ascontiguousarray(np.asarray(orientation_anchor, dtype=np.float64))
        if not np.all(np.isfinite(anchor_arr)):
            return False, None, "Invalid orientation anchor: reference anchor must contain only finite numbers (no NaN or Inf)."
        if anchor_arr.shape != v_pos.shape:
            return False, None, f"Orientation anchor shape {anchor_arr.shape} does not match cochain shape {v_pos.shape}."

        dot_pos = float(np.dot(anchor_arr, v_pos))
        if abs(dot_pos) <= 1e-12:
            return (
                False,
                None,
                "Unresolved anchor: Orientation functional vanishes on candidate pair (<a, v> = 0); cannot distinguish antipodes.",
            )

        if dot_pos > 0.0:
            return True, v_pos, "Success: Reconstructed cochain aligned with reference orientation anchor."
        else:
            return True, v_neg, "Success: Reconstructed cochain aligned with reference orientation anchor."

    @staticmethod
    def trace_distance(rho_a: DensityOperator, rho_b: DensityOperator) -> float:
        r"""Trace distance Xi(u, v) between two rank-1 density operators.

        Xi(u, v) = 1/2 ||rho_a - rho_b||_tr = sqrt(1 - |<psi_a | psi_b>|^2).
        Acts as a pseudometric on nonzero cochains and a metric on the projective quotient
        (C^1 \ {0}) / R^x (i.e. unoriented lines).

        Numerically stable calculation:
            Xi(a, b) = 1/2 ||a - b||_2 * ||a + b||_2
        Identity:
            1/4 ||a - b||_2^2 ||a + b||_2^2 = 1/4 (2 - 2<a, b>)(2 + 2<a, b>) = 1 - <a, b>^2.
        Avoids catastrophic cancellation near identity without artificial cutoffs,
        preserving the metric triangle inequality.
        """
        if rho_a == rho_b:
            return 0.0

        a = rho_a.state_vector
        b = rho_b.state_vector

        diff_norm = float(np.linalg.norm(a - b))
        sum_norm = float(np.linalg.norm(a + b))
        dist = 0.5 * diff_norm * sum_norm
        # Bound floating-point drift strictly into [0.0, 1.0]
        return max(0.0, min(1.0, dist))

    @staticmethod
    def _integer_coordinates(vector: Sequence[int]) -> list[int]:
        coordinates: list[int] = []
        for item in vector:
            if isinstance(item, bool) or not isinstance(item, int):
                raise TypeError("integer cochain coordinates must be int")
            coordinates.append(item)
        return coordinates

    @staticmethod
    def integer_trace_norm(vector: Sequence[int]) -> int:
        """Sum of absolute integer coordinates. This is the finite trace norm."""
        return sum(abs(item) for item in OperatorLifts._integer_coordinates(vector))

    @staticmethod
    def normalized_abs_weights(vector: Sequence[int]) -> tuple[Fraction, ...]:
        """Absolute coordinates divided by the integer trace norm."""
        coordinates = OperatorLifts._integer_coordinates(vector)
        total = sum(abs(item) for item in coordinates)
        if total == 0:
            raise ValueError("absolute weights are undefined at zero mass")
        return tuple(Fraction(abs(item), total) for item in coordinates)

    @staticmethod
    def cleared_homogeneous_pair(scale: int, numerator: int, denominator: int) -> tuple[int, int]:
        """Return (|c| n, |c| d) for a nonzero integer scale."""
        if isinstance(scale, bool) or not isinstance(scale, int):
            raise TypeError("scale must be int")
        if isinstance(numerator, bool) or not isinstance(numerator, int):
            raise TypeError("numerator must be int")
        if isinstance(denominator, bool) or not isinstance(denominator, int):
            raise TypeError("denominator must be int")
        if scale == 0:
            raise ValueError("homogeneous ratio is undefined at scale 0")
        if denominator == 0:
            raise ValueError("denominator must be nonzero")
        factor = abs(scale)
        return (factor * numerator, factor * denominator)

    @staticmethod
    def squared_trace_gap(left: Sequence[int], right: Sequence[int]) -> tuple[int, int]:
        """Both sides of the equal-norm integer identity.

        Returns
        ``(sum (a-b)^2 * sum (a+b)^2, 4 * (sum a^2 * sum b^2 - dot^2))``.
        """
        first = OperatorLifts._integer_coordinates(left)
        second = OperatorLifts._integer_coordinates(right)
        if len(first) != len(second):
            raise ValueError("squared trace gap requires equal lengths")
        sum_first = sum(item * item for item in first)
        sum_second = sum(item * item for item in second)
        if sum_first != sum_second:
            raise ValueError("squared trace gap requires equal sums of squares")
        dot = sum(item * other for item, other in zip(first, second))
        difference = [item - other for item, other in zip(first, second)]
        total = [item + other for item, other in zip(first, second)]
        left_side = sum(item * item for item in difference) * sum(item * item for item in total)
        right_side = 4 * (sum_first * sum_second - dot * dot)
        return (left_side, right_side)


@dataclass(frozen=True)
class DiagnosticState:
    """Diagnostic state tuple for a discrete graph cochain: (phi_1, gamma_2, r_cl, xi).

    - phi_1: Primary 1-cycle quotient residual (min ||omega - d_0 f||_1).
    - gamma_2: Secondary closure curvature / 2-cell boundary defect (||d_1 omega||_1).
    - r_cl: Piecewise boundary ratio gamma_2 / phi_1 (None indicates +infinity).
    - xi: Representative distortion metric in [0, 1] computed via density operator trace distance.
    """
    phi_1: float
    gamma_2: float
    r_cl: Optional[float]
    xi: float

    def __post_init__(self) -> None:
        if not (math.isfinite(self.phi_1) and self.phi_1 >= 0.0):
            raise ValueError(f"phi_1 must be non-negative and finite, got {self.phi_1}")
        if not (math.isfinite(self.gamma_2) and self.gamma_2 >= 0.0):
            raise ValueError(f"gamma_2 must be non-negative and finite, got {self.gamma_2}")
        if self.r_cl is not None and not (math.isfinite(self.r_cl) and self.r_cl >= 0.0):
            raise ValueError(f"r_cl must be None (+inf) or non-negative and finite, got {self.r_cl}")
        if not (math.isfinite(self.xi) and -1e-12 <= self.xi <= 1.0 + 1e-9):
            raise ValueError(f"xi must be in [0, 1], got {self.xi}")

        # Consistency validation between phi_1, gamma_2, and r_cl
        if self.phi_1 > 1e-9:
            expected_ratio = self.gamma_2 / self.phi_1
            if self.r_cl is None:
                raise ValueError(
                    f"Inconsistent diagnostic state: r_cl cannot be None (+inf) when phi_1 > 0 ({self.phi_1}); expected {expected_ratio}"
                )
            if not math.isclose(self.r_cl, expected_ratio, rel_tol=1e-4, abs_tol=1e-6):
                raise ValueError(
                    f"Inconsistent diagnostic state: r_cl ({self.r_cl}) does not match gamma_2/phi_1 ({expected_ratio})"
                )
        else:
            if self.gamma_2 > 1e-9:
                if self.r_cl is not None:
                    raise ValueError(
                        f"Inconsistent diagnostic state: r_cl must be None (+inf) when phi_1 == 0 and gamma_2 > 0; got {self.r_cl}"
                    )
            else:
                if self.r_cl is not None and not math.isclose(self.r_cl, 0.0, abs_tol=1e-6):
                    raise ValueError(
                        f"Inconsistent diagnostic state: r_cl must be 0.0 or None when phi_1 == 0 and gamma_2 == 0; got {self.r_cl}"
                    )


class GuardedDescentEvaluator:
    """Guarded descent evaluator enforcing the declared selection priority on discrete complexes.

    Hierarchy:
    1. Guardrail (R_cl): Boundary ratio R_cl = Gamma_2 / Phi_1 must satisfy R_cl <= r_max.
       A hard feasibility condition: proposals violating the ratio ceiling or possessing infinite
       curvature (R_cl is None, meaning Gamma_2 > eps while Phi_1 <= eps) are rejected before
       evaluating descent.
    2. Primary Gate (Phi_1): Strict quotient residual reduction.
       No candidate with Phi_1(S') > Phi_1(S) is accepted.
    3. Secondary Gate (Gamma_2): Curvature / closure defect reduction when Phi_1 is non-increasing.
       No candidate with Gamma_2(S') > Gamma_2(S) is accepted on tie-break.
    4. Tertiary Gate (Xi): Representative distortion tie-breaking when both Phi_1 and Gamma_2
       are non-increasing.
       Xi = 1/2 ||rho(omega) - rho(omega_ref)||_tr breaks ties between geometrically distinct cochains.

    Antipodal Boundary:
    Because Xi(v, -v) == 0, spectral trace metrics cannot distinguish antipodal proposals.
    Orientation must be certified combinatorially.
    """

    def __init__(self, r_max: float = 1.0, eps: float = 1e-9) -> None:
        self.r_max = r_max
        self.eps = eps

    def compute_r_cl(self, phi_1: float, gamma_2: float) -> Optional[float]:
        """Compute closure ratio R_cl = gamma_2 / phi_1 with piecewise guard against infinite curvature."""
        if phi_1 > self.eps:
            return gamma_2 / phi_1
        if gamma_2 <= self.eps:
            return 0.0
        return None  # Represents +infinity (curvature defect present while cycle obstruction resolved)

    def evaluate_transition(
        self,
        current: DiagnosticState,
        candidate: DiagnosticState,
    ) -> Tuple[bool, str]:
        """Evaluate admissibility of moving from current state to candidate state."""
        # 1. Guardrail check: R_cl must satisfy hard feasibility ceiling
        if candidate.r_cl is None:
            return False, "Rejected: Closure ratio R_cl is +infinity (curvature defect with vanished cycle obstruction)."
        if candidate.r_cl > self.r_max:
            return False, f"Rejected: Closure ratio R_cl ({candidate.r_cl:.4f}) exceeds policy ceiling ({self.r_max:.4f})."

        # 2. Primary check: Phi_1 reduction with fail-closed non-increase fence
        if candidate.phi_1 < current.phi_1 - self.eps:
            return True, "Accepted: Primary quotient residual Phi_1 decreased."
        if candidate.phi_1 > current.phi_1:
            return False, "Rejected: Primary quotient residual Phi_1 increased (spectral metrics cannot override topological boundary)."

        # 3. Secondary check: Gamma_2 reduction under Phi_1 non-increase
        if candidate.gamma_2 < current.gamma_2 - self.eps:
            return True, "Accepted: Secondary closure curvature Gamma_2 decreased with non-increasing Phi_1."
        if candidate.gamma_2 > current.gamma_2:
            return False, "Rejected: Secondary closure curvature Gamma_2 increased with non-increasing Phi_1."

        # 4. Tertiary check: Xi tie-breaking when (Phi_1, Gamma_2) are non-increasing within eps
        if candidate.xi < current.xi - self.eps:
            return True, "Accepted: Representative distortion Xi decreased on tie-break."

        return False, "Rejected: No improvement across diagnostic hierarchy (no strict descent)."

    def compare_candidates(
        self,
        cand_a: DiagnosticState,
        cand_b: DiagnosticState,
    ) -> int:
        """Compare two candidates directly under the declared selection priority.

        Enforces a strictly transitive lexicographic total order on stored finite values:
        1. Hard feasibility: candidates satisfying R_cl <= r_max strictly dominate invalid candidates.
        2. Primary: lower Phi_1.
        3. Secondary: lower Gamma_2.
        4. Tertiary: lower Xi.

        Avoids pairwise epsilon-equivalence cycles.

        Returns:
            -1 if cand_a is strictly preferred to cand_b
            +1 if cand_b is strictly preferred to cand_a
             0 if indistinguishable under the hierarchy
        """
        # Guardrail feasibility check
        a_valid = (cand_a.r_cl is not None) and (cand_a.r_cl <= self.r_max)
        b_valid = (cand_b.r_cl is not None) and (cand_b.r_cl <= self.r_max)
        if a_valid and not b_valid:
            return -1
        if b_valid and not a_valid:
            return 1
        if not a_valid and not b_valid:
            return 0

        # Primary: Phi_1 (exact lexicographic comparison of stored finite values)
        if cand_a.phi_1 < cand_b.phi_1:
            return -1
        if cand_a.phi_1 > cand_b.phi_1:
            return 1

        # Secondary: Gamma_2
        if cand_a.gamma_2 < cand_b.gamma_2:
            return -1
        if cand_a.gamma_2 > cand_b.gamma_2:
            return 1

        # Tertiary: Xi
        if cand_a.xi < cand_b.xi:
            return -1
        if cand_a.xi > cand_b.xi:
            return 1

        return 0

    def evaluate_candidates(
        self,
        current: DiagnosticState,
        candidates: Sequence[DiagnosticState],
    ) -> List[Tuple[int, bool, str]]:
        """Evaluate candidate transitions from current state, preserving original input order."""
        results = []
        for idx, cand in enumerate(candidates):
            admissible, reason = self.evaluate_transition(current, cand)
            results.append((idx, admissible, reason))
        return results

    def rank_candidates(
        self,
        current: DiagnosticState,
        candidates: Sequence[DiagnosticState],
    ) -> List[Tuple[int, bool, str]]:
        """Rank and sort candidate transitions from current state by selection priority.

        Returns a sorted list of (original_index, admissible, reason) tuples:
        - Admissible candidates precede inadmissible candidates.
        - Candidates are ordered from most preferred to least preferred according to compare_candidates.
        - Stable on ties using original index.
        """
        evaluations = []
        for idx, cand in enumerate(candidates):
            admissible, reason = self.evaluate_transition(current, cand)
            evaluations.append((idx, cand, admissible, reason))

        def sort_key(item: Tuple[int, DiagnosticState, bool, str]):
            idx, cand, admissible, _ = item
            feasibility_rank = 0 if admissible else 1
            return (feasibility_rank, cand.phi_1, cand.gamma_2, cand.xi, idx)

        sorted_evals = sorted(evaluations, key=sort_key)
        return [(idx, admissible, reason) for idx, _, admissible, reason in sorted_evals]

    @staticmethod
    def _exact_fraction(value: Fraction, name: str) -> Fraction:
        if isinstance(value, bool) or not isinstance(value, Fraction):
            raise TypeError(f"{name} must be Fraction")
        return value

    @staticmethod
    def exact_admits(
        current: tuple[Fraction, Fraction, Fraction],
        candidate: tuple[Fraction, Fraction, Fraction, Fraction | None],
        r_max: Fraction,
        eps: Fraction,
    ) -> bool:
        """Exact rational fence. The ratio ceiling is tested before a primary decrease."""
        if len(current) != 3 or len(candidate) != 4:
            raise ValueError("exact admits expects a 3-tuple current and a 4-tuple candidate")
        cur_phi = GuardedDescentEvaluator._exact_fraction(current[0], "current phi")
        cur_gamma = GuardedDescentEvaluator._exact_fraction(current[1], "current gamma")
        cur_xi = GuardedDescentEvaluator._exact_fraction(current[2], "current xi")
        cand_phi = GuardedDescentEvaluator._exact_fraction(candidate[0], "candidate phi")
        cand_gamma = GuardedDescentEvaluator._exact_fraction(candidate[1], "candidate gamma")
        cand_xi = GuardedDescentEvaluator._exact_fraction(candidate[2], "candidate xi")
        cand_rcl = candidate[3]
        if cand_rcl is not None:
            cand_rcl = GuardedDescentEvaluator._exact_fraction(cand_rcl, "candidate r_cl")
        ceiling = GuardedDescentEvaluator._exact_fraction(r_max, "r_max")
        tolerance = GuardedDescentEvaluator._exact_fraction(eps, "eps")
        if tolerance < 0:
            raise ValueError("eps must be nonnegative")
        if cand_rcl is None or ceiling < cand_rcl:
            return False
        if cand_phi < cur_phi - tolerance:
            return True
        if cur_phi < cand_phi:
            return False
        if cand_gamma < cur_gamma - tolerance:
            return True
        if cur_gamma < cand_gamma:
            return False
        if cand_xi < cur_xi - tolerance:
            return True
        return False

    @staticmethod
    def exact_compare(
        left: tuple[Fraction, Fraction, Fraction, Fraction | None],
        right: tuple[Fraction, Fraction, Fraction, Fraction | None],
        r_max: Fraction,
    ) -> int:
        """Return -1, 0, or 1 under feasibility, then phi, gamma, and xi."""
        if len(left) != 4 or len(right) != 4:
            raise ValueError("exact compare expects 4-tuples")
        ceiling = GuardedDescentEvaluator._exact_fraction(r_max, "r_max")

        def feasible(row: tuple[Fraction, Fraction, Fraction, Fraction | None]) -> bool:
            rcl = row[3]
            if rcl is None:
                return False
            rcl = GuardedDescentEvaluator._exact_fraction(rcl, "r_cl")
            return rcl <= ceiling

        for row, name in ((left, "left"), (right, "right")):
            GuardedDescentEvaluator._exact_fraction(row[0], f"{name} phi")
            GuardedDescentEvaluator._exact_fraction(row[1], f"{name} gamma")
            GuardedDescentEvaluator._exact_fraction(row[2], f"{name} xi")
        left_ok = feasible(left)
        right_ok = feasible(right)
        if left_ok and not right_ok:
            return -1
        if right_ok and not left_ok:
            return 1
        if not left_ok and not right_ok:
            return 0
        for index in range(3):
            if left[index] < right[index]:
                return -1
            if right[index] < left[index]:
                return 1
        return 0

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/__init__.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/__init__.py`
- sha256: `3e3370fd70850164db3e0042c912524cf13d30e54baebd0925a7493afc74a36c`
- words: 7

```python
"""Operator lifts and representation limits core package."""

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/tests/test_guarded_descent_integration.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/tests/test_guarded_descent_integration.py`
- sha256: `2c5e617463808292a99278a7f6a4a5e4457ed7065d640ad3dc5edb99a247172c`
- words: 2866

```python
"""Integration tests comparing Phi_1, Gamma_2, and Xi orderings on discrete graph instances.

Validates the declared selection priority (Monograph §2 and GuardedDescentEvaluator):
1. Primary Dominance: Phi_1 reduction strictly dominates Xi reduction on discrete graphs.
2. Secondary Dominance: Gamma_2 closure curvature reduction strictly dominates Xi on Phi_1 ties.
3. Tertiary Decisiveness: Xi acts as a decisive diagnostic tie-breaker when (Phi_1, Gamma_2) tie.
4. Boundary Guardrail: R_cl = Gamma_2 / Phi_1 > r_max rejects candidate despite favorable Xi.
5. Infinite Curvature Refusal: Phi_1 <= eps while Gamma_2 > eps yields R_cl = +infinity, rejecting the proposal.
6. Fail-Closed Non-Increase Fence: Any increase in Phi_1 (even sub-epsilon creep) is rejected despite favorable Xi.
7. Antipodal Blindness: Xi(v, -v) == 0 confirms that spectral trace distance cannot distinguish
   orientation sign, which must be certified combinatorially.
8. Full Multi-Candidate Ordering: Verifies complete ordering of competing cochains on a cell complex.
"""

import math
import sys
from pathlib import Path
from typing import List, Sequence, Tuple

import numpy as np
import pytest
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_operator_lifts_core import (
    DensityOperator,
    DiagnosticState,
    GuardedDescentEvaluator,
    OperatorLifts,
)


class DiscreteComplex:
    """Finite 2-dimensional cell complex (graph with 2-cells)."""

    def __init__(
        self,
        num_vertices: int,
        edges: List[Tuple[int, int]],
        faces: List[List[int]],  # list of signed edge incidence vectors
    ) -> None:
        self.num_vertices = num_vertices
        self.edges = edges
        self.num_edges = len(edges)
        self.num_faces = len(faces)

        # 1-boundary matrix B (edges x vertices): (B f)_e = f(v) - f(u) for e=(u, v)
        self.B = np.zeros((self.num_edges, self.num_vertices), dtype=float)
        for e, (u, v) in enumerate(edges):
            self.B[e, u] = -1.0
            self.B[e, v] = 1.0

        # 2-boundary matrix d1 (faces x edges)
        if faces:
            self.d1 = np.array(faces, dtype=float)
            if self.d1.shape != (self.num_faces, self.num_edges):
                raise ValueError("faces shape does not match (num_faces, num_edges)")
        else:
            self.d1 = np.zeros((0, self.num_edges), dtype=float)

    def compute_phi_1(self, omega: Sequence[float]) -> Tuple[float, np.ndarray]:
        """Compute Phi_1 = min ||omega - B alpha||_1 via LP."""
        arr = np.asarray(omega, dtype=float)
        m = self.num_edges
        n = self.num_vertices

        # min sum(h^+ + h^-) s.t. h^+ - h^- + B alpha = arr, h^+, h^- >= 0
        c = np.concatenate([np.ones(m), np.ones(m), np.zeros(n)])
        A_eq = np.hstack([np.eye(m), -np.eye(m), self.B])
        b_eq = arr
        bounds = [(0, None)] * (2 * m) + [(None, None)] * n

        res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"Phi_1 LP failed: {res.message}")

        phi_1 = float(res.fun)
        h = res.x[:m] - res.x[m : 2 * m]
        return phi_1, h

    def compute_gamma_2(self, omega: Sequence[float]) -> float:
        """Compute Gamma_2 = ||d_1 omega||_1."""
        if self.num_faces == 0:
            return 0.0
        arr = np.asarray(omega, dtype=float)
        curv = np.dot(self.d1, arr)
        return float(np.sum(np.abs(curv)))

    def verify_complex_integrity(self) -> bool:
        """Verify the d_1 d_0 == 0 chain complex identity."""
        if self.num_faces == 0 or self.num_edges == 0:
            return True
        d1_d0 = np.dot(self.d1, self.B)
        return bool(np.allclose(d1_d0, 0.0, atol=1e-12))

    @property
    def d1_operator_norm_1(self) -> float:
        """Induced l1 -> l1 operator norm of d_1: maximum column sum of |d_1|."""
        if self.num_faces == 0:
            return 0.0
        return float(np.max(np.sum(np.abs(self.d1), axis=0)))

    def evaluate_state(
        self,
        omega: Sequence[float],
        target_ref: Sequence[float],
        evaluator: GuardedDescentEvaluator,
    ) -> DiagnosticState:
        """Evaluate full diagnostic state (phi_1, gamma_2, r_cl, xi) for cochain omega."""
        phi_1, _ = self.compute_phi_1(omega)
        gamma_2 = self.compute_gamma_2(omega)
        r_cl = evaluator.compute_r_cl(phi_1, gamma_2)

        # Compute Xi trace distance to target reference with native zero-cochain handling
        omega_arr = np.asarray(omega, dtype=float)
        target_arr = np.asarray(target_ref, dtype=float)
        omega_mass = float(np.sum(np.abs(omega_arr)))
        target_mass = float(np.sum(np.abs(target_arr)))

        if omega_mass <= 1e-15:
            # Native clean closure: zero cochain has no projective direction
            xi = 0.0 if target_mass <= 1e-15 else 1.0
        elif target_mass <= 1e-15:
            xi = 1.0
        else:
            rho_omega = OperatorLifts.density_lift(omega_arr)
            rho_target = OperatorLifts.density_lift(target_arr)
            xi = OperatorLifts.trace_distance(rho_omega, rho_target)

        return DiagnosticState(phi_1=phi_1, gamma_2=gamma_2, r_cl=r_cl, xi=xi)


@pytest.fixture
def theta_complex() -> DiscreteComplex:
    """Theta graph with 4 vertices, 5 edges, and 2 oriented faces.

    Edges:
      e0: (0, 1)
      e1: (1, 2)
      e2: (0, 2)
      e3: (0, 3)
      e4: (3, 2)

    Cycles / Faces:
      f0: e0 + e1 - e2  (upper cycle: 0 -> 1 -> 2 <- 0)
      f1: e3 + e4 - e2  (lower cycle: 0 -> 3 -> 2 <- 0)
    """
    edges = [(0, 1), (1, 2), (0, 2), (0, 3), (3, 2)]
    faces = [
        [1.0, 1.0, -1.0, 0.0, 0.0],
        [0.0, 0.0, -1.0, 1.0, 1.0],
    ]
    return DiscreteComplex(num_vertices=4, edges=edges, faces=faces)


@pytest.fixture
def triangle_complex() -> DiscreteComplex:
    """Oriented triangle C_3 with 3 vertices, 3 edges, and 1 face."""
    edges = [(0, 1), (1, 2), (2, 0)]
    faces = [[1.0, 1.0, 1.0]]
    return DiscreteComplex(num_vertices=3, edges=edges, faces=faces)


def test_primary_dominance_phi1_over_xi_on_discrete_theta_graph(theta_complex):
    """Verify that lower Phi_1 strictly dominates lower Xi on discrete cochains.

    Candidate A achieves a true reduction in 1-cycle obstruction Phi_1, but has higher Xi.
    Candidate B retains high Phi_1, but has lower Xi to the target reference.
    The evaluator MUST accept Candidate A and reject Candidate B.
    """
    evaluator = GuardedDescentEvaluator(r_max=2.0)
    target_ref = [1.0, 1.0, 0.0, 0.0, 0.0]

    # Current cochain: circulation on upper cycle, Phi_1 = 3.0
    omega_curr = [1.0, 1.0, -1.0, 0.0, 0.0]
    state_curr = theta_complex.evaluate_state(omega_curr, target_ref, evaluator)
    assert math.isclose(state_curr.phi_1, 3.0, abs_tol=1e-5)

    # Candidate A: partially repairs circulation, reducing Phi_1 to 1.5, Xi = 0.577
    omega_cand_a = [0.5, 0.5, -0.5, 0.0, 0.0]
    state_a = theta_complex.evaluate_state(omega_cand_a, target_ref, evaluator)
    assert math.isclose(state_a.phi_1, 1.5, abs_tol=1e-5)

    # Candidate B: worsens Phi_1 to 3.2, but modifies coordinate distribution to get low Xi = 0.250
    omega_cand_b = [1.5, 1.5, -0.2, 0.0, 0.0]
    state_b = theta_complex.evaluate_state(omega_cand_b, target_ref, evaluator)
    assert math.isclose(state_b.phi_1, 3.2, abs_tol=1e-5)
    assert state_b.xi < state_a.xi  # B looks better spectrally (0.250 < 0.577)

    # 1. Direct comparison: Candidate A is strictly preferred to Candidate B
    assert evaluator.compare_candidates(state_a, state_b) == -1
    assert evaluator.compare_candidates(state_b, state_a) == 1

    # 2. Transition evaluations from current state
    acc_a, msg_a = evaluator.evaluate_transition(state_curr, state_a)
    assert acc_a is True
    assert "Primary quotient residual Phi_1 decreased" in msg_a

    acc_b, msg_b = evaluator.evaluate_transition(state_curr, state_b)
    assert acc_b is False
    assert "Primary quotient residual Phi_1 increased" in msg_b


def test_secondary_dominance_gamma2_over_xi_on_tied_phi1(theta_complex):
    """Verify that when Phi_1 is tied, lower Gamma_2 strictly dominates lower Xi.

    Two candidates have identical 1-cycle obstruction Phi_1 = 1.0.
    Candidate A has lower closure defect Gamma_2 = 1.0 but higher Xi = 1.0.
    Candidate B has higher closure defect Gamma_2 = 2.0 but lower Xi = 0.0.
    The evaluator MUST prefer Candidate A.
    """
    evaluator = GuardedDescentEvaluator(r_max=2.5)
    target_ref = [0.0, 0.0, -1.0, 0.0, 0.0]

    # Candidate A: Edge 0 has Phi_1 = 1.0, Gamma_2 = 1.0, Xi = 1.0
    omega_a = [1.0, 0.0, 0.0, 0.0, 0.0]
    state_a = theta_complex.evaluate_state(omega_a, target_ref, evaluator)

    # Candidate B: Edge 2 (shared between faces) has Phi_1 = 1.0, Gamma_2 = 2.0, Xi = 0.0
    omega_b = [0.0, 0.0, -1.0, 0.0, 0.0]
    state_b = theta_complex.evaluate_state(omega_b, target_ref, evaluator)

    assert math.isclose(state_a.phi_1, 1.0, abs_tol=1e-5)
    assert math.isclose(state_b.phi_1, 1.0, abs_tol=1e-5)
    assert math.isclose(state_a.phi_1, state_b.phi_1, abs_tol=1e-5)

    # Candidate A has lower Gamma_2 (1.0 < 2.0)
    assert state_a.gamma_2 < state_b.gamma_2
    assert math.isclose(state_a.gamma_2, 1.0, abs_tol=1e-5)
    assert math.isclose(state_b.gamma_2, 2.0, abs_tol=1e-5)

    # Candidate B has lower Xi (0.0 < 1.0)
    assert state_b.xi < state_a.xi
    assert math.isclose(state_b.xi, 0.0, abs_tol=1e-5)
    assert math.isclose(state_a.xi, 1.0, abs_tol=1e-5)

    # Candidate A must be strictly preferred because Gamma_2 dominates Xi under tied Phi_1
    pref = evaluator.compare_candidates(state_a, state_b)
    assert pref == -1, f"Expected cand_a to win on Gamma_2, got {pref}"
    assert evaluator.compare_candidates(state_b, state_a) == 1


def test_tertiary_decisiveness_xi_on_tied_phi1_and_gamma2(theta_complex):
    """Verify that when both Phi_1 and Gamma_2 tie, Xi acts as the decisive tie-breaker."""
    evaluator = GuardedDescentEvaluator(r_max=2.0)
    target_ref = [1.0, 0.5, 0.0, 0.0, 0.0]

    # State current
    state_curr = DiagnosticState(phi_1=1.0, gamma_2=0.5, r_cl=0.5, xi=0.8)

    # Candidate A: identical Phi_1 and Gamma_2, lower Xi = 0.3
    state_cand_a = DiagnosticState(phi_1=1.0, gamma_2=0.5, r_cl=0.5, xi=0.3)

    # Candidate B: identical Phi_1 and Gamma_2, higher Xi = 0.7
    state_cand_b = DiagnosticState(phi_1=1.0, gamma_2=0.5, r_cl=0.5, xi=0.7)

    # Candidate A is strictly preferred to Candidate B
    assert evaluator.compare_candidates(state_cand_a, state_cand_b) == -1
    assert evaluator.compare_candidates(state_cand_b, state_cand_a) == 1

    # Transition from curr to A is accepted on Xi tie-break
    acc_a, msg_a = evaluator.evaluate_transition(state_curr, state_cand_a)
    assert acc_a is True
    assert "Xi decreased on tie-break" in msg_a

    # Transition from curr to B is accepted as well (Xi decreased from 0.8 to 0.7)
    acc_b, msg_b = evaluator.evaluate_transition(state_curr, state_cand_b)
    assert acc_b is True


def test_guardrail_refusal_exceeding_rmax_rejects_candidate():
    """Verify that boundary ratio R_cl > r_max rejects a candidate even when Xi is minimized."""
    evaluator = GuardedDescentEvaluator(r_max=1.0)
    state_curr = DiagnosticState(phi_1=1.0, gamma_2=0.8, r_cl=0.8, xi=0.9)

    # Candidate: tied Phi_1, lower Xi = 0.1, but high Gamma_2 = 1.5 -> R_cl = 1.5 > r_max = 1.0
    state_blown = DiagnosticState(phi_1=1.0, gamma_2=1.5, r_cl=1.5, xi=0.1)

    accepted, reason = evaluator.evaluate_transition(state_curr, state_blown)
    assert accepted is False
    assert "Closure ratio R_cl" in reason or "Secondary closure curvature Gamma_2 increased" in reason


def test_infinite_curvature_branch_rejection():
    """Verify that Phi_1 <= eps with Gamma_2 > eps yields R_cl = None (+inf) and is rejected.

    Note on Mathematical Realizability vs Numerical Classification:
    For any exact cochain complex with d_1 d_0 = 0, Gamma_2(v) <= ||d_1||_{1->1} Phi_1(v).
    Thus exact Phi_1(v) = 0 mathematically implies Gamma_2(v) = 0; an exact cochain with
    Phi_1 = 0 and Gamma_2 > 0 cannot exist on a valid complex.
    However, with floating-point numerical thresholding (eps), an approximate state may have
    Phi_1 <= eps (classified numerically as resolved) while Gamma_2 > eps persists.
    This fixture tests the evaluator's fail-closed guardrail against such numerical-threshold
    or inconsistent states, ensuring R_cl = None (+infinity) halts descent.
    """
    evaluator = GuardedDescentEvaluator(r_max=1.0, eps=1e-5)

    # Compute R_cl when Phi_1 = 0 and Gamma_2 = 0.5
    r_cl = evaluator.compute_r_cl(phi_1=0.0, gamma_2=0.5)
    assert r_cl is None  # represents +infinity

    state_curr = DiagnosticState(phi_1=1.0, gamma_2=0.2, r_cl=0.2, xi=0.5)
    # Candidate with vanished Phi_1 but persistent curvature tearing (numerical fixture)
    state_tear = DiagnosticState(phi_1=0.0, gamma_2=0.5, r_cl=None, xi=0.1)

    # In GuardedDescentEvaluator, hard feasibility check rejects state_tear because R_cl is None (+inf)
    acc, reason = evaluator.evaluate_transition(state_curr, state_tear)
    assert acc is False
    assert "+infinity" in reason

    state_zero_curr = DiagnosticState(phi_1=0.0, gamma_2=0.0, r_cl=0.0, xi=0.5)
    acc_z, reason_z = evaluator.evaluate_transition(state_zero_curr, state_tear)
    assert acc_z is False
    assert "+infinity" in reason_z


def test_strict_non_increase_fence_rejects_sub_epsilon_creep():
    """Verify that any increase in Phi_1 (even sub-epsilon creep) is strictly rejected despite favorable Xi."""
    evaluator = GuardedDescentEvaluator(r_max=1.0, eps=1e-6)
    state_curr = DiagnosticState(phi_1=1.0, gamma_2=0.2, r_cl=0.2, xi=0.8)

    # Candidate has slightly worse Phi_1 (+ 1e-8) with perfect Xi = 0.0
    state_creep = DiagnosticState(phi_1=1.0 + 1e-8, gamma_2=0.2, r_cl=0.2, xi=0.0)

    accepted, reason = evaluator.evaluate_transition(state_curr, state_creep)
    assert accepted is False
    assert "Primary quotient residual Phi_1 increased" in reason


def test_antipodal_blindness_demonstrates_need_for_topological_orientation(triangle_complex):
    """Verify that Xi(v, -v) == 0 cannot distinguish orientation sign, requiring combinatorial topology.

    On oriented triangle C_3:
    v = [1.0, 1.0, 1.0] has counter-clockwise circulation holonomy +3.
    -v = [-1.0, -1.0, -1.0] has clockwise circulation holonomy -3.
    Their trace distance Xi(v, -v) == 0.0!
    """
    v = [1.0, 1.0, 1.0]
    neg_v = [-1.0, -1.0, -1.0]

    rho_v = OperatorLifts.density_lift(v)
    rho_neg_v = OperatorLifts.density_lift(neg_v)

    # Spectral trace distance is zero
    xi_dist = OperatorLifts.trace_distance(rho_v, rho_neg_v)
    assert xi_dist == 0.0

    # But topological holonomy around face differs by sign (+3 vs -3)
    holonomy_v = float(np.dot(triangle_complex.d1[0], v))
    holonomy_neg_v = float(np.dot(triangle_complex.d1[0], neg_v))
    assert holonomy_v == 3.0
    assert holonomy_neg_v == -3.0
    assert holonomy_v != holonomy_neg_v

    # Combinatorial orientation must be maintained externally; spectral representation is blind to it
    assert math.isclose(abs(holonomy_v), abs(holonomy_neg_v))


def test_full_candidate_ranking_on_multicycle_cell_complex(theta_complex):
    """Verify complete ordering of multiple competing cochain proposals on a cell complex."""
    evaluator = GuardedDescentEvaluator(r_max=1.0)
    target_ref = [1.0, 1.0, 0.0, 0.0, 0.0]

    state_curr = DiagnosticState(phi_1=2.0, gamma_2=0.5, r_cl=0.25, xi=0.8)

    # Five competing proposals:
    # Cand 0: primary descent (Phi_1 = 1.0, Gamma_2 = 0.5, Xi = 0.9)
    # Cand 1: primary descent, better tie-break (Phi_1 = 1.0, Gamma_2 = 0.2, Xi = 0.4)
    # Cand 2: secondary descent on Phi_1 tie (Phi_1 = 2.0, Gamma_2 = 0.1, Xi = 0.7)
    # Cand 3: tertiary descent on (Phi_1, Gamma_2) tie (Phi_1 = 2.0, Gamma_2 = 0.5, Xi = 0.3)
    # Cand 4: worsening Phi_1 (Phi_1 = 3.0, Gamma_2 = 0.0, Xi = 0.0)
    cands = [
        DiagnosticState(phi_1=1.0, gamma_2=0.5, r_cl=0.5, xi=0.9),
        DiagnosticState(phi_1=1.0, gamma_2=0.2, r_cl=0.2, xi=0.4),
        DiagnosticState(phi_1=2.0, gamma_2=0.1, r_cl=0.05, xi=0.7),
        DiagnosticState(phi_1=2.0, gamma_2=0.5, r_cl=0.25, xi=0.3),
        DiagnosticState(phi_1=3.0, gamma_2=0.0, r_cl=0.0, xi=0.0),
    ]

    # 1. Unsorted candidate evaluations preserving original input order
    evals = evaluator.evaluate_candidates(state_curr, cands)
    assert [e[0] for e in evals] == [0, 1, 2, 3, 4]
    assert evals[0][1] is True  # Cand 0 accepted
    assert evals[1][1] is True  # Cand 1 accepted
    assert evals[2][1] is True  # Cand 2 accepted
    assert evals[3][1] is True  # Cand 3 accepted
    assert evals[4][1] is False  # Cand 4 rejected

    # 2. Sorted candidate ranking by declared selection priority
    ranked = evaluator.rank_candidates(state_curr, cands)
    # Cand 1 is best overall (Phi_1 = 1.0, Gamma_2 = 0.2, Xi = 0.4)
    # Cand 0 is second best (Phi_1 = 1.0, Gamma_2 = 0.5, Xi = 0.9)
    # Cand 2 is third best (Phi_1 = 2.0, Gamma_2 = 0.1, Xi = 0.7)
    # Cand 3 is fourth best (Phi_1 = 2.0, Gamma_2 = 0.5, Xi = 0.3)
    # Cand 4 is rejected and ranks last
    assert [r[0] for r in ranked] == [1, 0, 2, 3, 4]
    assert ranked[0][1] is True
    assert ranked[1][1] is True
    assert ranked[2][1] is True
    assert ranked[3][1] is True
    assert ranked[4][1] is False

    # Pairwise comparison verifies Cand 1 is the best overall:
    assert evaluator.compare_candidates(cands[1], cands[0]) == -1
    assert evaluator.compare_candidates(cands[1], cands[2]) == -1
    assert evaluator.compare_candidates(cands[1], cands[3]) == -1
    assert evaluator.compare_candidates(cands[1], cands[4]) == -1


def test_comparator_transitivity_no_preference_cycles(theta_complex):
    """Verify that candidate comparison is strictly transitive and admits no preference cycles.

    Review reproduction case:
    Phi_1 values: A = 1.00000000, B = 1.00000075, C = 1.00000150.
    Gamma_2 values: A = 1.5000030, B = 1.5000015, C = 1.5000000.
    Under pairwise epsilon ties, B < A, C < B, and A < C formed a preference cycle.
    Under exact lexicographical comparison of stored finite values:
    A.phi_1 < B.phi_1 < C.phi_1, so A is strictly preferred to B, B to C, and A to C.
    No preference cycle exists.
    """
    evaluator = GuardedDescentEvaluator(r_max=2.0)
    target_ref = [1.0, 0.0, 0.0, 0.0, 0.0]

    phi_a, gamma_a = 1.00000000, 1.5000030
    phi_b, gamma_b = 1.00000075, 1.5000015
    phi_c, gamma_c = 1.00000150, 1.5000000

    # Realizable cochains on theta complex: omega = (Phi_1, 0, 0, Gamma_2 - Phi_1, 0)
    omega_a = [phi_a, 0.0, 0.0, gamma_a - phi_a, 0.0]
    omega_b = [phi_b, 0.0, 0.0, gamma_b - phi_b, 0.0]
    omega_c = [phi_c, 0.0, 0.0, gamma_c - phi_c, 0.0]

    state_a = theta_complex.evaluate_state(omega_a, target_ref, evaluator)
    state_b = theta_complex.evaluate_state(omega_b, target_ref, evaluator)
    state_c = theta_complex.evaluate_state(omega_c, target_ref, evaluator)

    # Verify that all satisfy ratio ceiling R_cl <= 2.0
    assert state_a.r_cl <= 2.0
    assert state_b.r_cl <= 2.0
    assert state_c.r_cl <= 2.0

    # Comparisons must be strictly transitive without cycles:
    # A has lowest Phi_1 -> A preferred to B and C
    comp_ba = evaluator.compare_candidates(state_b, state_a)
    comp_cb = evaluator.compare_candidates(state_c, state_b)
    comp_ac = evaluator.compare_candidates(state_a, state_c)

    assert comp_ba == 1   # A is preferred to B
    assert comp_cb == 1   # B is preferred to C
    assert comp_ac == -1  # A is preferred to C

    # Strictly transitive: A preferred to B and B preferred to C implies A preferred to C
    assert not (comp_ba == -1 and comp_cb == -1 and comp_ac == 1)


def test_ratio_guard_consistent_between_transition_and_comparison(theta_complex):
    """Verify that ratio ceiling R_cl <= r_max is consistently enforced across transition and comparison.

    Review reproduction case:
    theta complex with r_max = 1.5:
    omega_curr = (2, 0, 0, 0, 0) -> Phi_1 = 2.0, Gamma_2 = 2.0, R_cl = 1.0.
    omega_cand = (0, 0, -1.5, 0, 0) -> Phi_1 = 1.5, Gamma_2 = 3.0, R_cl = 2.0.
    Candidate reduces Phi_1 from 2.0 to 1.5, but violates R_cl <= 1.5 (R_cl = 2.0).
    Both evaluate_transition and compare_candidates MUST reject the candidate as infeasible.
    """
    evaluator = GuardedDescentEvaluator(r_max=1.5)
    target_ref = [1.0, 0.0, 0.0, 0.0, 0.0]

    omega_curr = [2.0, 0.0, 0.0, 0.0, 0.0]
    omega_cand = [0.0, 0.0, -1.5, 0.0, 0.0]

    state_curr = theta_complex.evaluate_state(omega_curr, target_ref, evaluator)
    state_cand = theta_complex.evaluate_state(omega_cand, target_ref, evaluator)

    assert math.isclose(state_curr.phi_1, 2.0, abs_tol=1e-5)
    assert math.isclose(state_curr.gamma_2, 2.0, abs_tol=1e-5)
    assert math.isclose(state_curr.r_cl, 1.0, abs_tol=1e-5)

    assert math.isclose(state_cand.phi_1, 1.5, abs_tol=1e-5)
    assert math.isclose(state_cand.gamma_2, 3.0, abs_tol=1e-5)
    assert math.isclose(state_cand.r_cl, 2.0, abs_tol=1e-5)

    # 1. evaluate_transition: rejected because candidate R_cl (2.0) exceeds r_max (1.5)
    acc, msg = evaluator.evaluate_transition(state_curr, state_cand)
    assert acc is False
    assert "exceeds policy ceiling" in msg

    # 2. compare_candidates: current state preferred because candidate violates r_max
    assert evaluator.compare_candidates(state_curr, state_cand) == -1
    assert evaluator.compare_candidates(state_cand, state_curr) == 1


def test_zero_cochain_clean_closure_integration(theta_complex):
    """Verify that zero cochains evaluate cleanly and terminate before density diagnostics."""
    evaluator = GuardedDescentEvaluator(r_max=1.0)
    target_ref = [1.0, 1.0, 0.0, 0.0, 0.0]

    omega_curr = [1.0, 1.0, -1.0, 0.0, 0.0]
    state_curr = theta_complex.evaluate_state(omega_curr, target_ref, evaluator)

    # Zero cochain (clean closure, zero residual)
    omega_zero = [0.0, 0.0, 0.0, 0.0, 0.0]
    state_zero = theta_complex.evaluate_state(omega_zero, target_ref, evaluator)

    assert state_zero.phi_1 == 0.0
    assert state_zero.gamma_2 == 0.0
    assert state_zero.r_cl == 0.0
    assert state_zero.xi == 1.0  # maximal distortion to nonzero target_ref

    # Evaluating transition to zero cochain is accepted on primary quotient residual reduction
    acc, msg = evaluator.evaluate_transition(state_curr, state_zero)
    assert acc is True
    assert "Primary quotient residual Phi_1 decreased" in msg

    # When target_ref is also zero
    state_zero_target = theta_complex.evaluate_state(omega_zero, omega_zero, evaluator)
    assert state_zero_target.xi == 0.0


def test_chain_complex_compatibility_bound_and_exact_closure(theta_complex, triangle_complex):
    r"""Verify the chain complex identity d_1 d_0 == 0 and the compatibility bound.

    Theorem:
    For any cochain complex with d_1 d_0 = 0:
        Gamma_2(v) <= ||d_1||_{1->1} * Phi_1(v)
    Consequently, Phi_1(v) == 0 implies Gamma_2(v) == 0.
    """
    assert theta_complex.verify_complex_integrity()
    assert triangle_complex.verify_complex_integrity()

    norm_d1 = theta_complex.d1_operator_norm_1
    assert norm_d1 == 2.0  # maximum column sum of |d_1| on theta complex

    # Test across a variety of test cochains
    test_cochains = [
        [1.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0, 0.0],
        [1.0, 1.0, -1.0, 0.0, 0.0],
        [0.5, -0.5, 0.2, -0.1, 0.3],
        [2.0, -1.0, 0.0, 1.5, -0.5],
    ]

    for vec in test_cochains:
        phi_1, _ = theta_complex.compute_phi_1(vec)
        gamma_2 = theta_complex.compute_gamma_2(vec)
        assert gamma_2 <= norm_d1 * phi_1 + 1e-12, (
            f"Compatibility bound violated: Gamma_2={gamma_2} > {norm_d1} * Phi_1={phi_1}"
        )

    # Verify coboundary (exact cycle): Phi_1 == 0 -> Gamma_2 == 0
    alpha = np.array([1.0, 2.0, -1.0, 0.5])
    coboundary = np.dot(theta_complex.B, alpha)
    phi_exact, _ = theta_complex.compute_phi_1(coboundary)
    gamma_exact = theta_complex.compute_gamma_2(coboundary)
    assert math.isclose(phi_exact, 0.0, abs_tol=1e-9)
    assert math.isclose(gamma_exact, 0.0, abs_tol=1e-9)


```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/tests/test_operator_lifts.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/tests/test_operator_lifts.py`
- sha256: `7eed07abfcf1558c4cffda35858dc73f8491f4515b1c2bf41ce692d82cd202b2`
- words: 1769

```python
"""Unit tests for Operator Lifts, Trace Metrics, and Representation Limits."""

import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_operator_lifts_core import DensityOperator, GuardedDescentEvaluator, OperatorLifts


def test_linear_trace_embedding_isometry():
    """Verify that ||F_lin(v)||_tr == ||v||_1."""
    v = [3.0, -4.0, 12.0, 0.0]
    l1_norm = sum(abs(x) for x in v)
    t_op = OperatorLifts.linear_embedding(v)
    assert math.isclose(t_op.trace_norm, l1_norm, rel_tol=1e-9)
    assert math.isclose(t_op.trace_norm, 19.0, rel_tol=1e-9)


def test_lossy_collision_principle_positive_and_negative():
    """Verify that F_den(c * v) == F_den(v) for all nonzero scalars c (both c > 0 and c < 0)."""
    v = [2.0, -1.0, 5.0]
    rho_1 = OperatorLifts.density_lift(v)
    rho_2 = OperatorLifts.density_lift([x * 42.0 for x in v])
    rho_3 = OperatorLifts.density_lift([x * -1.0 for x in v])
    rho_4 = OperatorLifts.density_lift([x * -0.001 for x in v])

    # State vectors match under canonical gauge
    assert np.allclose(rho_1.state_vector, rho_2.state_vector, atol=1e-9)
    assert np.allclose(rho_1.state_vector, rho_3.state_vector, atol=1e-9)
    assert np.allclose(rho_1.state_vector, rho_4.state_vector, atol=1e-9)

    # Density matrices are identically equal
    assert np.allclose(rho_1.density_matrix, rho_2.density_matrix, atol=1e-9)
    assert np.allclose(rho_1.density_matrix, rho_3.density_matrix, atol=1e-9)
    assert np.allclose(rho_1.density_matrix, rho_4.density_matrix, atol=1e-9)

    # Direct operator equality
    assert rho_1 == rho_2 == rho_3 == rho_4


def test_reconstruction_obstruction_and_fiber():
    """Verify fiber structure and reconstruction requirements with mass and orientation anchor."""
    v = [1.0, -2.0, 3.0]
    v_arr = np.array(v, dtype=float)
    v_neg_arr = -v_arr
    mass_true = float(sum(abs(x) for x in v))
    rho_pos = OperatorLifts.density_lift(v)
    rho_neg = OperatorLifts.density_lift([-x for x in v])

    # 1. Attempt reconstruction without mass -> MUST FAIL
    success, recon, msg = OperatorLifts.attempt_reconstruction(rho_pos, admitted_mass=None)
    assert not success
    assert recon is None
    assert "Lossy Collision Principle" in msg

    # 2. Attempt reconstruction with true mass -> Returns candidate pair {v, -v}
    success_with_mass, pair, _ = OperatorLifts.attempt_reconstruction(rho_pos, admitted_mass=mass_true)
    assert success_with_mass
    assert isinstance(pair, tuple) and len(pair) == 2
    cand1, cand2 = pair
    assert (np.allclose(cand1, v_arr, atol=1e-9) and np.allclose(cand2, v_neg_arr, atol=1e-9)) or (
        np.allclose(cand1, v_neg_arr, atol=1e-9) and np.allclose(cand2, v_arr, atol=1e-9)
    )

    # 3. Compare reconstruction for v and -v: both yield identical candidate pair
    success_neg, pair_neg, _ = OperatorLifts.attempt_reconstruction(rho_neg, admitted_mass=mass_true)
    assert success_neg
    cand_neg1, cand_neg2 = pair_neg
    assert (np.allclose(cand_neg1, v_arr, atol=1e-9) and np.allclose(cand_neg2, v_neg_arr, atol=1e-9)) or (
        np.allclose(cand_neg1, v_neg_arr, atol=1e-9) and np.allclose(cand_neg2, v_arr, atol=1e-9)
    )

    # 4. Reconstruction with orientation anchor (+1 or -1) resolves to a single vector
    succ_pos, single_pos, _ = OperatorLifts.attempt_reconstruction(
        rho_pos, admitted_mass=mass_true, orientation_anchor=+1
    )
    assert succ_pos
    assert np.allclose(single_pos, v_arr, atol=1e-9)

    succ_neg, single_neg, _ = OperatorLifts.attempt_reconstruction(
        rho_pos, admitted_mass=mass_true, orientation_anchor=-1
    )
    assert succ_neg
    assert np.allclose(single_neg, v_neg_arr, atol=1e-9)

    # 5. Reconstruction with reference vector anchor
    succ_ref, single_ref, _ = OperatorLifts.attempt_reconstruction(
        rho_pos, admitted_mass=mass_true, orientation_anchor=v_arr
    )
    assert succ_ref
    assert np.allclose(single_ref, v_arr, atol=1e-9)


def test_density_operator_rejects_unnormalized():
    """Verify that direct construction of DensityOperator strictly rejects non-unit trace vectors."""
    # Trace of |psi><psi| where psi = [2.0, 0.0] is 4.0 != 1.0
    with pytest.raises(ValueError, match="unit L2 norm"):
        DensityOperator([2.0, 0.0])

    # Trace of [0.5, 0.5] is 0.5 != 1.0
    with pytest.raises(ValueError, match="unit L2 norm"):
        DensityOperator([0.5, 0.5])

    # Trace of [0.0, 0.0] is 0.0 != 1.0
    with pytest.raises(ValueError, match="unit L2 norm"):
        DensityOperator([0.0, 0.0])

    # Valid unit state vector succeeds
    valid_psi = [1.0 / math.sqrt(2), -1.0 / math.sqrt(2)]
    d = DensityOperator(valid_psi)
    assert math.isclose(d.trace, 1.0, abs_tol=1e-9)


def test_density_lift_small_mass_domain():
    """Verify that density_lift accepts nonzero vectors with small mass (e.g. 1e-13), matching Definition 4.1."""
    small_v = [1e-13, 0.0, -1e-13]
    rho = OperatorLifts.density_lift(small_v)
    assert math.isclose(rho.trace, 1.0, abs_tol=1e-9)
    assert rho.state_vector.shape == (3,)


def test_array_objects_defend_against_post_construction_mutation():
    """Verify that array-backed operators protect internal state and set hashing against mutation."""
    # 1. LinearTraceOperator
    t = OperatorLifts.linear_embedding([1.0, -2.0])
    s_t = {t}
    diag = t.diagonal
    with pytest.raises(ValueError):
        diag[0] = 999.0
    # Even if caller forces writeable flag on the returned copy:
    diag.flags.writeable = True
    diag[0] = 999.0
    # Original operator remains intact and hash in set is preserved
    assert t.diagonal[0] == 1.0
    assert t in s_t

    # 2. DensityOperator
    rho = OperatorLifts.density_lift([3.0, -4.0])
    s_rho = {rho}
    sv = rho.state_vector
    with pytest.raises(ValueError):
        sv[0] = 999.0
    sv.flags.writeable = True
    sv[0] = 999.0
    assert rho.state_vector[0] != 999.0
    assert rho in s_rho

    mat = rho.density_matrix
    with pytest.raises(ValueError):
        mat[0, 0] = 999.0
    mat.flags.writeable = True
    mat[0, 0] = 999.0
    assert rho.density_matrix[0, 0] != 999.0
    assert rho in s_rho


def test_pseudometric_on_unoriented_lines():
    """Verify trace distance Xi: zero on unoriented lines (u = c*v for c != 0), positive otherwise."""
    v = [1.0, 2.0, -3.0]
    rho_v = OperatorLifts.density_lift(v)
    rho_neg_v = OperatorLifts.density_lift([-x for x in v])
    rho_scaled_v = OperatorLifts.density_lift([x * -4.5 for x in v])

    # Distance between v and -v is exactly 0.0
    dist_antipodal = OperatorLifts.trace_distance(rho_v, rho_neg_v)
    assert math.isclose(dist_antipodal, 0.0, abs_tol=1e-9)

    # Distance between v and c*v (c < 0) is 0.0
    dist_scaled = OperatorLifts.trace_distance(rho_v, rho_scaled_v)
    assert math.isclose(dist_scaled, 0.0, abs_tol=1e-9)

    # Non-collinear cochains have strictly positive distance
    w = [0.0, 1.0, 1.0]
    rho_w = OperatorLifts.density_lift(w)
    dist_diff = OperatorLifts.trace_distance(rho_v, rho_w)
    assert dist_diff > 0.0

    # Orthogonal vectors have distance 1.0
    e1 = OperatorLifts.density_lift([1.0, 0.0])
    e2 = OperatorLifts.density_lift([0.0, 1.0])
    assert math.isclose(OperatorLifts.trace_distance(e1, e2), 1.0, abs_tol=1e-9)


def test_large_finite_inputs_overflow_prevention():
    """Verify that density_lift handles large finite inputs near float64 limits without overflow."""
    v_large = [1e308, 1e308]
    rho = OperatorLifts.density_lift(v_large)
    assert math.isclose(rho.trace, 1.0, abs_tol=1e-9)
    assert np.all(np.isfinite(rho.state_vector))
    assert np.all(np.isfinite(rho.density_matrix))
    expected_entry = 1.0 / math.sqrt(2.0)
    assert np.allclose(rho.state_vector, [expected_entry, expected_entry], atol=1e-9)


def test_reconstruction_invalid_and_nonfinite_mass():
    """Verify that attempt_reconstruction strictly rejects nonfinite or nonpositive admitted mass."""
    rho = OperatorLifts.density_lift([1.0, 2.0, 3.0])
    for invalid_mass in (float("nan"), float("inf"), float("-inf"), -1.0, 0.0, -1e-15):
        with pytest.raises(ValueError, match="Invalid admitted_mass"):
            OperatorLifts.attempt_reconstruction(rho, admitted_mass=invalid_mass)


def test_trace_distance_identical_projectors_stability():
    """Verify that trace_distance of identical or sign-flipped lifts returns exactly 0.0 without roundoff."""
    v = [1.0, 1.0, 1.0]
    rho = OperatorLifts.density_lift(v)
    rho_neg = OperatorLifts.density_lift([-1.0, -1.0, -1.0])

    # Direct self-distance
    d_self = OperatorLifts.trace_distance(rho, rho)
    assert d_self == 0.0

    # Antipodal distance
    d_neg = OperatorLifts.trace_distance(rho, rho_neg)
    assert d_neg == 0.0


def test_reconstruction_directly_from_raw_matrix():
    """Verify that attempt_reconstruction operates directly on a 2D density matrix without wrapper."""
    v = [3.0, -4.0]
    rho = OperatorLifts.density_lift(v)
    mat = rho.density_matrix  # raw 2D numpy array

    mass = float(sum(abs(x) for x in v))  # 7.0
    succ, pair, _ = OperatorLifts.attempt_reconstruction(mat, admitted_mass=mass)
    assert succ
    assert isinstance(pair, tuple) and len(pair) == 2
    cand1, cand2 = pair
    v_arr = np.array(v, dtype=float)
    assert (np.allclose(cand1, v_arr, atol=1e-9) and np.allclose(cand2, -v_arr, atol=1e-9)) or (
        np.allclose(cand1, -v_arr, atol=1e-9) and np.allclose(cand2, v_arr, atol=1e-9)
    )


def test_quotient_equality_and_hash_consistency_with_zero_coordinates():
    """Verify that antipodal inputs with zero coordinates compare equal, hash identically, and deduplicate in sets."""
    # Review reproduction: lifts of (0, -1) and (0, 1)
    rho_pos = OperatorLifts.density_lift([0.0, 1.0])
    rho_neg = OperatorLifts.density_lift([0.0, -1.0])

    assert rho_pos == rho_neg
    assert hash(rho_pos) == hash(rho_neg)
    quotient_set = {rho_pos, rho_neg}
    assert len(quotient_set) == 1, f"Expected set cardinality 1 for equal quotient objects, got {len(quotient_set)}"

    # Multiple zero coordinates
    v1 = [1.0, 0.0, -2.0, 0.0]
    v2 = [-1.0, 0.0, 2.0, 0.0]
    r1 = OperatorLifts.density_lift(v1)
    r2 = OperatorLifts.density_lift(v2)
    assert r1 == r2
    assert hash(r1) == hash(r2)
    assert len({r1, r2}) == 1


def test_trace_distance_preserves_triangle_inequality_without_near_identity_clipping():
    r"""Verify that trace distance preserves the metric triangle inequality without artificial near-identity cutoff.

    Review reproduction:
    v(t) = (cos^2 t, sin^2 t), t in {0, theta, 2*theta}, theta = 1e-7.
    Exact distances: sin(theta), sin(theta), sin(2*theta).
    The stable formulation Xi(a, b) = 1/2 ||a - b||_2 ||a + b||_2 must yield non-zero distances
    and satisfy Xi(A, C) <= Xi(A, B) + Xi(B, C).
    """
    theta = 1e-7
    t_vals = [0.0, theta, 2.0 * theta]
    rhos = []
    for t in t_vals:
        v = [math.cos(t) ** 2, math.sin(t) ** 2]
        rhos.append(OperatorLifts.density_lift(v))

    xi_ab = OperatorLifts.trace_distance(rhos[0], rhos[1])
    xi_bc = OperatorLifts.trace_distance(rhos[1], rhos[2])
    xi_ac = OperatorLifts.trace_distance(rhos[0], rhos[2])

    # All distances must be strictly positive (no spurious zero cutoff)
    assert xi_ab > 0.0
    assert xi_bc > 0.0
    assert xi_ac > 0.0

    # Distances match exact analytical values to high floating-point precision
    assert math.isclose(xi_ab, math.sin(theta), rel_tol=1e-6)
    assert math.isclose(xi_bc, math.sin(theta), rel_tol=1e-6)
    assert math.isclose(xi_ac, math.sin(2.0 * theta), rel_tol=1e-6)

    # Triangle inequality Xi(A, C) <= Xi(A, B) + Xi(B, C)
    assert xi_ac <= xi_ab + xi_bc + 1e-15


def test_reconstruction_rejects_mixed_states_outside_rank1_image():
    """Verify that attempt_reconstruction strictly rejects mixed states (e.g. 0.5 * I_2) outside rank-1 image."""
    # Mixed density matrix 0.5 * I_2
    rho_mixed = 0.5 * np.eye(2)
    succ, cand, msg = OperatorLifts.attempt_reconstruction(rho_mixed, admitted_mass=2.0)
    assert succ is False
    assert cand is None
    assert "idempotent" in msg or "Mixed states" in msg

    # Asymmetric matrix
    mat_asym = np.array([[0.8, 0.1], [0.3, 0.2]])
    succ_asym, _, msg_asym = OperatorLifts.attempt_reconstruction(mat_asym, admitted_mass=2.0)
    assert succ_asym is False
    assert "symmetric" in msg_asym

    # Non-unit trace matrix
    mat_trace = np.array([[2.0, 0.0], [0.0, 0.0]])
    succ_trace, _, msg_trace = OperatorLifts.attempt_reconstruction(mat_trace, admitted_mass=2.0)
    assert succ_trace is False
    assert "unit trace" in msg_trace


def test_reconstruction_rejects_orthogonal_and_nonfinite_anchors():
    r"""Verify that attempt_reconstruction requires ell(v) != 0 and rejects nonfinite or orthogonal anchors.

    Review reproduction:
    v = (1, 1), a = (1, -1) has <a, v> = <a, -v> = 0.
    The anchor provides no orientation information and must be rejected as unresolved.
    """
    v = [1.0, 1.0]
    rho = OperatorLifts.density_lift(v)
    mass = 2.0

    # Orthogonal anchor <a, v> == 0
    anchor_ortho = [1.0, -1.0]
    succ_ortho, cand_ortho, msg_ortho = OperatorLifts.attempt_reconstruction(
        rho, admitted_mass=mass, orientation_anchor=anchor_ortho
    )
    assert succ_ortho is False
    assert cand_ortho is None
    assert "vanishes" in msg_ortho or "Unresolved anchor" in msg_ortho

    # Anchor containing NaN
    anchor_nan = [float("nan"), 1.0]
    succ_nan, _, msg_nan = OperatorLifts.attempt_reconstruction(
        rho, admitted_mass=mass, orientation_anchor=anchor_nan
    )
    assert succ_nan is False
    assert "finite" in msg_nan

    # Zero scalar anchor
    succ_zero_s, _, msg_zero_s = OperatorLifts.attempt_reconstruction(
        rho, admitted_mass=mass, orientation_anchor=0
    )
    assert succ_zero_s is False
    assert "non-zero" in msg_zero_s

    # Non-orthogonal reference anchor succeeds
    anchor_valid = [2.0, 1.0]
    succ_v, single_v, _ = OperatorLifts.attempt_reconstruction(
        rho, admitted_mass=mass, orientation_anchor=anchor_valid
    )
    assert succ_v is True
    assert np.allclose(single_v, [1.0, 1.0], atol=1e-9)


def test_proved_finite_integer_and_rational_claims():
    """Drive the shipped exact checkers for the mechanized finite claims."""
    embedded = OperatorLifts.linear_embedding([2, -3, 5, 0])
    assert embedded.trace_norm == 10.0
    assert OperatorLifts.integer_trace_norm([2, -3, 5, 0]) == 10
    assert OperatorLifts.integer_trace_norm([6, -9, 15, 0]) == 30

    weights = OperatorLifts.normalized_abs_weights([2, -3, 5, 0])
    assert weights == (Fraction(1, 5), Fraction(3, 10), Fraction(1, 2), Fraction(0, 1))
    assert sum(weights) == 1
    assert OperatorLifts.normalized_abs_weights([6, -9, 15, 0]) == weights
    assert OperatorLifts.normalized_abs_weights([-2, 3, -5, 0]) == weights
    assert OperatorLifts.integer_trace_norm([-2, 3, -5, 0]) == 10

    blocked, missing, _message = OperatorLifts.attempt_reconstruction(
        OperatorLifts.density_lift([2, -3, 5]),
        admitted_mass=None,
    )
    assert blocked is False
    assert missing is None

    cleared = OperatorLifts.cleared_homogeneous_pair(-3, 2, 4)
    assert cleared == (6, 12)
    assert Fraction(*cleared) == Fraction(2, 4)
    assert OperatorLifts.cleared_homogeneous_pair(5, 2, 4) == (10, 20)

    assert OperatorLifts.squared_trace_gap([1, 0], [0, 1]) == (4, 4)
    assert OperatorLifts.squared_trace_gap([3, 4], [4, -3]) == (2500, 2500)

    eps = Fraction(1, 10**9)
    ceiling = Fraction(1)
    current = (Fraction(1), Fraction(1), Fraction(1))
    decreased = (Fraction(1) - 2 * eps, Fraction(1), Fraction(1), Fraction(1))
    increased = (Fraction(1) + Fraction(1, 10**10), Fraction(0), Fraction(0), Fraction(0))
    gamma_up = (Fraction(1), Fraction(1) + Fraction(1, 10**10), Fraction(0), Fraction(0))
    gated = (Fraction(1) - 2 * eps, Fraction(0), Fraction(0), Fraction(2))
    infinite = (Fraction(1) - 2 * eps, Fraction(0), Fraction(0), None)
    assert GuardedDescentEvaluator.exact_admits(current, decreased, ceiling, eps) is True
    assert GuardedDescentEvaluator.exact_admits(current, increased, ceiling, eps) is False
    assert GuardedDescentEvaluator.exact_admits(current, gamma_up, ceiling, eps) is False
    assert GuardedDescentEvaluator.exact_admits(current, gated, ceiling, eps) is False
    assert GuardedDescentEvaluator.exact_admits(current, infinite, ceiling, eps) is False

    feasible = (Fraction(1, 2), Fraction(9), Fraction(9), Fraction(1))
    infeasible = (Fraction(0), Fraction(0), Fraction(0), Fraction(5))
    lower = (Fraction(1, 10), Fraction(9), Fraction(9), Fraction(1))
    higher = (Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1))
    assert GuardedDescentEvaluator.exact_compare(feasible, infeasible, ceiling) == -1
    assert GuardedDescentEvaluator.exact_compare(lower, higher, ceiling) == -1
    assert GuardedDescentEvaluator.exact_compare(higher, lower, ceiling) == 1



```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/lean4/Census.lean`
- sha256: `893c8e2434f55cce06a14d8eb4ce6443b9f97e9129f636f57a7d727e62626757`
- words: 41

```lean
import Lifts

#print axioms trace_norm_eq_mass
#print axioms weight_scale_cross
#print axioms scale_increases_mass
#print axioms mass_neg
#print axioms weight_sign_cross
#print axioms ratio_cross
#print axioms trace_gap_identity
#print axioms guardrail_rejects_before_primary
#print axioms primary_decrease_accepts
#print axioms primary_increase_rejects
#print axioms secondary_increase_rejects
#print axioms feasible_dominates
#print axioms lower_phi_preferred

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/lean4/lakefile.lean`
- sha256: `5e1ba8409f1e1b916c67cc7ffb43ac8ce6c7dbadc5b0581b4e6d092ab0b74e4c`
- words: 22

```lean
import Lake
open Lake DSL

package «operator_lifts» where
  version := v!"0.1.0"

@[default_target]
lean_lib «OperatorLifts» where
  srcDir := "."
  roots := #[`Lifts, `Census]

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/lean4/Lifts.lean.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/lean4/Lifts.lean`
- sha256: `f88694fc02e8592bf0320db84e63176b8ecefbf3eae0cd34c17aeb16004768a0`
- words: 1563

```lean
/- Finite content of the operator-lift identities.

The monograph's Mazur square root, real punctured line, and trace-norm
triangle inequality stay classical. These theorems use integer and rational
arithmetic only.
-/

def nsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + nsum xs

def mass : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + mass xs

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def dotp : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, y :: ys => x * y + dotp xs ys
  | _, _ => 0

def subL : List Int → List Int → List Int
  | [], [] => []
  | x :: xs, y :: ys => (x - y) :: subL xs ys
  | _, _ => []

def addL : List Int → List Int → List Int
  | [], [] => []
  | x :: xs, y :: ys => (x + y) :: addL xs ys
  | _, _ => []

structure Gate where
  phi : Rat
  gamma : Rat
  finiteRatio : Bool
  rcl : Rat
  xi : Rat

def admits (rMax eps : Rat) (cur cand : Gate) : Bool :=
  if cand.finiteRatio = false then
    false
  else if rMax < cand.rcl then
    false
  else if cand.phi < cur.phi - eps then
    true
  else if cur.phi < cand.phi then
    false
  else if cand.gamma < cur.gamma - eps then
    true
  else if cur.gamma < cand.gamma then
    false
  else if cand.xi < cur.xi - eps then
    true
  else
    false

def feasible (rMax : Rat) (g : Gate) : Bool :=
  g.finiteRatio && decide (g.rcl ≤ rMax)

def compareGates (rMax : Rat) (a b : Gate) : Int :=
  if feasible rMax a && !(feasible rMax b) then
    -1
  else if feasible rMax b && !(feasible rMax a) then
    1
  else if !(feasible rMax a) && !(feasible rMax b) then
    0
  else if a.phi < b.phi then
    -1
  else if b.phi < a.phi then
    1
  else if a.gamma < b.gamma then
    -1
  else if b.gamma < a.gamma then
    1
  else if a.xi < b.xi then
    -1
  else if b.xi < a.xi then
    1
  else
    0

theorem mass_eq_nsum (v : List Int) : mass v = nsum (v.map Int.natAbs) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp [mass, nsum, ih]

theorem trace_norm_eq_mass (v : List Int) : mass v = nsum (v.map Int.natAbs) :=
  mass_eq_nsum v

theorem natAbs_neg (x : Int) : (-x).natAbs = x.natAbs := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : -Int.ofNat (n + 1) = Int.negSucc n := by simp [Int.negSucc_eq]
      rw [h]
      rfl
  | negSucc n =>
    rfl

theorem mass_neg (v : List Int) : mass (v.map Neg.neg) = mass v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp [mass]
    exact ih

theorem weight_sign_cross (x : Int) (v : List Int) :
    (-x).natAbs * mass v = x.natAbs * mass (v.map Neg.neg) := by
  rw [mass_neg, natAbs_neg]

theorem mass_scale_int (c : Int) (v : List Int) :
    mass (v.map fun x => c * x) = c.natAbs * mass v := by
  induction v with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [List.map_cons, mass]
    rw [Int.natAbs_mul, ih, Nat.mul_add]

theorem weight_scale_cross (c x : Int) (v : List Int) :
    (c * x).natAbs * mass v = x.natAbs * mass (v.map fun y => c * y) := by
  rw [Int.natAbs_mul, mass_scale_int]
  calc
    c.natAbs * x.natAbs * mass v = c.natAbs * (x.natAbs * mass v) := by rw [Nat.mul_assoc]
    _ = x.natAbs * (c.natAbs * mass v) := by rw [Nat.mul_left_comm]

theorem scale_increases_mass (c : Int) (v : List Int)
    (hc : 1 < c.natAbs) (hv : 0 < mass v) :
    mass v < mass (v.map fun x => c * x) := by
  rw [mass_scale_int]
  have hsplit : c.natAbs = (c.natAbs - 1) + 1 := by omega
  rw [hsplit, Nat.add_mul, Nat.one_mul]
  have hrest : 0 < (c.natAbs - 1) * mass v := by
    have hpos : 0 < c.natAbs - 1 := by omega
    exact Nat.mul_pos hpos hv
  omega

theorem ratio_cross (c : Int) (n d : Nat) :
    (c.natAbs * n) * d = n * (c.natAbs * d) := by
  calc
    (c.natAbs * n) * d = c.natAbs * (n * d) := by rw [Nat.mul_assoc]
    _ = n * (c.natAbs * d) := by rw [Nat.mul_left_comm]

theorem sq_sub (x y : Int) :
    (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
  grind

theorem sq_add (x y : Int) :
    (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
  grind

theorem sumSq_sub (xs ys : List Int) (hlen : xs.length = ys.length) :
    sumSq (subL xs ys) = sumSq xs + sumSq ys - 2 * dotp xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [subL, sumSq, dotp]
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih' := ih ys hlen
      simp only [subL, sumSq, dotp]
      rw [sq_sub, ih']
      omega

theorem sumSq_add (xs ys : List Int) (hlen : xs.length = ys.length) :
    sumSq (addL xs ys) = sumSq xs + sumSq ys + 2 * dotp xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [addL, sumSq, dotp]
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih' := ih ys hlen
      simp only [addL, sumSq, dotp]
      rw [sq_add, ih']
      omega

theorem diff_of_squares (s d : Int) :
    (s - 2 * d) * (s + 2 * d) = s * s - 4 * (d * d) := by
  grind

theorem equal_norm_square (a : Int) :
    (a + a) * (a + a) = 4 * (a * a) := by
  grind

theorem trace_gap_identity (xs ys : List Int) (hlen : xs.length = ys.length)
    (hq : sumSq xs = sumSq ys) :
    sumSq (subL xs ys) * sumSq (addL xs ys)
      = 4 * (sumSq xs * sumSq ys - dotp xs ys * dotp xs ys) := by
  rw [sumSq_sub xs ys hlen, sumSq_add xs ys hlen]
  have hprod := diff_of_squares (sumSq xs + sumSq ys) (dotp xs ys)
  rw [hprod, hq]
  have hsq := equal_norm_square (sumSq ys)
  rw [hsq]
  grind

theorem not_lt_of_gt (a b e : Rat) (he : 0 ≤ e) (h : a < b) : ¬ b < a - e := by
  grind

theorem guardrail_rejects_before_primary
    (rMax eps : Rat) (cur cand : Gate)
    (_hdown : cand.phi < cur.phi - eps)
    (hbad : cand.finiteRatio = false ∨ rMax < cand.rcl) :
    admits rMax eps cur cand = false := by
  cases hbad with
  | inl hf => simp [admits, hf]
  | inr hgate =>
    cases hfin : cand.finiteRatio with
    | false => simp [admits, hfin]
    | true => simp [admits, hfin, hgate]

theorem primary_decrease_accepts
    (rMax eps : Rat) (cur cand : Gate)
    (hf : cand.finiteRatio = true) (hgate : ¬ rMax < cand.rcl)
    (hdown : cand.phi < cur.phi - eps) :
    admits rMax eps cur cand = true := by
  simp [admits, hf, hgate, hdown]

theorem primary_increase_rejects
    (rMax eps : Rat) (cur cand : Gate)
    (hf : cand.finiteRatio = true) (hgate : cand.rcl ≤ rMax)
    (heps : 0 ≤ eps) (hphi : cur.phi < cand.phi) :
    admits rMax eps cur cand = false := by
  have hnotGate : ¬ rMax < cand.rcl := by grind
  have hnotDown : ¬ cand.phi < cur.phi - eps := not_lt_of_gt cur.phi cand.phi eps heps hphi
  simp [admits, hf, hnotGate, hnotDown, hphi]

theorem secondary_increase_rejects
    (rMax eps : Rat) (cur cand : Gate)
    (hf : cand.finiteRatio = true) (hgate : ¬ rMax < cand.rcl)
    (heps : 0 ≤ eps)
    (hlo : cur.phi - eps ≤ cand.phi) (hhi : cand.phi ≤ cur.phi)
    (hgamma : cur.gamma < cand.gamma) :
    admits rMax eps cur cand = false := by
  have hnotDown : ¬ cand.phi < cur.phi - eps := by grind
  have hnotInc : ¬ cur.phi < cand.phi := by grind
  have hnotGamma : ¬ cand.gamma < cur.gamma - eps := not_lt_of_gt cur.gamma cand.gamma eps heps hgamma
  simp [admits, hf, hgate, hnotDown, hnotInc, hnotGamma, hgamma]

theorem feasible_dominates (rMax : Rat) (a b : Gate)
    (ha : feasible rMax a = true) (hb : feasible rMax b = false) :
    compareGates rMax a b = -1 := by
  simp [compareGates, ha, hb]

theorem lower_phi_preferred (rMax : Rat) (a b : Gate)
    (ha : feasible rMax a = true) (hb : feasible rMax b = true)
    (hphi : a.phi < b.phi) :
    compareGates rMax a b = -1 := by
  simp [compareGates, ha, hb, hphi]

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/scripts/paper_spine.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/scripts/paper_spine.py`
- sha256: `5eebbc193620dd50f59d685d6d1643170387b65f847793e284fe279f926a617e`
- words: 1969

```python
#!/usr/bin/env python3
"""Canonical equation spine and source-bound document build (stdlib + Pandoc/XeLaTeX).

Syntax custody is not a proof. This module never assigns mathematical truth.
Copied unchanged into standalone paper packages; the application imports this source.
"""
from __future__ import annotations

import argparse
import copy
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import uuid
import xml.etree.ElementTree as ET

READER = "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables"
TEXT_READER = "markdown+tex_math_dollars-tex_math_single_backslash+raw_tex+pipe_tables"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def normalized(latex: str) -> str:
    # Preserve signs, command names, grouping, order, and whitespace within text.
    # Only line endings and outer whitespace are ignored; no algebraic equivalence.
    return latex.replace("\r\n", "\n").strip()


def run(args: list[str], data: str | None = None, cwd: Path | None = None,
        env: dict | None = None) -> str:
    result = subprocess.run(args, input=data, text=True, encoding="utf-8",
                            capture_output=True, cwd=cwd, env=env, timeout=180)
    if result.returncode:
        raise ValueError(f"{args[0]} failed: {(result.stdout + result.stderr)[-5000:]}")
    return result.stdout


def parse(text: str, fmt: str = READER) -> dict:
    return json.loads(run(["pandoc", "--sandbox", "-f", fmt, "-t", "json"], text))


def nodes(value, path: str = ""):
    if isinstance(value, dict):
        if "t" in value:
            yield path, value
        for key, item in value.items():
            yield from nodes(item, path + "/" + key)
    elif isinstance(value, list):
        for index, item in enumerate(value):
            yield from nodes(item, path + "/" + str(index))


def formulas(ast: dict) -> list[tuple[str, dict]]:
    return [(path, node) for path, node in nodes(ast) if node["t"] == "Math"]


def manuscript(root: Path) -> Path:
    candidates = [p for p in root.glob("*.md") if p.name.lower() not in
                  {"readme.md", "review_scope.md"} and not p.name.endswith(
                      ("_change_log.md", "_claim_ledger.md", "_math_spine.md"))]
    if len(candidates) != 1:
        raise ValueError(f"Expected one manuscript, found {[p.name for p in candidates]}")
    return candidates[0]


def header_body(text: str) -> tuple[list[str], str]:
    lines = text.splitlines()
    rows = []
    while lines and (match := re.fullmatch(r'<div align="center">(.+)</div>', lines[0])):
        rows.append(match[1]); lines.pop(0)
    body = "\n".join(lines).lstrip()
    if len(rows) not in (4, 5) or not rows[0].startswith("# ") or not body.startswith("## Abstract\n"):
        raise ValueError("Expected canonical centered header followed by Abstract")
    dt.date.fromisoformat(rows[-2])
    if not re.fullmatch(r"Version \d+\.\d+\.\d+", rows[-1]):
        raise ValueError("Invalid edition version")
    return rows, body


def spine_paths(md: Path) -> tuple[Path, Path]:
    # Keep companion filenames within the publication kit's Windows path budget.
    stem = md.stem.removesuffix("_monograph")
    return md.with_name(stem + "_math_spine.md"), md.with_name(stem + "_math_spine.json")


def read_spine(path: Path) -> dict[str, dict[str, str]]:
    text = path.read_text(encoding="utf-8")
    result = {}
    for match in re.finditer(r"(?ms)^## (E\d+) \{#([0-9a-f-]{36})\}\n(.*?)(?=^## |\Z)", text):
        key, identity, section = match.groups()
        uuid.UUID(identity)
        math = formulas(parse(section))
        if len(math) != 1 or key in result:
            raise ValueError(f"Each spine entry needs one formula and a unique key: {key}")
        result[key] = {"equation_id": identity, "latex": normalized(math[0][1]["c"][1])}
    if not result:
        raise ValueError("Empty or malformed math spine")
    return result


def initialize(root: Path) -> dict:
    md = manuscript(root); spine, registry = spine_paths(md)
    if spine.exists() or registry.exists():
        raise ValueError("Spine already exists; edit its equations explicitly, then use sync")
    rows, body = header_body(md.read_text(encoding="utf-8"))
    paper_id = str(uuid.uuid4())
    entries = {}; occurrences = []
    for path, node in formulas(parse(body)):
        latex = normalized(node["c"][1])
        if latex not in entries:
            key = f"E{len(entries)+1:04d}"
            entries[latex] = (key, str(uuid.uuid5(uuid.UUID(paper_id), key)))
        key, identity = entries[latex]
        occurrences.append({"ast_path": path, "equation_key": key, "math_type": node["c"][0]["t"]})
    intro = ("# Canonical math spine\n\n" + rows[0][2:] + "\n\n"
             "Each entry is an expression, not a standalone truth assertion. Domains, assumptions, "
             "and quantified statements belong to its linked manuscript context and claim ledger. "
             "The build requires every occurrence to agree with this spine before conversion. "
             "Equation IDs persist when an entry is edited; content hashes and edition bindings change.\n\n"
             "Formalization status: not inferred from LaTeX. Existing Lean results cover only the "
             "statements identified in the manuscript and claim ledger. No generated proof is asserted.\n\n")
    for latex, (key, identity) in entries.items():
        intro += f"## {key} {{#{identity}}}\n\n$$\n{latex}\n$$\n\n"
    spine.write_text(intro, encoding="utf-8", newline="\n")
    data = {"schema": "omega.math-spine.v1", "paper_id": paper_id,
            "manuscript": md.name, "occurrences": occurrences,
            "truth_status": "not_assessed_by_conversion"}
    registry.write_bytes(canonical(data) + b"\n")
    return check(root)


def check(root: Path) -> dict:
    md = manuscript(root); spine, registry = spine_paths(md)
    rows, body = header_body(md.read_text(encoding="utf-8"))
    ast = parse(body); math = formulas(ast)
    record = json.loads(registry.read_text(encoding="utf-8")); entries = read_spine(spine)
    if record["schema"] != "omega.math-spine.v1" or record["manuscript"] != md.name:
        raise ValueError("Spine schema or manuscript binding mismatch")
    uuid.UUID(record["paper_id"])
    ids = [entry["equation_id"] for entry in entries.values()]
    if len(ids) != len(set(ids)):
        raise ValueError("Duplicate equation UUID")
    if len(math) != len(record["occurrences"]):
        raise ValueError("Formula occurrence count changed; reconcile the spine and use sync")
    checked = []
    for (path, node), occurrence in zip(math, record["occurrences"], strict=True):
        entry = entries[occurrence["equation_key"]]
        if normalized(node["c"][1]) != entry["latex"] or node["c"][0]["t"] != occurrence["math_type"]:
            raise ValueError(f"SPINE_DRIFT at {path}: {occurrence['equation_key']}")
        checked.append({**occurrence, "ast_path": path, **entry,
                        "expression_sha256": digest(entry["latex"].encode())})
    opaque = [path for path, node in nodes(ast) if node["t"] in {"RawBlock", "RawInline"}]
    if opaque:
        raise ValueError(f"Opaque raw content requires explicit review before a spine build: {opaque}")
    return {"paper_id": record["paper_id"], "header": rows, "ast": ast,
            "equations": entries, "occurrences": checked,
            "manuscript_sha256": digest(md.read_bytes()), "spine_sha256": digest(spine.read_bytes())}


def synchronize(root: Path) -> dict:
    """Rebind occurrences after explicit source/spine edits; never import new math silently."""
    md = manuscript(root); spine, registry = spine_paths(md)
    entries = read_spine(spine)
    reverse = {}
    for key, entry in entries.items():
        if entry["latex"] in reverse:
            raise ValueError("Ambiguous identical spine entries; retain one expression identity")
        reverse[entry["latex"]] = key
    _, body = header_body(md.read_text(encoding="utf-8"))
    occurrences = []
    for path, node in formulas(parse(body)):
        latex = normalized(node["c"][1])
        if latex not in reverse:
            raise ValueError(f"Unregistered equation at {path}; add an explicit spine entry first")
        occurrences.append({"ast_path": path, "equation_key": reverse[latex], "math_type": node["c"][0]["t"]})
    record = json.loads(registry.read_text(encoding="utf-8")); record["occurrences"] = occurrences
    registry.write_bytes(canonical(record) + b"\n")
    return check(root)


def compare_math(expected: dict, actual: dict) -> None:
    left = [(n["c"][0]["t"], normalized(n["c"][1])) for _, n in formulas(expected)]
    right = [(n["c"][0]["t"], normalized(n["c"][1])) for _, n in formulas(actual)]
    if left != right:
        bad = next((i for i, pair in enumerate(zip(left, right)) if pair[0] != pair[1]), min(len(left), len(right)))
        raise ValueError(f"FORMAT_MATH_DRIFT at occurrence {bad+1}; counts {len(left)} / {len(right)}")


def build(root: Path) -> dict:
    verified = check(root); md = manuscript(root); ast = verified["ast"]
    rows = verified["header"]
    title = run(["pandoc", "-f", "markdown", "-t", "latex"], rows[0][2:]).strip()
    header = "\\begin{center}\n{\\LARGE\\bfseries " + title + "\\par}\n"
    for row in rows[1:]:
        header += run(["pandoc", "-f", "markdown", "-t", "latex"], row).strip() + "\\par\n"
    header += "\\end{center}\n"
    rendered = copy.deepcopy(ast)
    # PDF named destinations identify occurrences without adding mathematical tokens.
    # A destination locates a rendering; it does not prove its symbolic equivalence.
    for index, ((_, node), occurrence) in enumerate(zip(formulas(rendered), verified["occurrences"], strict=True), 1):
        original = copy.deepcopy(node)
        marker = f"math-{occurrence['equation_key']}-{index:04d}"
        node.clear(); node.update({"t": "Span", "c": [[marker, [], []], [original]]})
    rendered["blocks"].insert(0, {"t": "RawBlock", "c": ["latex", header]})
    tex = run(["pandoc", "-f", "json", "-t", "latex", "-s", "--wrap=none",
               "--top-level-division=section", "-V", "geometry:margin=1in", "-V", "fontsize=10pt",
               "--include-in-header", str(root / "scripts/obstruction-preamble.tex")], json.dumps(rendered))
    tex = re.sub(r"\\phantomsection\\label\{(math-E[0-9]+-[0-9]+)\}",
                 lambda m: r"\hypertarget{" + m[1] + "}{}", tex)
    tex = f"% manuscript-sha256: {verified['manuscript_sha256']}\n% spine-sha256: {verified['spine_sha256']}\n" + tex
    compare_math(ast, parse(tex, "latex"))
    # UTF-8 text retains Markdown math delimiters and code fences. Removing
    # inline-code markers would turn literal examples such as `$x$` into math.
    plain = "\n".join([rows[0][2:], *rows[1:]]) + "\n\n" + run(
        ["pandoc", "-f", "json", "-t", "markdown+tex_math_dollars", "--wrap=none"], json.dumps(ast))
    plain_math = parse(plain, TEXT_READER)
    compare_math(ast, plain_math)
    env = dict(os.environ)
    epoch = int(dt.datetime.combine(dt.date.fromisoformat(rows[-2]), dt.time(), dt.timezone.utc).timestamp())
    env.update(SOURCE_DATE_EPOCH=str(epoch), FORCE_SOURCE_DATE="1")
    with tempfile.TemporaryDirectory(prefix="paper-spine-") as directory:
        temp = Path(directory); source = temp / md.with_suffix(".tex").name
        source.write_text(tex, encoding="utf-8", newline="\n")
        for _ in range(3):
            run(["xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", source.name], cwd=temp, env=env)
        log = source.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
        failures = [line for line in log.splitlines() if "Missing character" in line or "Overfull \\hbox" in line]
        if failures:
            raise ValueError("RENDER_FAILURE: " + "\n".join(failures))
        pdf_data = source.with_suffix(".pdf").read_bytes()
        pdf_text = run(["pdftotext", "-layout", str(source.with_suffix(".pdf")), "-"])
    locations = []
    try:
        import fitz
    except ImportError:
        destination_status = "unresolved_missing_pymupdf"
    else:
        with fitz.open(stream=pdf_data, filetype="pdf") as document:
            destinations = document.resolve_names()
            for index, occurrence in enumerate(verified["occurrences"], 1):
                marker = f"math-{occurrence['equation_key']}-{index:04d}"
                destination = destinations.get(marker)
                if destination is None:
                    raise ValueError(f"Missing PDF equation destination: {marker}")
                locations.append({"equation_id": occurrence["equation_id"], "equation_key": occurrence["equation_key"],
                                  "occurrence": index, "marker": marker, "destination": destination,
                                  "expression_sha256": occurrence["expression_sha256"]})
        destination_status = "all_occurrences_located"
    # Promote only after all checks and compilation complete.
    md.with_suffix(".tex").write_text(tex, encoding="utf-8", newline="\n")
    md.with_suffix(".txt").write_text(plain, encoding="utf-8", newline="\n")
    md.with_suffix(".pdf").write_bytes(pdf_data)
    docs = root / "docs"; docs.mkdir(exist_ok=True)
    (docs / "rendered_text.txt").write_text(pdf_text, encoding="utf-8", newline="\n")
    (docs / "equation_locations.json").write_bytes(canonical({"pdf_sha256": digest(pdf_data),
        "status": destination_status, "locations": locations,
        "scope": "Destination points only; not glyph recognition or truth verification."})+b"\n")
    receipt = {"schema": "omega.render.v1", "paper_id": verified["paper_id"],
               "source_date_epoch": epoch, "manuscript_sha256": verified["manuscript_sha256"],
               "spine_sha256": verified["spine_sha256"],
               "registry_sha256": digest(spine_paths(md)[1].read_bytes()),
               "preamble_sha256": digest((root / "scripts/obstruction-preamble.tex").read_bytes()),
               "artifacts": {p.name: digest(p.read_bytes()) for p in
                             [md, md.with_suffix('.tex'), md.with_suffix('.txt'), md.with_suffix('.pdf')]},
               "formula_occurrences": len(verified["occurrences"]),
               "md_tex_math": "ordered_structural_match", "md_txt_math": "ordered_structural_match",
               "pdf": "fresh_compilation_bound_to_bytes", "pdf_symbolic_equivalence": "not_established",
               "mathematical_truth": "not_assessed", "missing_glyphs": 0, "overfull_hboxes": 0,
               "pandoc": run(["pandoc", "--version"]).splitlines()[0],
               "xelatex": run(["xelatex", "--version"]).splitlines()[0],
               "builder_sha256": digest(Path(__file__).read_bytes())}
    (docs / "render_receipt.json").write_bytes(canonical(receipt)+b"\n")
    return receipt


def verify_render(root: Path) -> dict:
    """Fail on any post-build source or artifact mutation; no automatic re-sealing."""
    md = manuscript(root); spine, registry = spine_paths(md)
    receipt = json.loads((root / "docs/render_receipt.json").read_text(encoding="utf-8"))
    for artifact in [md, md.with_suffix(".tex"), md.with_suffix(".txt"), md.with_suffix(".pdf")]:
        if digest(artifact.read_bytes()) != receipt["artifacts"][artifact.name]:
            raise ValueError(f"RENDER_BINDING_DRIFT: {artifact.name}")
    if digest(spine.read_bytes()) != receipt["spine_sha256"]:
        raise ValueError("RENDER_BINDING_DRIFT: canonical spine")
    for name, path in [("registry", registry), ("preamble", root / "scripts/obstruction-preamble.tex"),
                       ("builder", Path(__file__))]:
        if digest(path.read_bytes()) != receipt[name + "_sha256"]:
            raise ValueError(f"RENDER_BINDING_DRIFT: {name}")
    checked = check(root)
    if receipt["paper_id"] != checked["paper_id"]:
        raise ValueError("RENDER_BINDING_DRIFT: paper identity")
    compare_math(checked["ast"], parse(md.with_suffix(".tex").read_text(encoding="utf-8"), "latex"))
    compare_math(checked["ast"], parse(md.with_suffix(".txt").read_text(encoding="utf-8"), TEXT_READER))
    return {"paper_id": checked["paper_id"], "status": "PASS", "truth_status": "not_assessed"}


def inventory(root: Path) -> dict:
    verified = check(root); md = manuscript(root); paper_id = verified["paper_id"]
    edition_id = str(uuid.uuid5(uuid.UUID(paper_id), verified["manuscript_sha256"]))
    elements = []
    for path, node in nodes(verified["ast"]):
        content_hash = digest(canonical(node))
        elements.append({"occurrence_id": str(uuid.uuid5(uuid.UUID(edition_id), path)),
                         "kind": node["t"], "ast_path": path, "content_sha256": content_hash,
                         "content": node, "review_status": "unreviewed"})
    lines = []; offset = 0
    for number, line in enumerate(md.read_bytes().splitlines(keepends=True), 1):
        lines.append({"line": number, "start_byte": offset, "end_byte": offset+len(line),
                      "sha256": digest(line)}); offset += len(line)
    headings = []
    contextual = []
    for index, block in enumerate(verified["ast"]["blocks"]):
        if block["t"] == "Header":
            level = block["c"][0]
            title = " ".join(n["c"] for _, n in nodes(block) if n["t"] == "Str")
            headings = [h for h in headings if h["level"] < level] + [{"level": level, "title": title}]
        for occurrence in verified["occurrences"]:
            if occurrence["ast_path"].startswith(f"/blocks/{index}/"):
                contextual.append({**occurrence,
                                   "occurrence_id": str(uuid.uuid5(uuid.UUID(edition_id), occurrence["ast_path"])),
                                   "section_context": list(headings),
                                   "semantic_claim_binding": "requires_review"})
    result = {"schema": "omega.paper-inventory.v1", "paper_id": paper_id, "edition_id": edition_id,
              "manuscript_sha256": verified["manuscript_sha256"], "spine_sha256": verified["spine_sha256"],
              "elements": elements, "source_lines": lines, "equations": contextual,
              "scope": "All Pandoc AST nodes and source bytes; semantic claim completeness is unverified.",
              "correctness_percentage": None}
    return result


def ingest(source: Path, paper_id: str) -> dict:
    """Inventory untrusted external bytes without executing document content."""
    identity = uuid.UUID(paper_id)
    raw = source.read_bytes(); sha = digest(raw)
    suffix = source.suffix.lower()
    artifact_id = str(uuid.uuid5(identity, suffix + ":" + sha))
    elements = []; limitations = []
    if suffix == ".pdf":
        xml = run(["pdftotext", "-bbox-layout", str(source.resolve()), "-"])
        document = ET.fromstring(xml)
        pages = [node for node in document.iter() if node.tag.endswith("}page")]
        for number, page in enumerate(pages, 1):
            words = [{"text": word.text or "", "bbox": dict(word.attrib)}
                     for word in page.iter() if word.tag.endswith("}word")]
            elements.append({"kind": "pdf_page", "page": number, "geometry": dict(page.attrib),
                             "words": words, "content_sha256": digest(canonical(words))})
        limitations = ["PDF word extraction is not symbolic equation recognition or OCR.",
                       "Images, diagrams, reading order, and mathematical semantics require further review."]
    elif suffix in {".md", ".tex", ".txt"}:
        text = raw.decode("utf-8")
        ast = parse(text, "latex" if suffix == ".tex" else TEXT_READER if suffix == ".txt" else READER)
        elements = [{"kind": node["t"], "ast_path": path, "content": node,
                     "content_sha256": digest(canonical(node))} for path, node in nodes(ast)]
        limitations = ["AST coverage does not establish complete semantic claim extraction."]
        if suffix == ".txt":
            limitations.append("Plain text is interpreted using Markdown math delimiters; other notation remains prose.")
        if any(e["kind"] in {"RawInline", "RawBlock", "Image"} for e in elements):
            limitations.append("Raw markup and images are inventoried but their mathematical content is unresolved.")
    else:
        raise ValueError("Supported inputs: UTF-8 .md/.tex/.txt and .pdf")
    for index, element in enumerate(elements):
        element["occurrence_id"] = str(uuid.uuid5(uuid.UUID(artifact_id), str(index)))
        element["review_status"] = "unreviewed"
    return {"schema": "omega.paper-import.v1", "paper_id": str(identity), "artifact_id": artifact_id,
            "format": suffix[1:], "artifact_sha256": sha, "source_name": source.name,
            "source_size_bytes": len(raw), "elements": elements, "limitations": limitations,
            "correctness_percentage": None, "truth_status": "not_assessed"}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["init", "sync", "check", "build", "verify", "inventory", "ingest"])
    parser.add_argument("--paper-path", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--paper-id", help="Persistent UUID shared by all formats of an imported paper")
    args = parser.parse_args(argv)
    try:
        if args.command == "ingest":
            if args.source is None or args.paper_id is None:
                raise ValueError("ingest requires --source and --paper-id")
            result = ingest(args.source, args.paper_id)
        else:
            result = {"init": initialize, "sync": synchronize, "check": check,
                      "build": build, "verify": verify_render, "inventory": inventory}[args.command](args.paper_path.resolve())
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_bytes(canonical(result)+b"\n")
        print(json.dumps({"status": "PASS", "operation": args.command,
                          "paper_id": result.get("paper_id"), "truth_status": "not_assessed"}))
        return 0
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        print(json.dumps({"status": "FAIL", "operation": args.command, "reason": str(error)}))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/tools/rebuild_release.py.md`

- original: `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/tools/rebuild_release.py`
- sha256: `564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771`
- words: 1249
- also_byte_identical:
  - `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/tools/rebuild_release.py`
  - `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/tools/rebuild_release.py`
  - `atlas/archive/070_pea/180_the_anomalon_boundary/tools/rebuild_release.py`
  - `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/tools/rebuild_release.py`
  - `atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/tools/rebuild_release.py`

```python
#!/usr/bin/env python3
"""Refresh and verify a paper package's pinned deterministic release archive.

The existing MANIFEST.sha256 defines the release file set. This tool updates
hashes for that set, writes SHA256SUMS, and rebuilds the package's single ZIP.
An explicit ``--include`` extends that set with a package-relative file. A hash
match certifies byte identity only; it does not promote any claim.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import io
import json
import re
import stat
import sys
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

LINE = re.compile(r"^([0-9a-f]{64})  (.+)$")
ZIP_DATE = (*datetime.date.today().timetuple()[:3], 12, 0, 0)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        attributes = path.lstat()
    except FileNotFoundError:
        return False
    return path.is_symlink() or bool(
        getattr(attributes, "st_file_attributes", 0) & 0x400
    )


def _regular_control(path: Path) -> None:
    attributes = path.lstat()
    if not stat.S_ISREG(attributes.st_mode) or _is_reparse(path):
        raise ValueError(f"non-regular release control: {path.name}")


def safe_file(package: Path, relative: str) -> Path:
    pure = PurePosixPath(relative)
    if pure.is_absolute() or not pure.parts or any(part in {"", ".", ".."} for part in pure.parts):
        raise ValueError(f"unsafe manifest path: {relative}")
    path = package.joinpath(*pure.parts)
    try:
        path.resolve(strict=False).relative_to(package.resolve())
    except ValueError as error:
        raise ValueError(f"escaping manifest path: {relative}") from error
    cursor = package
    for part in pure.parts:
        cursor /= part
        if _is_reparse(cursor):
            raise ValueError(f"reparse point in manifest path: {relative}")
    if path.suffix.lower() == ".zip":
        raise ValueError(f"unsupported manifest path: {relative}")
    return path


def read_manifest(path: Path, package: Path) -> list[tuple[str, str]]:
    _regular_control(path)
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not raw or raw.startswith("#"):
            continue
        match = LINE.fullmatch(raw)
        if match is None:
            raise ValueError(f"malformed {path.name} line {lineno}")
        digest, relative = match.groups()
        folded = relative.casefold()
        if folded in seen:
            raise ValueError(f"duplicate {path.name} path: {relative}")
        seen.add(folded)
        safe_file(package, relative)
        entries.append((relative, digest))
    if not entries:
        raise ValueError(f"empty manifest: {path}")
    return entries


def render(entries: list[tuple[str, str]]) -> bytes:
    return ("\n".join(f"{digest}  {relative}" for relative, digest in entries) + "\n").encode()


def current_entries(
    package: Path, includes: tuple[str, ...] = ()
) -> list[tuple[str, str]]:
    paths: list[str] = []
    sys_path = package / "code" / "deposit_paths.py"
    if sys_path.is_file():
        import importlib.util
        spec = importlib.util.spec_from_file_location("deposit_paths", sys_path)
        if spec and spec.loader:
            dp = importlib.util.module_from_spec(spec)
            sys.modules["deposit_paths"] = dp
            spec.loader.exec_module(dp)
            excluded_dirs = {
                ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
                ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
                "dist", "build", "htmlcov", "dev_rips", "rt", "target", "b", "scratch",
                "_support", "evidence", "reconstruction_v1",
            }
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp", ".log"}
            paths = [p.relative_to(package).as_posix() for p in dp.walk_files(package, excluded_dirs, excluded_names, excluded_suffixes)]
    elif (package / "MANIFEST.sha256").is_file():
        paths = [relative for relative, _ in read_manifest(package / "MANIFEST.sha256", package)]

    folded = {relative.casefold(): relative for relative in paths}
    for relative in includes:
        safe_file(package, relative)
        prior = folded.get(relative.casefold())
        if prior is not None and prior != relative:
            raise ValueError(f"case-folded include collision: {relative} and {prior}")
        if prior is None:
            paths.append(relative)
            folded[relative.casefold()] = relative
    paths.sort()
    refreshed: list[tuple[str, str]] = []
    for relative in paths:
        path = safe_file(package, relative)
        if not path.is_file():
            raise ValueError(f"missing release file: {relative}")
        refreshed.append((relative, sha256_file(path)))
    return refreshed


def archive_path(package: Path) -> Path:
    archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(archives) == 1 and not archives[0].is_symlink():
        return archives[0]
    if archives:
        raise ValueError(f"expected one regular release ZIP, found {[p.name for p in archives]}")
    return package / f"{package.name}_{datetime.date.today().isoformat()}.zip"


def dated_archive_path(package: Path) -> Path:
    metadata_path = package / "zenodo_metadata.json"
    if metadata_path.is_file():
        try:
            metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
            pub_date = metadata.get("publication_date")
            if pub_date:
                return package / f"{package.name}_{pub_date}.zip"
        except (ValueError, OSError):
            pass
    return package / f"{package.name}_{datetime.date.today().isoformat()}.zip"


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    match = re.fullmatch(rf"{re.escape(package.name)}_(\d{{4}}-\d{{2}}-\d{{2}})\.zip", archive.name)
    if match is None:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(match.group(1))
    return (day.year, day.month, day.day, 12, 0, 0)


def refresh(package: Path, includes: tuple[str, ...] = ()) -> None:
    old_archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(old_archives) > 1 or any(p.is_symlink() for p in old_archives):
        raise ValueError("expected at most one regular release ZIP before refresh")
    for old in old_archives:
        zip_date_from_name(package, old)
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    for control in (manifest, sums):
        if control.exists() or _is_reparse(control):
            _regular_control(control)
    entries = current_entries(package, includes)
    manifest.write_bytes(render(entries))
    sums_entries = entries + [(manifest.name, sha256_file(manifest))]
    sums_entries.sort(key=lambda item: item[0])
    sums.write_bytes(render(sums_entries))
    archive_entries = list(sums_entries)
    archive_entries.append((sums.name, sha256_file(sums)))
    archive_entries.sort(key=lambda item: item[0])
    target_archive = dated_archive_path(package)
    zip_date = zip_date_from_name(package, target_archive)
    build_archive(package, target_archive, archive_entries, zip_date)
    for old in old_archives:
        if old != target_archive:
            old.unlink()


def build_archive(
    package: Path,
    archive_path_: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int] | None = None,
) -> None:
    if zip_date is None:
        zip_date = zip_date_from_name(package, archive_path_)
    with tempfile.NamedTemporaryFile(
        prefix=f".{archive_path_.stem}-", suffix=".zip", dir=package, delete=False
    ) as handle:
        temporary = Path(handle.name)
    try:
        with zipfile.ZipFile(
            temporary, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
        ) as archive:
            _write_archive_entries(archive, package, entries, zip_date)
        temporary.replace(archive_path_)
    finally:
        temporary.unlink(missing_ok=True)


def _write_archive_entries(
    archive: zipfile.ZipFile,
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> None:
    for relative, expected in sorted(entries):
        path = safe_file(package, relative)
        data = path.read_bytes()
        if sha256_bytes(data) != expected:
            raise ValueError(f"hash changed while building archive: {relative}")
        info = zipfile.ZipInfo(f"{package.name}/{relative}", date_time=zip_date)
        info.create_system = 3
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compresslevel=9)


def _canonical_archive_bytes(
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> bytes:
    output = io.BytesIO()
    with zipfile.ZipFile(
        output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        _write_archive_entries(archive, package, entries, zip_date)
    return output.getvalue()


def validate(package: Path) -> list[str]:
    errors: list[str] = []
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    try:
        manifest_entries = read_manifest(manifest, package)
        sums_entries = read_manifest(sums, package)
    except (OSError, UnicodeError, ValueError) as error:
        return [str(error)]

    expected_sums = {relative: digest for relative, digest in manifest_entries}
    expected_sums[manifest.name] = sha256_file(manifest)
    if dict(sums_entries) != dict(sorted(expected_sums.items())):
        errors.append("SHA256SUMS does not equal MANIFEST.sha256 plus its digest")
    for relative, digest in sums_entries:
        path = safe_file(package, relative)
        if not path.is_file():
            errors.append(f"missing release file: {relative}")
        elif sha256_file(path) != digest:
            errors.append(f"local hash mismatch: {relative}")

    try:
        archive_path_ = archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        expected_zip_date = zip_date_from_name(package, archive_path_)
        release_day = datetime.date(*expected_zip_date[:3]).isoformat()
        metadata_path = package / "zenodo_metadata.json"
        if metadata_path.is_file():
            metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
            if metadata.get("publication_date") != release_day:
                errors.append("metadata publication_date differs from release ZIP date")
        cff_path = package / "CITATION.cff"
        if cff_path.is_file():
            match = re.search(r"(?m)^date-released:\s*(\d{4}-\d{2}-\d{2})\s*$", cff_path.read_text(encoding="utf-8"))
            if match is not None and match.group(1) != release_day:
                errors.append("CITATION.cff date-released differs from release ZIP date")
        with zipfile.ZipFile(archive_path_) as archive:
            infos = archive.infolist()
            names = [info.filename for info in infos]
            archive_entries = list(sums_entries)
            if any(info.filename.endswith("/SHA256SUMS") for info in infos):
                archive_entries.append(("SHA256SUMS", sha256_file(sums)))
                archive_entries.sort(key=lambda item: item[0])
            expected_names = [
                f"{package.name}/{relative}" for relative, _ in sorted(archive_entries)
            ]
            if names != expected_names:
                errors.append("ZIP membership or ordering differs from SHA256SUMS")
            if len({name.casefold() for name in names}) != len(names):
                errors.append("ZIP contains duplicate case-folded members")
            for info, (relative, digest) in zip(infos, sorted(archive_entries)):
                pure = PurePosixPath(info.filename)
                if pure.is_absolute() or ".." in pure.parts:
                    errors.append(f"unsafe ZIP member: {info.filename}")
                if info.date_time != expected_zip_date:
                    errors.append(f"noncanonical ZIP timestamp: {info.filename}")
                if sha256_bytes(archive.read(info)) != digest:
                    errors.append(f"ZIP member hash mismatch: {relative}")
        if archive_path_.read_bytes() != _canonical_archive_bytes(
            package, archive_entries, expected_zip_date
        ):
            errors.append("ZIP envelope differs from canonical deterministic build")
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        errors.append(str(error))
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic release rebuild tool.")
    parser.add_argument("package_path", nargs="?", default=".", help="Paper directory path")
    parser.add_argument("--check", action="store_true")
    parser.add_argument(
        "--include",
        action="append",
        default=[],
        help="package-relative file to add deliberately to each release set",
    )
    args = parser.parse_args()
    package = Path(args.package_path).resolve()
    if not package.is_dir():
        print(f"FAIL: invalid directory: {package}")
        return 1

    try:
        if not args.check:
            refresh(package, tuple(args.include))
        errors = validate(package)
    except (OSError, UnicodeError, ValueError) as error:
        errors = [str(error)]

    if errors:
        for error in errors:
            print(f"FAIL {package.name}: {error}")
        return 1
    print(f"OK {package.name}: manifests and deterministic ZIP agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```
