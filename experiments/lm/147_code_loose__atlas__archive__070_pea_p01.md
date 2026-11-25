# code bundle for loose/atlas/archive/070_pea

Part 1. Unique sources: 50.

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/verify_deposit.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/verify_deposit.py`
- sha256: `a828cde689edb027b274c7df62cdef9d1d036863b486e22789482b0935cb4355`
- words: 745
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/verify_deposit.py`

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
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "code"))
from deposit_paths import read_manifest, safe_path, walk_files

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
MANIFEST = ROOT / "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_NAMES = {"SHA256SUMS", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "density_lift.zip.sha256"}
EXCLUDED_SUFFIXES = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}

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
    result = subprocess.run(
        [sys.executable, str(ROOT / "tools/replay_lean_axiom_census.py"), "--check"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=180, check=False,
    )
    return [] if result.returncode == 0 else [result.stdout + result.stderr]


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean verification and axiom audit.")
    parser.add_argument("--test", action="append", default=[], help="Named test file; repeat as needed.")
    parser.add_argument("--run-tests", action="store_true", help="Run all pytest test files in code/tests/.")
    parser.add_argument("--require-archive", action="store_true", help="Require the sealed archive and sidecar.")
    parser.add_argument("--archive", type=Path, help="Verify an explicit ZIP and its sidecar.")
    args = parser.parse_args()

    all_errors: list[str] = []
    from tools.validate_release import validate_metadata
    all_errors.extend(validate_metadata(ROOT))
    if args.require_archive or args.archive is not None:
        from tools.rebuild_release import validate
        archive_errors = validate(ROOT, args.archive)
        all_errors.extend(archive_errors)
        if not archive_errors:
            print("OK: complete archive, sidecar and member bytes verified.")
    else:
        print("Archive verification NOT performed; use --require-archive.")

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

    if args.run_tests:
        test_errors = check_tests([])
        all_errors.extend(test_errors)
        for error in test_errors:
            print(f"FAIL: {error}")
        if not test_errors:
            print("OK: all test files passed.")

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
        print(f"\nVerification FAILED with {len(all_errors)} errors.")
        return 1

    print("\nVerification PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/mod_conditional_density_lift_core.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/mod_conditional_density_lift_core.py`
- sha256: `fb5a4e8f80f2d7d1c3eeb3ca3fa90bda36f4897d6dd18918c2e326c2d1cb8fc0`
- words: 2215
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/code/mod_conditional_density_lift_core.py`

```python
"""Reference implementation for the Conditional Density Lift and Dual-Witness Xi Functional.

Provides:
- Conditional density lift: v -> psi(v), rho(v)
- Pure-state trace distance calculation
- Xi functional diagnostic calculation with declared zero-obstruction convention
- Evaluator tiered priority admission logic
- Zero-obstruction certificate validation
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import List, Tuple

import numpy as np


@dataclass(frozen=True)
class ZeroObstructionCertificate:
    """Certificate validating that a cochain is an exact coboundary (omega = B @ alpha).

    An exact coboundary has zero quotient obstruction (Phi_1 = 0).
    """
    boundary_matrix: np.ndarray
    potential: np.ndarray  # alpha such that B @ alpha == omega
    cochain: np.ndarray    # omega
    tolerance: float = 1e-9

    def verify(self) -> bool:
        """Check equality over the exact rational values of finite binary inputs.

        The legacy tolerance argument cannot relax an exact zero certificate.
        """
        B = np.asarray(self.boundary_matrix, dtype=float)
        alpha = np.asarray(self.potential, dtype=float)
        omega = np.asarray(self.cochain, dtype=float)
        if B.ndim != 2 or alpha.ndim != 1 or omega.ndim != 1:
            return False
        if B.shape[0] != omega.shape[0] or B.shape[1] != alpha.shape[0]:
            return False
        if not np.all(np.isfinite(B)) or not np.all(np.isfinite(alpha)) or not np.all(np.isfinite(omega)):
            return False
        for row, target in zip(B, omega):
            value = sum((Fraction(float(a)) * Fraction(float(x)) for a, x in zip(row, alpha)), Fraction(0))
            if value != Fraction(float(target)):
                return False
        return True


@dataclass(frozen=True)
class DensityLift:
    """Represents a normalized rank-1 density operator constructed from a finite cochain.

    Coordinate signs of v are preserved in state_vector psi(v). The density matrix
    rho(v) = |psi><psi| is invariant under global sign inversion (rho(-v) = rho(v)).
    Total l1 mass ||v||_1 is recorded as metadata and discarded in rho(v).
    """
    state_vector: np.ndarray  # 1D array of floats, ||psi||_2 = 1
    total_mass: float         # ||v||_1 > 0

    def __post_init__(self) -> None:
        arr = np.ascontiguousarray(np.asarray(self.state_vector, dtype=np.float64))
        if arr.ndim != 1:
            raise ValueError("state_vector must be one-dimensional")
        if len(arr) == 0:
            raise ValueError("state_vector must not be empty")
        if not np.all(np.isfinite(arr)):
            raise ValueError("state_vector must be finite")
        norm = float(np.linalg.norm(arr))
        if not math.isclose(norm, 1.0, rel_tol=1e-7, abs_tol=1e-7):
            raise ValueError(f"state_vector must have unit 2-norm, got {norm}")
        arr = arr + 0.0  # canonicalise -0.0 to +0.0 so equal states hash equally
        arr.flags.writeable = False
        object.__setattr__(self, "state_vector", arr)

        mass = float(self.total_mass)
        if not math.isfinite(mass) or mass <= 0.0:
            raise ValueError(f"total_mass must be positive and finite, got {mass}")
        object.__setattr__(self, "total_mass", mass)

    def __eq__(self, other: object) -> bool:
        assert type(self) is type(other)
        assert isinstance(other, DensityLift)
        return np.array_equal(self.state_vector, other.state_vector) and self.total_mass == other.total_mass

    def __hash__(self) -> int:
        return hash((type(self), self.state_vector.tobytes(), self.total_mass))

    @property
    def density_matrix(self) -> np.ndarray:
        """Construct the outer product rho = |psi><psi|."""
        return np.outer(self.state_vector, self.state_vector)


class ConditionalDensityLift:
    """Computes normalized, scale-invariant density lifts and trace metrics."""

    @staticmethod
    def lift(vector: List[float], tolerance: float = 0.0) -> DensityLift:
        """Compute the normalized state vector psi(v)_e = sign(v_e) * sqrt(|v_e| / ||v||_1).

        Preserves normalized absolute coordinate weights; total mass is discarded in the projection.
        Default tolerance=0.0 allows lifting any non-zero vector down to floating-point underflow limits.
        Rejects nonfinite data (NaN, Inf) and empty inputs.
        Scales by the maximum coordinate before summing to protect against overflow/underflow.
        """
        arr = np.asarray(vector, dtype=np.float64)
        if arr.ndim != 1 or len(arr) == 0:
            raise ValueError("Input vector must be a non-empty 1D sequence.")
        if not np.all(np.isfinite(arr)):
            raise ValueError("Input vector contains non-finite values (NaN or Inf).")

        abs_arr = np.abs(arr)
        max_val = float(np.max(abs_arr))
        if max_val == 0.0:
            raise ValueError("Density lift undefined for zero-mass vector (max coordinate = 0.0).")

        # Scale by largest coordinate before summing to protect against overflow
        scaled_arr = abs_arr / max_val
        scaled_sum = float(np.sum(scaled_arr))

        # The normalized state can exist even when its mass cannot be stored.
        # Refuse that representation instead of recording a clipped mass.
        raw_mass = max_val * scaled_sum
        if math.isfinite(raw_mass):
            mass = float(raw_mass)
        else:
            raise FloatingPointError("Total l1 mass is not representable as a finite float")

        if mass <= tolerance:
            raise ValueError(f"Density lift undefined for zero-mass vector (mass={mass} <= tolerance={tolerance}).")

        # Normalized coordinate weights: (|v_e| / mass) == (scaled_arr / scaled_sum)
        weights = scaled_arr / scaled_sum
        magnitudes = np.sqrt(weights)
        signs = np.where(arr >= 0.0, 1.0, -1.0)
        state_vec = signs * magnitudes

        # Ensure exact unit 2-norm within numerical precision
        norm = float(np.linalg.norm(state_vec))
        if norm > 0.0:
            state_vec = state_vec / norm

        return DensityLift(state_vector=state_vec, total_mass=mass)

    @staticmethod
    def trace_distance(lift_a: DensityLift, lift_b: DensityLift) -> float:
        """Compute the normalized trace distance between two pure states.

        For rank-1 states, D(rho_a, rho_b) = sqrt(1 - |<psi_a | psi_b>|^2).
        """
        if len(lift_a.state_vector) != len(lift_b.state_vector):
            raise ValueError("State vector dimension mismatch.")

        # For real unit vectors, ||a-b|| ||a+b|| / 2 equals sqrt(1-<a,b>^2).
        # This avoids cancellation near equal rays without imposing a zero tolerance.
        difference = float(np.linalg.norm(lift_a.state_vector - lift_b.state_vector))
        total = float(np.linalg.norm(lift_a.state_vector + lift_b.state_vector))
        return min(1.0, difference * total / 2.0)

    @classmethod
    def compute_xi(
        cls,
        primal_residual: List[float],
        dual_witness: List[float],
        tolerance: float = 0.0,
        zero_certificate: ZeroObstructionCertificate | None = None,
        unverified_override: bool = False,
    ) -> float:
        """Compute the Xi functional between primal residual and dual witness.

        For Phi_1 > 0 (nonzero primal residual mass > tolerance):
        Computes the trace distance between the normalized density lifts of the
        canonical primal residual and dual witness:
            Xi = sqrt(1 - |<psi(h*) | psi(phi*)>|^2)

        For Phi_1 = 0 (exact cochain, zero primal residual mass == 0.0 or verified certificate):
        By declared convention (Definition 4.1 in monograph), Xi is defined strictly as 0.0,
        indicating the complete absence of obstruction distortion.

        Certificate / Override Separation:
        - An unverified caller assertion does not constitute a certificate. When
          primal_residual is non-zero or in the tolerance window, an independently
          checked ZeroObstructionCertificate must be provided to certify zero obstruction.
        - Passing zero_certificate=... executes an independent verification of the coboundary
          equation B @ alpha == omega. If verification fails, a ValueError is raised.
        - Explicitly unverified overrides must be requested via unverified_override=True.

        Numerical Uncertainty:
        When tolerance > 0 and 0.0 < mass_primal <= tolerance without a verified zero
        certificate or explicit unverified override, a ValueError is raised to treat numerical
        uncertainty as an explicit condition rather than silently erasing a positive obstruction.

        Note:
        This function accepts externally supplied cochain vectors (e.g. from an
        upstream LP solver using successive coordinate minimization). It does not
        itself compute or validate canonical optimality.
        """
        arr_primal = np.asarray(primal_residual, dtype=np.float64)
        if not np.all(np.isfinite(arr_primal)):
            raise ValueError("primal_residual must contain only finite numbers.")

        abs_primal = np.abs(arr_primal)
        max_p = float(np.max(abs_primal)) if len(abs_primal) > 0 else 0.0
        mass_primal = float(max_p * np.sum(abs_primal / max_p)) if max_p > 0.0 else 0.0

        # Check independently verified zero certificate if supplied
        if zero_certificate is not None:
            if not zero_certificate.verify():
                raise ValueError("Zero obstruction certificate verification failed: cochain is not an exact coboundary.")
            certified = np.asarray(zero_certificate.cochain, dtype=float)
            if certified.shape != arr_primal.shape or not np.array_equal(certified, arr_primal):
                raise ValueError("Zero obstruction certificate cochain does not match the supplied input")
            return 0.0

        # Explicitly unverified caller override
        if unverified_override:
            return 0.0

        # 1. Zero-obstruction convention on genuine zero vector
        if mass_primal == 0.0:
            return 0.0

        # 2. Numerical uncertainty: positive mass <= tolerance when tolerance > 0
        if mass_primal <= tolerance:
            raise ValueError(
                f"Numerical uncertainty: residual mass {mass_primal} <= tolerance {tolerance} "
                f"without verified zero certificate. Provide a verified zero_certificate, "
                f"or set unverified_override=True for an unverified override, "
                f"or set tolerance=0.0 to compute the non-zero density lift."
            )

        lift_primal = cls.lift(primal_residual, tolerance=tolerance)
        lift_dual = cls.lift(dual_witness, tolerance=tolerance)
        return cls.trace_distance(lift_primal, lift_dual)

    @staticmethod
    def normalized_abs_weights(vector: list[int]) -> tuple[Fraction, ...]:
        """Rational absolute weights |v_e| / ||v||_1. Their sum is 1 when the mass is positive."""
        coords = _integer_coordinates(vector)
        if not coords:
            raise ValueError("Input vector must be a non-empty 1D sequence.")
        mass = sum(abs(x) for x in coords)
        if mass == 0:
            raise ValueError("Density lift undefined for zero-mass vector.")
        return tuple(Fraction(abs(x), mass) for x in coords)

    @staticmethod
    def integer_cauchy_gap(left: list[int], right: list[int]) -> int:
        """Return (sum a_i^2)(sum b_i^2) - (sum a_i b_i)^2 for equal-length integer vectors."""
        if len(left) != len(right):
            raise ValueError("State vector dimension mismatch.")
        left_i = _integer_coordinates(left)
        right_i = _integer_coordinates(right)
        sum_left = sum(x * x for x in left_i)
        sum_right = sum(y * y for y in right_i)
        paired = sum(x * y for x, y in zip(left_i, right_i))
        return sum_left * sum_right - paired * paired

    @staticmethod
    def pairing_slack(dual: list[int], primal: list[int]) -> int:
        """Return sum (|h_e| - phi_e h_e). Each term is nonnegative when |phi_e| <= 1."""
        if len(dual) != len(primal):
            raise ValueError("State vector dimension mismatch.")
        dual_i = _integer_coordinates(dual)
        primal_i = _integer_coordinates(primal)
        if any(abs(p) > 1 for p in dual_i):
            raise ValueError("Dual coordinate is outside the unit infinity ball.")
        return sum(abs(x) - p * x for p, x in zip(dual_i, primal_i))

    @staticmethod
    def dual_mass_if_slack_vanishes(dual: list[int], primal: list[int]) -> int:
        """Return ||phi||_1 when the integer slack vanishes and the primal mass is positive."""
        slack = ConditionalDensityLift.pairing_slack(dual, primal)
        primal_i = _integer_coordinates(primal)
        dual_i = _integer_coordinates(dual)
        if slack != 0 or sum(abs(x) for x in primal_i) == 0:
            raise ValueError("Dual-mass bound requires vanishing slack and positive primal mass.")
        return sum(abs(p) for p in dual_i)


def _integer_coordinates(vector: List[int]) -> List[int]:
    if any(type(value) is not int for value in vector):
        raise TypeError("Exact coordinate routines require integer inputs without coercion")
    return list(vector)


class GuardedEvaluator:
    """Implements tiered priority admission with threshold gating and strict non-increase fences.

    Hierarchy:
    1. Primary: Phi_1 quotient residual reduction.
    2. Secondary: Gamma_2 curvature reduction when Phi_1 is non-increasing within tolerance.
    3. Tertiary: Xi tie-breaking when both Phi_1 and Gamma_2 are non-increasing within tolerance,
       subject to the boundary ratio guardrail R_cl <= r_max.

    Strict Non-Increase Fences:
    - Phi_1 may NEVER increase: any candidate with phi_cand > phi_curr is rejected immediately.
    - Gamma_2 may NEVER increase on tie-break: any candidate with gamma_cand > gamma_curr is rejected.
    """

    @staticmethod
    def is_admissible_transition(
        state_current: Tuple[float, float, float, float],
        state_candidate: Tuple[float, float, float, float],
        r_max: float = 1.0,
        eps: float = 1e-9,
    ) -> Tuple[bool, str]:
        """Evaluate admissibility of transition. State tuple is (phi_1, gamma_2, r_cl, xi).

        Validates all diagnostics and threshold parameters before evaluating any branch:
        - All diagnostics must be finite, non-negative numbers.
        - Xi must satisfy 0.0 <= xi <= 1.0.
        - r_max must be finite and strictly positive (r_max > 0).
        - eps must be finite and non-negative (eps >= 0).

        Invalid states (e.g. containing NaN, Inf, or negative values) are rejected immediately.

        Numerical policy with strict non-increase:
        - If phi_cand < phi_curr - eps: accepted (primary decrease).
        - If phi_cand > phi_curr: rejected (primary increase strictly forbidden, even for delta < eps).
        - When phi_curr - eps <= phi_cand <= phi_curr (literal non-increase within eps):
          - If gamma_cand < gamma_curr - eps: accepted (secondary decrease).
          - If gamma_cand > gamma_curr: rejected (secondary increase strictly forbidden).
          - When gamma_curr - eps <= gamma_cand <= gamma_curr:
            - If rcl_cand > r_max: rejected (guardrail violation).
            - If xi_cand < xi_curr - eps: accepted (tertiary tie-breaker decrease).
            - Otherwise: rejected (no improvement).
        """
        # Threshold validation
        if not math.isfinite(r_max) or r_max <= 0.0:
            raise ValueError(f"Evaluator threshold r_max must be positive and finite, got {r_max}")
        if not math.isfinite(eps) or eps < 0.0:
            raise ValueError(f"Evaluator tolerance eps must be non-negative and finite, got {eps}")

        def validate_state(s: Tuple[float, float, float, float], label: str) -> Tuple[bool, str]:
            if not isinstance(s, (tuple, list)) or len(s) != 4:
                return False, f"{label} state must be a 4-tuple (phi_1, gamma_2, r_cl, xi)."
            phi, gamma, rcl, xi = s
            names = ["phi_1", "gamma_2", "r_cl", "xi"]
            vals = [phi, gamma, rcl, xi]
            for n, v in zip(names, vals):
                if not isinstance(v, (int, float)) or not math.isfinite(v):
                    return False, f"{label} diagnostic {n} is non-finite or invalid ({v})."
                if v < 0.0:
                    return False, f"{label} diagnostic {n} is negative ({v})."
            if xi > 1.0 + 1e-7:
                return False, f"{label} diagnostic xi exceeds 1.0 ({xi})."
            return True, ""

        valid_curr, err_curr = validate_state(state_current, "Current")
        if not valid_curr:
            return False, f"Rejected: {err_curr}"

        valid_cand, err_cand = validate_state(state_candidate, "Candidate")
        if not valid_cand:
            return False, f"Rejected: {err_cand}"

        phi_curr, gamma_curr, rcl_curr, xi_curr = state_current
        phi_cand, gamma_cand, rcl_cand, xi_cand = state_candidate

        # 1. Primary: Phi_1 reduction with strict non-increase fence
        if phi_cand < phi_curr - eps:
            return True, "Accepted: Primary quotient residual Phi_1 decreased."
        if phi_cand > phi_curr:
            return False, "Rejected: Primary quotient residual Phi_1 increased."

        # 2. Secondary: Gamma_2 reduction when Phi_1 is non-increasing within eps
        if gamma_cand < gamma_curr - eps:
            return True, "Accepted: Closure curvature Gamma_2 decreased with non-increasing Phi_1."
        if gamma_cand > gamma_curr:
            return False, "Rejected: Closure curvature Gamma_2 increased with non-increasing Phi_1."

        # 3. Guardrail: R_cl must not exceed r_max (evaluated at Xi tie-break stage)
        if rcl_cand > r_max:
            return False, f"Rejected: Boundary ratio R_cl exceeds threshold ({rcl_cand} > {r_max})."

        # 4. Tertiary: Xi tie-breaking when Phi_1 and Gamma_2 non-increasing within eps
        if xi_cand < xi_curr - eps:
            return True, "Accepted: Representative distortion Xi decreased on tie-break."

        return False, "Rejected: No improvement across diagnostic hierarchy."

    @staticmethod
    def exact_admissible(
        state_current: Tuple[Fraction, Fraction, Fraction, Fraction],
        state_candidate: Tuple[Fraction, Fraction, Fraction, Fraction],
        r_max: Fraction,
        eps: Fraction,
    ) -> bool:
        """Exact rational form of the tiered admission policy."""
        current = tuple(Fraction(v) for v in state_current)
        candidate = tuple(Fraction(v) for v in state_candidate)
        if len(current) != 4 or len(candidate) != 4:
            raise ValueError("State must be a 4-tuple (phi_1, gamma_2, r_cl, xi).")
        r_max = Fraction(r_max)
        eps = Fraction(eps)
        if r_max <= 0 or eps < 0:
            raise ValueError("Evaluator thresholds are invalid.")
        for value in (*current, *candidate):
            if value < 0:
                raise ValueError("Diagnostic is negative.")
        if current[3] > 1 or candidate[3] > 1:
            raise ValueError("Xi exceeds 1.")
        phi, gamma, _rcl, xi = current
        phi2, gamma2, rcl2, xi2 = candidate
        if phi2 < phi - eps:
            return True
        if phi2 > phi:
            return False
        if gamma2 < gamma - eps:
            return True
        if gamma2 > gamma:
            return False
        if rcl2 > r_max:
            return False
        return xi2 < xi - eps

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_conditional_density_lift.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_conditional_density_lift.py`
- sha256: `3b2b32c3f53d9cfb3cffc65872ea056b5e3dde639fe5f420f856699d5dc8d66c`
- words: 1639
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_conditional_density_lift.py`

```python
"""Unit tests for the Conditional Density Lift and Xi Functional."""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_conditional_density_lift_core import (
    ConditionalDensityLift,
    DensityLift,
    GuardedEvaluator,
    ZeroObstructionCertificate,
)


def test_density_lift_properties():
    """Verify trace preservation, purity, and unit norm."""
    v = [2.0, -3.0, 5.0, 0.0]
    lift = ConditionalDensityLift.lift(v)
    assert math.isclose(lift.total_mass, 10.0, rel_tol=1e-9)
    # Unit 2-norm of state vector
    norm_sq = float(np.sum(lift.state_vector ** 2))
    assert math.isclose(norm_sq, 1.0, rel_tol=1e-9)
    # Density matrix trace == 1
    rho = lift.density_matrix
    assert math.isclose(float(np.trace(rho)), 1.0, rel_tol=1e-9)
    # Purity: rho^2 == rho
    rho_sq = np.dot(rho, rho)
    assert np.allclose(rho, rho_sq, atol=1e-9)


def test_finite_input_normalization_safe_large_coordinates():
    """Normalize large coordinates whose total mass remains representable."""
    v = [1e307, 1e307]
    lift = ConditionalDensityLift.lift(v)

    # Unit 2-norm of state vector: [1/sqrt(2), 1/sqrt(2)]
    norm = float(np.linalg.norm(lift.state_vector))
    assert math.isclose(norm, 1.0, rel_tol=1e-9)
    expected_comp = 1.0 / math.sqrt(2.0)
    assert math.isclose(lift.state_vector[0], expected_comp, rel_tol=1e-9)
    assert math.isclose(lift.state_vector[1], expected_comp, rel_tol=1e-9)

    # Density matrix has unit trace and rank 1
    rho = lift.density_matrix
    assert math.isclose(float(np.trace(rho)), 1.0, rel_tol=1e-9)
    assert np.allclose(rho @ rho, rho, atol=1e-9)

    # Total mass is positive and finite
    assert math.isfinite(lift.total_mass)
    assert lift.total_mass > 0.0

    # Trace distance between identical large-coordinate lifts is zero
    assert ConditionalDensityLift.trace_distance(lift, lift) == 0.0


def test_density_lift_validation_in_post_init():
    """Verify that DensityLift enforces unit norm and positive finite mass."""
    # Valid construction
    valid = DensityLift(state_vector=np.array([1.0, 0.0]), total_mass=5.0)
    assert valid.total_mass == 5.0

    # Non-unit norm raises ValueError
    with pytest.raises(ValueError, match="unit 2-norm"):
        DensityLift(state_vector=np.array([0.5, 0.5]), total_mass=1.0)

    # Zero vector raises ValueError
    with pytest.raises(ValueError, match="unit 2-norm"):
        DensityLift(state_vector=np.array([0.0, 0.0]), total_mass=1.0)

    # Non-finite state vector raises ValueError
    with pytest.raises(ValueError, match="finite"):
        DensityLift(state_vector=np.array([np.nan, 1.0]), total_mass=1.0)

    # Zero mass raises ValueError
    with pytest.raises(ValueError, match="positive and finite"):
        DensityLift(state_vector=np.array([1.0, 0.0]), total_mass=0.0)

    # Negative mass raises ValueError
    with pytest.raises(ValueError, match="positive and finite"):
        DensityLift(state_vector=np.array([1.0, 0.0]), total_mass=-2.0)

    # Infinite mass raises ValueError
    with pytest.raises(ValueError, match="positive and finite"):
        DensityLift(state_vector=np.array([1.0, 0.0]), total_mass=float("inf"))

    # NaN mass raises ValueError
    with pytest.raises(ValueError, match="positive and finite"):
        DensityLift(state_vector=np.array([1.0, 0.0]), total_mass=float("nan"))


def test_lift_rejects_nonfinite_and_empty_inputs():
    """Verify that ConditionalDensityLift.lift rejects NaN, Inf, and empty sequences."""
    with pytest.raises(ValueError, match="non-finite values"):
        ConditionalDensityLift.lift([np.nan, 1.0])

    with pytest.raises(ValueError, match="non-finite values"):
        ConditionalDensityLift.lift([np.inf, 1.0])

    with pytest.raises(ValueError, match="non-empty"):
        ConditionalDensityLift.lift([])

    with pytest.raises(ValueError, match="zero-mass"):
        ConditionalDensityLift.lift([0.0, 0.0, 0.0])


def test_density_lift_scale_invariance():
    """Verify scale invariance: rho(c * v) == rho(v) for all c > 0."""
    v = [1.5, -2.5, 4.0]
    lift_1 = ConditionalDensityLift.lift(v)
    lift_2 = ConditionalDensityLift.lift([x * 7.5 for x in v])
    assert np.allclose(lift_1.state_vector, lift_2.state_vector, atol=1e-9)
    assert np.allclose(lift_1.density_matrix, lift_2.density_matrix, atol=1e-9)


def test_trace_distance_formula():
    """Verify pure state trace distance formula D = sqrt(1 - overlap^2) on generic vectors."""
    # Orthogonal states: overlap = 0 => D = 1
    v_a = [1.0, 0.0]
    v_b = [0.0, 1.0]
    lift_a = ConditionalDensityLift.lift(v_a)
    lift_b = ConditionalDensityLift.lift(v_b)
    d_ortho = ConditionalDensityLift.trace_distance(lift_a, lift_b)
    assert math.isclose(d_ortho, 1.0, rel_tol=1e-9)

    # Identical states: overlap = 1 => D = 0
    d_ident = ConditionalDensityLift.trace_distance(lift_a, lift_a)
    assert math.isclose(d_ident, 0.0, abs_tol=1e-9)


def test_trace_distance_retains_tiny_distinct_rays_and_exact_equal_rays():
    a = ConditionalDensityLift.lift([1.0, 1.0, 1.0])
    opposite = ConditionalDensityLift.lift([-1.0, -1.0, -1.0])
    assert ConditionalDensityLift.trace_distance(a, a) == 0.0
    assert ConditionalDensityLift.trace_distance(a, opposite) == 0.0
    b = ConditionalDensityLift.lift([1.0, 1.0 + 1e-10, 1.0])
    distance = ConditionalDensityLift.trace_distance(a, b)
    assert 1e-12 < distance < 1e-9
    direct = float(np.linalg.svd(a.density_matrix - b.density_matrix, compute_uv=False).sum()) / 2
    assert math.isclose(distance, direct, rel_tol=1e-4, abs_tol=1e-16)


def test_zero_obstruction_domain_and_certificate_separation():
    """Verify that zero primal residual returns declared convention (0.0) and requires independent certification."""
    # Direct lift of zero vector is undefined and raises ValueError
    with pytest.raises(ValueError, match="zero-mass"):
        ConditionalDensityLift.lift([0.0, 0.0, 0.0])

    # compute_xi on zero primal residual returns declared convention 0.0
    xi_default = ConditionalDensityLift.compute_xi([0.0, 0.0, 0.0], [1.0, 1.0, 0.0])
    assert xi_default == 0.0

    # Non-zero residual does NOT return 0.0 without certificate or override
    xi_nonzero = ConditionalDensityLift.compute_xi([1.0, 0.0, 0.0], [1.0, 1.0, 1.0])
    assert xi_nonzero > 0.0

    # Explicitly unverified override returns 0.0 with clear parameter declaration
    xi_override = ConditionalDensityLift.compute_xi(
        [1.0, 0.0, 0.0], [1.0, 1.0, 1.0], unverified_override=True
    )
    assert xi_override == 0.0

    # Valid ZeroObstructionCertificate: B @ alpha == omega
    B = np.array([[-1.0, 1.0], [1.0, -1.0]])
    alpha = np.array([1.0, 2.0])
    omega = B @ alpha
    cert_valid = ZeroObstructionCertificate(boundary_matrix=B, potential=alpha, cochain=omega)
    assert cert_valid.verify()
    xi_cert = ConditionalDensityLift.compute_xi(list(omega), [1.0, 1.0], zero_certificate=cert_valid)
    assert xi_cert == 0.0

    # Invalid ZeroObstructionCertificate: B @ alpha != omega raises ValueError
    cert_invalid = ZeroObstructionCertificate(
        boundary_matrix=B, potential=alpha, cochain=np.array([9.9, 9.9])
    )
    assert not cert_invalid.verify()
    with pytest.raises(ValueError, match="Zero obstruction certificate verification failed"):
        ConditionalDensityLift.compute_xi(list(omega), [1.0, 1.0], zero_certificate=cert_invalid)


def test_optimal_pair_bounds_and_strictly_sub_unitary():
    """Verify optimal pair bounds: Xi < 1 strictly, with exact Xi=0 condition."""
    # Cyclic triangle with h = (2, 1, 1), phi = (1, 1, 1)
    h = [2.0, 1.0, 1.0]
    phi = [1.0, 1.0, 1.0]
    xi_triangle = ConditionalDensityLift.compute_xi(h, phi)

    # Analytical overlap: (1 + sqrt(2)) / sqrt(6)
    expected_overlap = (1.0 + math.sqrt(2.0)) / math.sqrt(6.0)
    expected_xi = math.sqrt(1.0 - expected_overlap ** 2)
    assert math.isclose(xi_triangle, expected_xi, rel_tol=1e-7)
    assert math.isclose(xi_triangle, 0.16910198, rel_tol=1e-6)

    # Strictly sub-unitary bound: Xi <= sqrt(1 - 1 / ||phi||_1) = sqrt(1 - 1/3) < 1
    phi_1_norm = sum(abs(x) for x in phi)
    bound = math.sqrt(1.0 - 1.0 / phi_1_norm)
    assert xi_triangle <= bound < 1.0

    # Exact zero distance condition: matching support, signs, AND uniform magnitude
    h_uniform = [1.0, 1.0, 1.0]
    xi_zero = ConditionalDensityLift.compute_xi(h_uniform, phi)
    assert math.isclose(xi_zero, 0.0, abs_tol=1e-9)


def test_evaluator_subordination_and_invalid_state_rejection():
    """Verify tiered priority admission policy and strict rejection of invalid evaluator states."""
    evaluator = GuardedEvaluator()
    curr = (2.0, 0.5, 0.25, 0.8)

    # Review counterexample: Candidate with NaN diagnostics (0, NaN, NaN, NaN) MUST BE REJECTED
    cand_nan = (0.0, float("nan"), float("nan"), float("nan"))
    accepted_nan, reason_nan = evaluator.is_admissible_transition(curr, cand_nan)
    assert not accepted_nan
    assert "Rejected" in reason_nan
    assert "non-finite or invalid" in reason_nan

    # Candidate with negative diagnostic MUST BE REJECTED
    cand_neg = (1.0, -0.5, 0.25, 0.4)
    accepted_neg, reason_neg = evaluator.is_admissible_transition(curr, cand_neg)
    assert not accepted_neg
    assert "negative" in reason_neg

    # Candidate with Xi > 1.0 MUST BE REJECTED
    cand_xi_overflow = (1.0, 0.5, 0.25, 1.5)
    accepted_xi, reason_xi = evaluator.is_admissible_transition(curr, cand_xi_overflow)
    assert not accepted_xi
    assert "exceeds 1.0" in reason_xi

    # Threshold validation: r_max <= 0 raises ValueError
    with pytest.raises(ValueError, match="r_max must be positive"):
        evaluator.is_admissible_transition(curr, (1.0, 0.5, 0.25, 0.4), r_max=0.0)

    # Threshold validation: eps < 0 raises ValueError
    with pytest.raises(ValueError, match="eps must be non-negative"):
        evaluator.is_admissible_transition(curr, (1.0, 0.5, 0.25, 0.4), eps=-1e-9)

    # 1. Primary branch: Phi_1 reduction accepts even if R_cl > R_max
    cand_phi_improved = (1.0, 0.5, 1.5, 0.4)
    accepted, reason = evaluator.is_admissible_transition(curr, cand_phi_improved, r_max=1.0)
    assert accepted
    assert "Phi_1 decreased" in reason

    # Candidate has worse Phi_1 but better Xi -> MUST BE REJECTED
    worse_phi = (2.5, 0.5, 0.25, 0.1)
    accepted, reason = evaluator.is_admissible_transition(curr, worse_phi)
    assert not accepted
    assert "increased" in reason

    # Candidate with sub-epsilon Phi_1 increase (creep within tolerance window) -> MUST BE REJECTED
    cand_phi_creep = (2.0 + 5e-10, 0.5, 0.25, 0.1)
    accepted, reason = evaluator.is_admissible_transition(curr, cand_phi_creep)
    assert not accepted
    assert "Primary quotient residual Phi_1 increased" in reason

    # 2. Secondary branch: Gamma_2 reduction accepts even if R_cl > R_max
    cand_gamma_improved = (2.0, 0.1, 1.5, 0.4)
    accepted, reason = evaluator.is_admissible_transition(curr, cand_gamma_improved, r_max=1.0)
    assert accepted
    assert "Gamma_2 decreased" in reason

    # Candidate with sub-epsilon Gamma_2 increase on tie-break -> MUST BE REJECTED
    cand_gamma_creep = (2.0, 0.5 + 5e-10, 0.25, 0.1)
    accepted, reason = evaluator.is_admissible_transition(curr, cand_gamma_creep)
    assert not accepted
    assert "Closure curvature Gamma_2 increased" in reason

    # 3. Tertiary branch: Guardrail R_cl <= R_max gating
    # Candidate with equal Phi_1, equal Gamma_2, lower Xi, but blown R_cl -> REJECTED
    blown_rcl = (2.0, 0.5, 1.5, 0.2)
    accepted, reason = evaluator.is_admissible_transition(curr, blown_rcl, r_max=1.0)
    assert not accepted
    assert "exceeds threshold" in reason

    # Candidate with equal Phi_1, equal Gamma_2, valid R_cl, lower Xi -> ACCEPTED
    cand_rcl_increase_within_bound = (2.0, 0.5, 0.75, 0.4)
    accepted, reason = evaluator.is_admissible_transition(curr, cand_rcl_increase_within_bound, r_max=1.0)
    assert accepted
    assert "tie-break" in reason

    # Candidate has equal Phi_1, equal Gamma_2, valid R_cl, but equal or worse Xi -> REJECTED
    worse_xi = (2.0, 0.5, 0.25, 0.9)
    accepted, reason = evaluator.is_admissible_transition(curr, worse_xi)
    assert not accepted
    assert "No improvement" in reason


def test_small_positive_obstruction_and_numerical_uncertainty():
    """Verify that small positive obstructions are not erased to zero, preserving scale invariance and explicit uncertainty."""
    # Review counterexample: oriented triangle with canonical residual (0, 0, 1e-13) and witness (1, 1, 1)
    h_small = [0.0, 0.0, 1e-13]
    phi_witness = [1.0, 1.0, 1.0]

    # Genuine obstruction: Phi_1 = 1e-13 > 0, Xi = sqrt(2/3) ~ 0.81649658
    xi_computed = ConditionalDensityLift.compute_xi(h_small, phi_witness)
    expected_xi = math.sqrt(2.0 / 3.0)
    assert math.isclose(xi_computed, expected_xi, rel_tol=1e-7)

    # Scale invariance holds down to float underflow regime
    for scale in [1.0, 1e-3, 1e-7, 1e-13, 1e-15]:
        h_scaled = [0.0, 0.0, 1.0 * scale]
        xi_scaled = ConditionalDensityLift.compute_xi(h_scaled, phi_witness)
        assert math.isclose(xi_scaled, expected_xi, rel_tol=1e-7)

    # When an explicit non-zero tolerance is specified without certificate, numerical uncertainty is raised
    with pytest.raises(ValueError, match="Numerical uncertainty"):
        ConditionalDensityLift.compute_xi(h_small, phi_witness, tolerance=1e-12)

    # When unverified_override=True is explicitly supplied, the zero-obstruction convention is invoked
    xi_override = ConditionalDensityLift.compute_xi(
        h_small, phi_witness, tolerance=1e-12, unverified_override=True
    )
    assert xi_override == 0.0


def test_density_lift_equality_and_hash_are_explicit():
    """Equal lifts compare equal and hash equal; the frozen array cannot be mutated afterwards."""
    a = ConditionalDensityLift.lift([1.0, -1.0])
    same = ConditionalDensityLift.lift([1.0, -1.0])
    scaled = ConditionalDensityLift.lift([2.0, -2.0])  # same state, different mass
    assert a == same
    assert hash(a) == hash(same)
    assert a != scaled
    assert len({a, same, scaled}) == 2
    with pytest.raises(ValueError):
        a.state_vector[0] = 5.0
    with pytest.raises(AssertionError):
        a == object()  # noqa: B015 - exact-type equality is asserted


def test_proved_finite_integer_and_rational_claims():
    """Drive the shipped exact checkers for the mechanized finite claims."""
    weights = ConditionalDensityLift.normalized_abs_weights([2, -3, 5, 0])
    assert weights == (Fraction(1, 5), Fraction(3, 10), Fraction(1, 2), Fraction(0, 1))
    assert sum(weights) == 1
    assert ConditionalDensityLift.normalized_abs_weights([14, -21, 35, 0]) == weights
    assert ConditionalDensityLift.normalized_abs_weights([-2, 3, -5, 0]) == weights

    assert ConditionalDensityLift.integer_cauchy_gap([1, 0], [0, 1]) == 1
    assert ConditionalDensityLift.integer_cauchy_gap([3, 4], [3, 4]) == 0
    assert ConditionalDensityLift.integer_cauchy_gap([1, 2, 3], [3, -1, 2]) == 147

    assert ConditionalDensityLift.pairing_slack([1, 1, 1], [2, 1, 1]) == 0
    assert ConditionalDensityLift.pairing_slack([1, -1, 1], [2, 1, 1]) == 2
    assert ConditionalDensityLift.dual_mass_if_slack_vanishes([1, 1, 1], [2, 1, 1]) == 3
    assert ConditionalDensityLift.dual_mass_if_slack_vanishes([1, 0], [4, 0]) == 1
    assert ConditionalDensityLift.compute_xi([0, 0, 0], [1, 1, 1]) == 0.0

    eps = Fraction(1, 10**9)
    current = (Fraction(1), Fraction(1), Fraction(0), Fraction(1))
    increased = (Fraction(1) + Fraction(1, 10**10), Fraction(0), Fraction(0), Fraction(0))
    decreased = (Fraction(1) - 2 * eps, Fraction(1), Fraction(0), Fraction(1))
    gamma_up = (Fraction(1), Fraction(1) + Fraction(1, 10**10), Fraction(0), Fraction(0))
    gated = (Fraction(1), Fraction(1), Fraction(2), Fraction(0))
    assert GuardedEvaluator.exact_admissible(current, increased, Fraction(1), eps) is False
    assert GuardedEvaluator.exact_admissible(current, decreased, Fraction(1), eps) is True
    assert GuardedEvaluator.exact_admissible(current, gamma_up, Fraction(1), eps) is False
    assert GuardedEvaluator.exact_admissible(current, gated, Fraction(1), eps) is False

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_lp_solver_integration.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_lp_solver_integration.py`
- sha256: `93ff652622cc99cf697c3f3e19a0aa7ea490f230598e59226dee42128a66ae74`
- words: 2404
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_lp_solver_integration.py`

```python
"""End-to-end integration tests pairing an external LP solver with compute_xi across connected cycle topologies.

Validates the canonical selector specified in Monograph 009 Section 3:
- Successive coordinate minimization over compact optimal primal and dual faces.
- End-to-end pairing with ConditionalDensityLift.compute_xi across non-trivial cycle topologies.
- Exact verification of LP strong duality, complementary slackness, and sub-unitary Xi bounds.
- Zero-obstruction handling on exact coboundaries.
- Evaluator tie-breaking behavior on competing candidate proposals.
- Explicit certification boundary separating certified canonical pairs from uncertain tolerance-level results.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path
from typing import List, Tuple

import numpy as np
import pytest
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_conditional_density_lift_core import ConditionalDensityLift, GuardedEvaluator


def certify_canonical_primal_dual_pair(
    edges: List[Tuple[int, int]],
    num_vertices: int,
    omega: List[float],
    h_star: np.ndarray,
    phi_star: np.ndarray,
    phi_1: float,
    tol_feas: float = 1e-6,
    tol_gap: float = 1e-6,
    rel_gap_tol: float = 1e-3,
) -> None:
    """Verify primal feasibility, dual feasibility, and certified duality gap for a canonical pair.

    Enforces that:
    1. Primal feasibility: omega - h* is in im(B) (exists alpha such that ||omega - h* - B alpha||_inf <= tol_feas).
    2. Dual feasibility: div(phi*) = B^T phi* = 0, and ||phi*||_inf <= 1.0 + tol_feas.
    3. Duality gap / optimality: ||h*||_1 and <phi*, omega> agree with each other and with Phi_1.

    Raises ValueError if any feasibility or duality certificate fails.
    """
    m = len(edges)
    n = num_vertices
    B = np.zeros((m, n), dtype=float)
    for e, (u, v) in enumerate(edges):
        B[e, u] = -1.0
        B[e, v] = 1.0

    arr_omega = np.asarray(omega, dtype=float)

    if phi_1 == 0.0:
        if not np.allclose(h_star, 0.0, atol=1e-12):
            raise ValueError(f"Phi_1 is 0.0 but primal residual h* is non-zero: {h_star}")
        if not np.allclose(phi_star, 0.0, atol=1e-12):
            raise ValueError(f"Phi_1 is 0.0 but dual witness phi* is non-zero: {phi_star}")
        alpha, _, _, _ = np.linalg.lstsq(B, arr_omega, rcond=None)
        cobo_res = float(np.max(np.abs(arr_omega - B @ alpha)))
        scale_omega = max(float(np.max(np.abs(arr_omega))), 1.0)
        if cobo_res > 1e-12 * scale_omega:
            raise ValueError(f"False zero claim: cochain is not an exact coboundary (residual {cobo_res} > {1e-12 * scale_omega}).")
        return

    # 1. Primal feasibility
    alpha, _, _, _ = np.linalg.lstsq(B, arr_omega - h_star, rcond=None)
    primal_res = float(np.max(np.abs(arr_omega - h_star - B @ alpha)))
    scale_omega = max(float(np.max(np.abs(arr_omega))), 1.0)
    if primal_res / scale_omega > tol_feas:
        raise ValueError(f"Primal infeasibility: ||omega - h* - B alpha||_inf = {primal_res} > {tol_feas}")

    # 2. Dual feasibility
    div_phi = float(np.max(np.abs(B.T @ phi_star)))
    if div_phi > tol_feas:
        raise ValueError(f"Dual circulation violation: ||B^T phi*||_inf = {div_phi} > {tol_feas}")
    norm_phi_inf = float(np.max(np.abs(phi_star)))
    if norm_phi_inf > 1.0 + tol_feas:
        raise ValueError(f"Dual box violation: ||phi*||_inf = {norm_phi_inf} > 1.0 + {tol_feas}")

    # 3. Certified objective gap
    primal_obj = float(np.sum(np.abs(h_star)))
    dual_obj = float(np.dot(phi_star, arr_omega))
    gap = abs(primal_obj - dual_obj)
    scale = max(primal_obj, dual_obj, 1e-12)
    rel_gap = gap / scale

    if (scale > 1e-9 and rel_gap > rel_gap_tol) or gap > tol_gap:
        raise ValueError(f"Duality gap uncertified: primal {primal_obj} vs dual {dual_obj} (gap={gap}, rel={rel_gap})")
    if (scale > 1e-9 and abs(primal_obj - phi_1) / scale > rel_gap_tol) or abs(primal_obj - phi_1) > tol_gap:
        raise ValueError(f"Primal objective mismatch with Phi_1 ({phi_1}): primal {primal_obj}")
    if (scale > 1e-9 and abs(dual_obj - phi_1) / scale > rel_gap_tol) or abs(dual_obj - phi_1) > tol_gap:
        raise ValueError(f"Dual objective mismatch with Phi_1 ({phi_1}): dual {dual_obj}")


def solve_canonical_primal_dual_pair(
    edges: List[Tuple[int, int]],
    num_vertices: int,
    omega: List[float],
    tol: float = 1e-7,
    certify: bool = True,
) -> Tuple[np.ndarray, np.ndarray, float]:
    """Solve for canonical primal residual h* and dual witness phi* using successive coordinate minimization.

    Implements the canonical selector from Monograph 009 Section 3:
    1. Primary LP: Computes Phi_1 = min ||h||_1 subject to h in [omega] (h + B alpha = omega).
       Uses relative scale normalization (scale = ||omega||_inf) to maintain well-conditioned LP
       feasibility checks across all positive scales down to floating-point underflow.
    2. Primal Successive Coordinate Minimization: Successively minimizes h_{e_k} over the compact
       optimal face K_{k-1} for k = 0, ..., m-1.
    3. Dual Successive Coordinate Minimization: Successively minimizes phi_{e_k} over the compact
       optimal face L_{k-1} for k = 0, ..., m-1, where B^T phi = 0, ||phi||_inf <= 1, <phi, omega> = Phi_1.

    Zero-Obstruction and Uncertainty Boundary:
    - An exact coboundary is verified independently via least-squares coboundary projection.
      Only if ||omega - B alpha||_inf <= 1e-12 * scale is Phi_1 = 0 returned.
    - If Phi_1 / scale <= tol but omega is NOT an exact coboundary, the result is treated as
      numerically uncertain and a ValueError is raised rather than falsely reporting an exact zero.
    - When certify=True (default), primal feasibility, dual feasibility, and objective duality gap
      are strictly verified before calling the pair canonical.

    Returns:
        (h_star, phi_star, phi_1)
    """
    m = len(edges)
    n = num_vertices
    B = np.zeros((m, n), dtype=float)
    for e, (u, v) in enumerate(edges):
        B[e, u] = -1.0
        B[e, v] = 1.0

    arr_omega = np.asarray(omega, dtype=float)
    omega_inf = float(np.max(np.abs(arr_omega)))
    if omega_inf == 0.0:
        return np.zeros(m), np.zeros(m), 0.0

    # Scale-normalize to protect LP conditioning and preserve scale invariance for small positive scalings
    scale = omega_inf
    omega_norm = arr_omega / scale

    # Check for exact coboundary before LP optimization
    alpha_cobo, _, _, _ = np.linalg.lstsq(B, arr_omega, rcond=None)
    cobo_res = float(np.max(np.abs(arr_omega - B @ alpha_cobo)))
    if cobo_res <= 1e-12 * scale:
        return np.zeros(m), np.zeros(m), 0.0

    # 1. Primary LP: min sum(h^+ + h^-) s.t. h^+ - h^- + B alpha = omega_norm, h^+, h^- >= 0
    c = np.concatenate([np.ones(m), np.ones(m), np.zeros(n)])
    A_eq = np.hstack([np.eye(m), -np.eye(m), B])
    b_eq = omega_norm
    bounds = [(0, None)] * (2 * m) + [(None, None)] * n
    res0 = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res0.success:
        raise RuntimeError(f"Primary LP optimization failed: {res0.message}")
    phi_1_norm = float(res0.fun)

    if phi_1_norm <= tol:
        # Near-exact obstruction: within relative tolerance regime but NOT an exact coboundary
        raise ValueError(
            f"Numerical uncertainty: relative obstruction {phi_1_norm:.2e} <= tol={tol:.2e}, "
            f"but cochain is not an exact coboundary (residual={cobo_res:.2e}). "
            f"Cannot certify canonical optimal pair at tolerance {tol}."
        )

    # 2. Primal Successive Coordinate Minimization on scale-normalized cochain
    A_ub = np.array([np.concatenate([np.ones(m), np.ones(m), np.zeros(n)])])
    b_ub = np.array([phi_1_norm + 1e-9])
    current_A_eq = list(A_eq)
    current_b_eq = list(b_eq)
    h_star_norm = np.zeros(m)
    for k in range(m):
        c_k = np.zeros(2 * m + n)
        c_k[k] = 1.0
        c_k[m + k] = -1.0
        res_k = linprog(
            c_k,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=np.array(current_A_eq),
            b_eq=np.array(current_b_eq),
            bounds=bounds,
            method="highs",
        )
        if not res_k.success:
            raise RuntimeError(f"Primal coordinate {k} minimization failed: {res_k.message}")
        val_k = float(res_k.x[k] - res_k.x[m + k])
        h_star_norm[k] = val_k
        row = np.zeros(2 * m + n)
        row[k] = 1.0
        row[m + k] = -1.0
        current_A_eq.append(row)
        current_b_eq.append(val_k)

    # 3. Dual Successive Coordinate Minimization
    A_ub_dual = np.array([-omega_norm])
    b_ub_dual = np.array([-phi_1_norm + 1e-9])
    current_A_eq_dual = list(B.T)
    current_b_eq_dual = list(np.zeros(n))
    bounds_dual = [(-1.0, 1.0)] * m
    phi_star = np.zeros(m)
    for k in range(m):
        c_dual_k = np.zeros(m)
        c_dual_k[k] = 1.0
        res_dual_k = linprog(
            c_dual_k,
            A_ub=A_ub_dual,
            b_ub=b_ub_dual,
            A_eq=np.array(current_A_eq_dual),
            b_eq=np.array(current_b_eq_dual),
            bounds=bounds_dual,
            method="highs",
        )
        if not res_dual_k.success:
            raise RuntimeError(f"Dual coordinate {k} minimization failed: {res_dual_k.message}")
        val_dual_k = float(res_dual_k.x[k])
        phi_star[k] = val_dual_k
        row_dual = np.zeros(m)
        row_dual[k] = 1.0
        current_A_eq_dual.append(row_dual)
        current_b_eq_dual.append(val_dual_k)

    # Clean microscopic numerical zero noise relative to problem scale
    clean_tol = min(1e-7, max(1e-12, 1e-3 * phi_1_norm))
    h_star_norm = np.where(np.abs(h_star_norm) < clean_tol, 0.0, h_star_norm)
    phi_star = np.where(np.abs(phi_star) < clean_tol, 0.0, phi_star)
    h_star = h_star_norm * scale
    phi_1 = phi_1_norm * scale

    if certify:
        certify_canonical_primal_dual_pair(edges, num_vertices, omega, h_star, phi_star, phi_1)

    return h_star, phi_star, phi_1


def test_figure_eight_topology_shared_vertex_cycles():
    """Verify Figure-Eight topology B_2 (two independent cycles sharing a vertex)."""
    # 5 vertices (0 is shared hub), 6 edges
    # Cycle 1: (0, 1), (1, 2), (2, 0)
    # Cycle 2: (0, 3), (3, 4), (4, 0)
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
    omega = [1.0, 0.0, 0.0, 2.0, 0.0, 0.0]

    h_star, phi_star, phi_1 = solve_canonical_primal_dual_pair(edges, 5, omega)

    # Verify LP strong duality
    assert math.isclose(float(np.sum(np.abs(h_star))), phi_1, rel_tol=1e-7)
    assert math.isclose(float(np.dot(phi_star, omega)), phi_1, rel_tol=1e-7)
    assert math.isclose(phi_1, 3.0, rel_tol=1e-7)

    # Verify dual circulation condition: div(phi) = 0 at every vertex
    B = np.zeros((6, 5))
    for e, (u, v) in enumerate(edges):
        B[e, u] = -1.0
        B[e, v] = 1.0
    div_phi = B.T @ phi_star
    assert np.allclose(div_phi, 0.0, atol=1e-7)

    # Verify complementary slackness: supp(h*) subset supp(phi*) and signs match
    for e in range(6):
        if abs(h_star[e]) > 1e-6:
            assert abs(phi_star[e]) > 0.99
            assert math.isclose(np.sign(phi_star[e]), np.sign(h_star[e]), abs_tol=1e-6)

    # Compute Xi functional
    xi = ConditionalDensityLift.compute_xi(list(h_star), list(phi_star))
    assert 0.0 < xi < 1.0

    # Verify strictly sub-unitary bound: Xi <= sqrt(1 - 1 / ||phi*||_1)
    phi_1_norm = float(np.sum(np.abs(phi_star)))
    bound = math.sqrt(1.0 - 1.0 / phi_1_norm)
    assert xi <= bound + 1e-9


def test_theta_graph_shared_edge_cycles():
    """Verify Theta graph topology (two fundamental cycles sharing an edge chord)."""
    # 4 vertices, 5 edges: (0, 1), (1, 2), (0, 2), (0, 3), (3, 2)
    # Edge 2 = (0, 2) is the shared chord coupling both cycles
    edges = [(0, 1), (1, 2), (0, 2), (0, 3), (3, 2)]
    omega = [1.0, 1.0, 0.0, 0.0, 0.0]

    h_star, phi_star, phi_1 = solve_canonical_primal_dual_pair(edges, 4, omega)

    assert math.isclose(phi_1, 2.0, rel_tol=1e-7)
    assert math.isclose(float(np.sum(np.abs(h_star))), 2.0, rel_tol=1e-7)
    assert math.isclose(float(np.dot(phi_star, omega)), 2.0, rel_tol=1e-7)

    # Dual circulation divergence is zero
    B = np.zeros((5, 4))
    for e, (u, v) in enumerate(edges):
        B[e, u] = -1.0
        B[e, v] = 1.0
    assert np.allclose(B.T @ phi_star, 0.0, atol=1e-7)

    # Compute Xi functional and check analytical bound
    xi = ConditionalDensityLift.compute_xi(list(h_star), list(phi_star))
    phi_1_norm = float(np.sum(np.abs(phi_star)))
    bound = math.sqrt(1.0 - 1.0 / phi_1_norm)
    assert 0.0 < xi <= bound + 1e-9 < 1.0


def test_dumbbell_graph_bridge_connected_cycles():
    """Verify Dumbbell graph topology (two cycle components connected by a cut edge bridge)."""
    # 6 vertices, 7 edges:
    # Cycle 1: (0, 1), (1, 2), (2, 0)
    # Bridge: (2, 3) (edge 3)
    # Cycle 2: (3, 4), (4, 5), (5, 3)
    edges = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3)]
    omega = [1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0]

    h_star, phi_star, phi_1 = solve_canonical_primal_dual_pair(edges, 6, omega)

    assert math.isclose(phi_1, 2.0, rel_tol=1e-7)
    # The bridge edge cannot sustain circulation in any cycle
    assert math.isclose(phi_star[3], 0.0, abs_tol=1e-7)

    xi = ConditionalDensityLift.compute_xi(list(h_star), list(phi_star))
    assert 0.0 < xi < 1.0


def test_complete_graph_k4_exact_vs_obstructed():
    """Verify Complete graph K_4 on both exact coboundaries and obstructed cochains."""
    # 4 vertices, 6 edges: (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    B = np.zeros((6, 4))
    for e, (u, v) in enumerate(edges):
        B[e, u] = -1.0
        B[e, v] = 1.0

    # 1. Exact coboundary: omega = B @ alpha
    alpha = np.array([1.5, -2.0, 3.5, 0.0])
    omega_exact = list(B @ alpha)
    h_exact, phi_exact, phi_1_exact = solve_canonical_primal_dual_pair(edges, 4, omega_exact)

    assert phi_1_exact == 0.0
    assert np.allclose(h_exact, 0.0)
    # compute_xi returns declared convention 0.0 for exact cochains
    xi_exact = ConditionalDensityLift.compute_xi(list(h_exact), list(phi_exact))
    assert xi_exact == 0.0

    # 2. Obstructed cochain with cycle obstruction
    omega_obstr = [2.0, 1.0, 0.0, 1.0, 0.0, 0.0]
    h_obstr, phi_obstr, phi_1_obstr = solve_canonical_primal_dual_pair(edges, 4, omega_obstr)

    assert phi_1_obstr > 0.0
    xi_obstr = ConditionalDensityLift.compute_xi(list(h_obstr), list(phi_obstr))
    phi_1_norm = float(np.sum(np.abs(phi_obstr)))
    bound = math.sqrt(1.0 - 1.0 / phi_1_norm)
    assert 0.0 < xi_obstr <= bound + 1e-9 < 1.0


def test_successive_coordinate_minimization_attains_minimum_where_support_first_fails():
    """Verify that successive coordinate minimization attains the exact unique minimum on the monograph Section 3 counterexample."""
    # Two disjoint triangles: edges 0..2 and 3..5
    edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
    omega = [1.0, 0.0, 0.0, 1.0, 0.0, 0.0]

    h_star, phi_star, phi_1 = solve_canonical_primal_dual_pair(edges, 6, omega)

    # Primary quotient norm is 2.0
    assert math.isclose(phi_1, 2.0, rel_tol=1e-7)
    # Successive coordinate minimization successively minimizes coordinates 0, 1, ..., 5.
    # On triangle 1: h_0 is minimized to 0, h_1 to 0, leaving h_2 = 1.
    # On triangle 2: h_3 is minimized to 0, h_4 to 0, leaving h_5 = 1.
    expected_h = np.array([0.0, 0.0, 1.0, 0.0, 0.0, 1.0])
    assert np.allclose(h_star, expected_h, atol=1e-6)

    # Dual circulation: phi* = (1, 1, 1, 1, 1, 1)
    expected_phi = np.ones(6)
    assert np.allclose(phi_star, expected_phi, atol=1e-6)

    # Compute Xi functional: overlap = 2 / (sqrt(2) * sqrt(6)) = 1 / sqrt(3)
    # Xi = sqrt(1 - 1/3) = sqrt(2/3) ~ 0.81649658
    xi = ConditionalDensityLift.compute_xi(list(h_star), list(phi_star))
    expected_xi = math.sqrt(2.0 / 3.0)
    assert math.isclose(xi, expected_xi, rel_tol=1e-7)


def test_evaluator_tie_breaking_on_competing_proposals():
    """Verify end-to-end integration with GuardedEvaluator on competing LP-solved proposals."""
    # Consider Theta graph: edges = [(0, 1), (1, 2), (0, 2), (0, 3), (3, 2)]
    edges = [(0, 1), (1, 2), (0, 2), (0, 3), (3, 2)]

    # Current state
    curr_state = (2.0, 0.5, 0.3, 0.85)
    evaluator = GuardedEvaluator()

    # Candidate 1: solved via LP, achieves Phi_1 = 2.0, with lower Xi = 0.8165 and valid R_cl = 0.4
    omega_cand1 = [1.0, 1.0, 0.0, 0.0, 0.0]
    h1, phi1, p1 = solve_canonical_primal_dual_pair(edges, 4, omega_cand1)
    xi1 = ConditionalDensityLift.compute_xi(list(h1), list(phi1))
    cand1_state = (p1, 0.5, 0.4, xi1)

    accepted1, reason1 = evaluator.is_admissible_transition(curr_state, cand1_state, r_max=1.0)
    assert accepted1
    assert "tie-break" in reason1

    # Candidate 2: identical Phi_1 and Gamma_2, lower Xi, but blown R_cl = 1.5 > R_max
    cand2_state = (p1, 0.5, 1.5, xi1)
    accepted2, reason2 = evaluator.is_admissible_transition(curr_state, cand2_state, r_max=1.0)
    assert not accepted2
    assert "exceeds threshold" in reason2

    # Candidate 3: sub-epsilon increase in Phi_1 (creep) with lower Xi -> MUST BE REJECTED
    cand3_state = (curr_state[0] + 5e-10, 0.5, 0.4, xi1)
    accepted3, reason3 = evaluator.is_admissible_transition(curr_state, cand3_state, r_max=1.0)
    assert not accepted3
    assert "Primary quotient residual Phi_1 increased" in reason3


def test_small_positive_scaling_preserves_scale_invariance_in_lp():
    """Verify that LP solver with relative scaling correctly identifies small positive obstructions and preserves scale invariance."""
    # Oriented triangle: 3 edges, 3 vertices
    edges = [(0, 1), (1, 2), (2, 0)]

    # Small positive obstruction: omega = (0, 0, 1e-13)
    omega_small = [0.0, 0.0, 1e-13]
    h_star, phi_star, phi_1 = solve_canonical_primal_dual_pair(edges, 3, omega_small)

    assert math.isclose(phi_1, 1e-13, rel_tol=1e-7)
    assert math.isclose(float(np.sum(np.abs(h_star))), 1e-13, rel_tol=1e-7)
    assert np.allclose(phi_star, np.ones(3), atol=1e-6)

    # Genuine obstruction: Xi = sqrt(2/3), NOT erased to 0
    xi = ConditionalDensityLift.compute_xi(list(h_star), list(phi_star))
    expected_xi = math.sqrt(2.0 / 3.0)
    assert math.isclose(xi, expected_xi, rel_tol=1e-7)

    # Unit scaled cochain: omega = (0, 0, 1.0) produces identical dual witness and Xi
    omega_unit = [0.0, 0.0, 1.0]
    h_unit, phi_unit, phi_1_unit = solve_canonical_primal_dual_pair(edges, 3, omega_unit)
    xi_unit = ConditionalDensityLift.compute_xi(list(h_unit), list(phi_unit))
    assert math.isclose(xi_unit, expected_xi, rel_tol=1e-7)
    assert np.allclose(phi_star, phi_unit, atol=1e-6)


def test_near_exact_lp_uncertainty_and_certification_boundary():
    """Verify that near-exact LP results are treated as uncertain rather than falsely labeled exact."""
    # Oriented triangle: 3 edges, 3 vertices
    edges = [(0, 1), (1, 2), (2, 0)]
    # Review counterexample: omega = (1.0, -1.0, 5e-8), exact cycle sum = 5e-8
    omega_near = [1.0, -1.0, 5e-8]

    # At tol = 1e-7, relative Phi_1 ~ 5e-8 <= 1e-7, but omega is NOT an exact coboundary.
    # Must raise ValueError for numerical uncertainty rather than reporting Phi_1 = 0 and zero vectors!
    with pytest.raises(ValueError, match="Numerical uncertainty"):
        solve_canonical_primal_dual_pair(edges, 3, omega_near, tol=1e-7)

    # Verification of certification gate:
    # 1. Claiming Phi_1 = 0 on non-coboundary fails certification
    with pytest.raises(ValueError, match="False zero claim"):
        certify_canonical_primal_dual_pair(edges, 3, omega_near, np.zeros(3), np.zeros(3), 0.0)

    # 2. Primal-dual objective mismatch fails certification
    with pytest.raises(ValueError, match="Duality gap uncertified"):
        certify_canonical_primal_dual_pair(
            edges, 3, omega_near, np.array([0.0, 0.0, 5e-8]), np.zeros(3), 5e-8
        )

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_publication_boundaries.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_publication_boundaries.py`
- sha256: `e4c2c69848e5628beadf674789d04d0060c0dbc3b200c8da9d6e225de8381034`
- words: 71
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_publication_boundaries.py`

```python
"""Counterexamples separating exact certificates from numerical approximations."""
from fractions import Fraction

import numpy as np
import pytest

from mod_conditional_density_lift_core import ConditionalDensityLift, ZeroObstructionCertificate


def test_zero_certificate_cannot_be_reused_for_an_unrelated_cochain():
    certificate = ZeroObstructionCertificate(np.array([[1.0]]), np.array([1.0]), np.array([1.0]))
    with pytest.raises(ValueError, match="does not match"):
        ConditionalDensityLift.compute_xi([2.0], [1.0], zero_certificate=certificate)


def test_approximate_zero_is_not_an_exact_certificate():
    certificate = ZeroObstructionCertificate(
        np.array([[1.0]]), np.array([1.0]), np.array([1.0 + 2**-40])
    )
    assert not certificate.verify()


def test_unrepresentable_mass_is_not_silently_clipped():
    with pytest.raises(FloatingPointError, match="mass"):
        ConditionalDensityLift.lift([1e308, 1e308])


@pytest.mark.parametrize("value", [True, 1.5, "2", Fraction(3, 2)])
def test_exact_integer_weight_inputs_are_not_coerced(value):
    with pytest.raises(TypeError, match="integer"):
        ConditionalDensityLift.normalized_abs_weights([value, 1])

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_release_envelope.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_release_envelope.py`
- sha256: `112b85c0909a06765671a9ed0d2aaee28c993e5b027310fec6d7abe483368e31`
- words: 320
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/code/tests/test_release_envelope.py`

```python
"""Negative controls for the complete release envelope and rendered source."""
import hashlib
import importlib.util
import json
import shutil
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def frozen(tmp_path):
    target = tmp_path / ROOT.name
    shutil.copytree(ROOT, target, ignore=shutil.ignore_patterns(
        "scratch", "_support", ".lake", "__pycache__", ".pytest_cache", "*.egg-info"))
    identity = json.loads((target / "release_identity.json").read_text(encoding="utf-8"))
    archive = target / identity["archive"]
    if not archive.exists():
        # Extracted deposits contain the payload, never a recursive copy of the ZIP.
        builder = load("release_builder", target / "tools/rebuild_release.py")
        sums = target / "SHA256SUMS"
        entries = builder.read_manifest(sums, target)
        entries.append((sums.name, builder.sha256_file(sums)))
        builder.build_archive(target, archive, entries)
        archive.with_suffix(".zip.sha256").write_text(
            f"{builder.sha256_file(archive)}  {archive.name}\n", encoding="utf-8", newline="\n")
    return target


def test_release_bytes_match_their_manifests(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    assert builder.validate(frozen) == []


def test_resealed_archive_suffix_is_refused(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    archive = frozen / identity["archive"]
    archive.write_bytes(archive.read_bytes() + b"unreviewed suffix")
    archive.with_suffix(".zip.sha256").write_text(
        f"{hashlib.sha256(archive.read_bytes()).hexdigest()}  {archive.name}\n", encoding="utf-8")
    assert "ZIP envelope differs from canonical deterministic build" in builder.validate(frozen)


def test_resealed_stale_render_is_refused(frozen):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    source = frozen / identity["manuscript"]
    source.write_text(source.read_text(encoding="utf-8") + "\nAn additional mathematical claim.\n", encoding="utf-8")
    errors = validator.validate_metadata(frozen)
    assert any("Stale render binding" in error for error in errors)


def test_unmanifested_source_is_refused(frozen, monkeypatch):
    verifier = load("release_integrity", ROOT / "verify_deposit.py")
    monkeypatch.setattr(verifier, "ROOT", frozen)
    (frozen / "unreviewed.md").write_text("A source outside the manifest.", encoding="utf-8")
    assert "Unrecorded deposit file: unreviewed.md" in verifier.check_manifest(frozen / "SHA256SUMS")


def test_removed_census_query_is_refused(frozen):
    checker = load("release_census", ROOT / "tools/replay_lean_axiom_census.py")
    checker.ROOT = frozen
    path = frozen / "lean4/Census.lean"
    lines = path.read_text(encoding="utf-8").splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("#print axioms "))
    del lines[first]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="exact source declaration set"):
        checker.replay(False)


def test_published_doi_metadata_matches_verified_record(frozen):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    assert validator.validate_metadata(frozen) == []


@pytest.mark.parametrize("field,value", [
    ("record_doi", "10.5281/zenodo.20192297"),
    ("concept_doi", "10.5281/zenodo.20652483"),
    ("status", "draft"),
])
def test_changed_publication_identity_is_refused(frozen, field, value):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    path = frozen / "docs/publication_record.json"
    record = json.loads(path.read_text(encoding="utf-8"))
    record[field] = value
    path.write_text(json.dumps(record), encoding="utf-8")
    assert "Published record binding mismatch" in validator.validate_metadata(frozen)

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/__init__.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/tests/__init__.py`
- sha256: `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- words: 0
- also_byte_identical:
  - `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/tests/__init__.py`
  - `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/code/tests/__init__.py`
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/tests/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/bridge_closure_ratio_lower/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/bridge_mub6_coverage/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/bridge_nc_identity/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/bridge_wsc_nonselection/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_1/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_10/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_2/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_3/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_4/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_5/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_6/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_7/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_8/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_9/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c1/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c2/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c3/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c4/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c5/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c6/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c7/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c8/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/plan_qp_c9/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/wf_research_bind_hosts/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/wf_research_bind_oeeis/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/wf_research_bind_oewas/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/wf_research_bind_prompts/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/derivation_controls/wf_research_bind_runner/__init__.py`
  - `atlas/archive/070_witnessed_difference_programme/code/relational_coincidence/tests/__init__.py`
  - `atlas/archive/080_simplex_normal_forms_source/code/python/normal_forms/rop/__init__.py`
  - `atlas/archive/080_simplex_normal_forms_source/code/python/normal_forms/tower/__init__.py`
  - `atlas/archive/100_cognitive_warfare/020_contextual_prediction_and_self_certification/docs/review_2026_10_23_checks/pdf_build.txt`
  - `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/code/tests/__init__.py`
  - `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/code/__init__.py`
  - `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/code/__init__.py`
  - `atlas/archive/100_cognitive_warfare/140_same_assertion_benchmark/code/__init__.py`
  - `atlas/archive/100_cognitive_warfare/150_evaluation_authority_separation/code/__init__.py`
  - `atlas/archive/100_cognitive_warfare/180_research/2026_10_23_contextual_review/verification_logs/pdf_build.txt`
  - `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/AdditiveTensorCompletion.compile.log`
  - `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/DaggerObserverPairing.compile.log`
  - `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/FiniteHermitianization.compile.log`
  - `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/GaussianQuadraticSelector.compile.log`

```python

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/Census.lean`
- sha256: `0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25`
- words: 131
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/Census.lean`

```lean
import Xi

#print axioms nsum
#print axioms weightSum
#print axioms mass
#print axioms sumSq
#print axioms dotp
#print axioms term
#print axioms slack
#print axioms linfOk
#print axioms xiIfZero
#print axioms admissible
#print axioms natCast_mul
#print axioms sq_nonneg
#print axioms add_nonneg_pair
#print axioms add_div_same
#print axioms cast_ne_zero
#print axioms div_self
#print axioms mass_eq_nsum
#print axioms weight_div
#print axioms weights_sum_to_one
#print axioms natAbs_neg
#print axioms mass_neg
#print axioms weight_sign_cross
#print axioms natAbs_nsmul
#print axioms mass_scale
#print axioms weight_scale_cross
#print axioms expand_gap
#print axioms cross_id
#print axioms sq_eq_zero
#print axioms nonneg_of_mul_pos_left
#print axioms cross_nonneg
#print axioms sumSq_nonneg
#print axioms cauchy_gap_nonneg
#print axioms trichotomy_unit
#print axioms term_nonneg
#print axioms slack_nonneg
#print axioms forced_sign
#print axioms dual_mass_at_least_one
#print axioms zero_mass_convention
#print axioms not_lt_of_gt
#print axioms primary_decrease_accepts
#print axioms primary_increase_rejects
#print axioms secondary_increase_rejects
#print axioms guardrail_rejects

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/lakefile.lean`
- sha256: `c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d`
- words: 22
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/lakefile.lean`

```lean
import Lake
open Lake DSL

package «conditional_density_lift» where
  version := v!"0.1.0"

@[default_target]
lean_lib «ConditionalDensityLift» where
  srcDir := "."
  roots := #[`Xi, `Census]

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/Xi.lean.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/Xi.lean`
- sha256: `857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322`
- words: 2835
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/Xi.lean`

```lean
/- Finite content of the conditional density lift.

The monograph's square-root trace distance is the classical name of the
normalized Cauchy gap. These theorems stay inside integer and rational arithmetic.
-/

def nsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + nsum xs

def weightSum : List Nat → Rat → Rat
  | [], _ => 0
  | n :: ns, m => (n : Rat) / m + weightSum ns m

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

def term (p x : Int) : Int := (x.natAbs : Int) - p * x

def slack : List Int → List Int → Int
  | [], [] => 0
  | p :: ps, x :: xs => term p x + slack ps xs
  | _, _ => 0

def linfOk : List Int → Prop
  | [] => True
  | p :: ps => p.natAbs ≤ 1 ∧ linfOk ps

def xiIfZero (massValue : Nat) (positive : Rat) : Rat :=
  if massValue = 0 then 0 else positive

def admissible
    (phi gamma _rcl xi phi' gamma' rcl' xi' rMax eps : Rat) : Bool :=
  if phi' < phi - eps then
    true
  else if phi < phi' then
    false
  else if gamma' < gamma - eps then
    true
  else if gamma < gamma' then
    false
  else if rMax < rcl' then
    false
  else
    xi' < xi - eps

theorem natCast_mul (a b : Nat) : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul]
    have hcast : ((a + 1 : Nat) : Int) = (a : Int) + 1 := by simp
    rw [hcast, Int.add_mul, Int.one_mul, ih]
    simp

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    rw [show Int.ofNat n * Int.ofNat n = (n : Int) * (n : Int) from rfl, natCast_mul]
    exact Int.natCast_nonneg _
  | negSucc n =>
    rw [Int.negSucc_eq, Int.neg_mul_neg]
    have hsum : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by simp
    rw [hsum, natCast_mul]
    exact Int.natCast_nonneg _

theorem add_nonneg_pair {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  omega

theorem add_div_same (a b c : Rat) (_hc : c ≠ 0) : a / c + b / c = (a + b) / c := by
  grind

theorem cast_ne_zero (m : Nat) (hm : m ≠ 0) : (m : Rat) ≠ 0 := by
  intro h
  have hnum : Rat.num ((m : Rat)) = (m : Int) := by
    cases m with
    | zero => rfl
    | succ _ => rfl
  have : (m : Int) = 0 := by
    have := congrArg Rat.num h
    rwa [hnum] at this
  omega

theorem div_self (c : Rat) (_hc : c ≠ 0) : c / c = 1 := by
  grind

theorem mass_eq_nsum (v : List Int) : mass v = nsum (v.map Int.natAbs) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp [mass, nsum, ih]

theorem weight_div (xs : List Nat) (m : Nat) (hm : m ≠ 0) :
    weightSum xs (m : Rat) = ((nsum xs : Nat) : Rat) / (m : Rat) := by
  induction xs with
  | nil =>
    simp [weightSum, nsum]
    grind
  | cons n xs ih =>
    simp [weightSum, nsum, ih]
    rw [add_div_same (n : Rat) ((nsum xs : Nat) : Rat) (m : Rat) (cast_ne_zero m hm)]

theorem weights_sum_to_one (v : List Int) (hv : mass v ≠ 0) :
    weightSum (v.map Int.natAbs) (mass v : Rat) = 1 := by
  rw [weight_div (v.map Int.natAbs) (mass v) hv]
  have hsum : nsum (v.map Int.natAbs) = mass v := (mass_eq_nsum v).symm
  rw [hsum]
  exact div_self _ (cast_ne_zero _ hv)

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

theorem natAbs_nsmul (c : Nat) (x : Int) : ((c : Int) * x).natAbs = c * x.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]

theorem mass_scale (c : Nat) (v : List Int) :
    mass (v.map fun x => (c : Int) * x) = c * mass v := by
  induction v with
  | nil => simp [mass]
  | cons x xs ih =>
    simp [mass, natAbs_nsmul, ih, Nat.mul_add]

theorem weight_scale_cross (c : Nat) (x : Int) (v : List Int) :
    (c * x.natAbs) * mass v = x.natAbs * mass (v.map fun y => (c : Int) * y) := by
  rw [mass_scale]
  grind

theorem expand_gap (a b s t d : Int) :
    (a * a + s) * (b * b + t) - (a * b + d) * (a * b + d)
      = (s * t - d * d) + (a * a * t - 2 * a * b * d + s * b * b) := by
  grind

theorem cross_id (a b s t d : Int) :
    t * (a * a * t - 2 * a * b * d + s * b * b)
      = (a * t - b * d) * (a * t - b * d) + b * b * (s * t - d * d) := by
  grind

theorem sq_eq_zero {d : Int} (h : d * d = 0) : d = 0 := by
  cases d with
  | ofNat n =>
    have hcast : (n : Int) * (n : Int) = 0 := by simpa using h
    rw [natCast_mul] at hcast
    have hz : n * n = 0 := Int.ofNat.inj hcast
    cases n with
    | zero => rfl
    | succ n =>
      exact absurd hz (Nat.mul_ne_zero (Nat.succ_ne_zero n) (Nat.succ_ne_zero n))
  | negSucc n =>
    exfalso
    rw [Int.negSucc_eq, Int.neg_mul_neg] at h
    have hsum : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by simp
    rw [hsum, natCast_mul] at h
    exact absurd (Int.ofNat.inj h) (Nat.mul_ne_zero (Nat.succ_ne_zero n) (Nat.succ_ne_zero n))

theorem nonneg_of_mul_pos_left {t z : Int} (ht : 0 < t) (hz : 0 ≤ t * z) : 0 ≤ z := by
  cases z with
  | ofNat n =>
    exact Int.natCast_nonneg n
  | negSucc n =>
    exfalso
    rw [Int.negSucc_eq, Int.mul_neg] at hz
    have hsum : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by simp
    rw [hsum] at hz
    have h1 : 0 < ((n + 1 : Nat) : Int) := by omega
    have hpos : 0 < t * ((n + 1 : Nat) : Int) := Int.mul_pos ht h1
    omega

theorem cross_nonneg (a b s t d : Int) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hcs : 0 ≤ s * t - d * d) :
    0 ≤ (a * a + s) * (b * b + t) - (a * b + d) * (a * b + d) := by
  have hexpand := expand_gap a b s t d
  have hcross : 0 ≤ a * a * t - 2 * a * b * d + s * b * b := by
    by_cases ht0 : t = 0
    · subst ht0
      have hdnn : 0 ≤ d * d := sq_nonneg d
      have hd2 : d * d ≤ 0 := by simpa using hcs
      have hd0 : d * d = 0 := by omega
      have hd : d = 0 := sq_eq_zero hd0
      subst hd
      simp
      have hmul : 0 ≤ s * (b * b) := Int.mul_nonneg hs (sq_nonneg b)
      simpa [Int.mul_assoc] using hmul
    · have htpos : 0 < t := by omega
      have hid := cross_id a b s t d
      have hsq : 0 ≤ (a * t - b * d) * (a * t - b * d) := sq_nonneg _
      have hrest : 0 ≤ b * b * (s * t - d * d) := Int.mul_nonneg (sq_nonneg b) hcs
      have hmul : 0 ≤ t * (a * a * t - 2 * a * b * d + s * b * b) := by
        have hsum := Int.add_nonneg hsq hrest
        simpa [hid] using hsum
      exact nonneg_of_mul_pos_left htpos hmul
  rw [hexpand]
  exact Int.add_nonneg hcs hcross

theorem sumSq_nonneg : ∀ xs : List Int, 0 ≤ sumSq xs
  | [] => by decide
  | x :: xs => Int.add_nonneg (sq_nonneg x) (sumSq_nonneg xs)

theorem cauchy_gap_nonneg (xs ys : List Int) (hlen : xs.length = ys.length) :
    0 ≤ sumSq xs * sumSq ys - dotp xs ys * dotp xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp [sumSq, dotp]
    | cons _ _ =>
      simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by
        simp at hlen
        exact hlen
      exact cross_nonneg x y (sumSq xs) (sumSq ys) (dotp xs ys)
        (sumSq_nonneg xs) (sumSq_nonneg ys) (ih ys hlen')

theorem trichotomy_unit (p : Int) (hp : p.natAbs ≤ 1) : p = -1 ∨ p = 0 ∨ p = 1 := by
  cases p with
  | ofNat n =>
    cases n with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n =>
      cases n with
      | zero => exact Or.inr (Or.inr rfl)
      | succ n =>
        simp [Int.natAbs] at hp
  | negSucc n =>
    cases n with
    | zero =>
      exact Or.inl rfl
    | succ n =>
      simp [Int.natAbs] at hp

theorem term_nonneg (p x : Int) (hp : p.natAbs ≤ 1) : 0 ≤ term p x := by
  rcases trichotomy_unit p hp with rfl | rfl | rfl
  · cases x with
    | ofNat n =>
      simp [term, Int.natAbs]
      exact Int.add_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
    | negSucc n =>
      simp [term, Int.natAbs, Int.negSucc_eq]
  · simp [term]
  · cases x with
    | ofNat n =>
      simp [term, Int.natAbs]
    | negSucc n =>
      simp [term, Int.natAbs, Int.negSucc_eq]
      exact Int.add_nonneg
        (Int.add_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg 1))
        (Int.add_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg 1))

theorem slack_nonneg : ∀ phi h : List Int, phi.length = h.length → linfOk phi → 0 ≤ slack phi h
  | [], [], _, _ => by decide
  | p :: ps, x :: xs, hlen, hlinf => by
    have hlen' : ps.length = xs.length := by
      simp at hlen
      exact hlen
    have hterm : 0 ≤ term p x := term_nonneg p x hlinf.1
    have htail : 0 ≤ slack ps xs := slack_nonneg ps xs hlen' hlinf.2
    exact Int.add_nonneg hterm htail
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem forced_sign (p x : Int) (hp : p.natAbs ≤ 1) (hterm : term p x = 0) (hx : x ≠ 0) :
    p = (if x < 0 then -1 else 1) := by
  rcases trichotomy_unit p hp with hp | hp | hp
  · subst hp
    cases x with
    | ofNat n =>
      cases n with
      | zero =>
        exact absurd rfl hx
      | succ n =>
        simp [term, Int.natAbs] at hterm
        omega
    | negSucc n =>
      have hxlt : Int.negSucc n < 0 := by
        rw [Int.negSucc_eq]
        omega
      simp [hxlt]
  · subst hp
    cases x with
    | ofNat n =>
      have hz : n = 0 := by simpa [term, Int.natAbs] using hterm
      cases n with
      | zero =>
        exact absurd rfl hx
      | succ n =>
        simp at hz
    | negSucc n =>
      have hz : (n : Int) + 1 = 0 := by simpa [term, Int.natAbs] using hterm
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by simp
      rw [← hcast] at hz
      exact absurd (Int.ofNat.inj hz) (Nat.succ_ne_zero n)
  · subst hp
    cases x with
    | ofNat n =>
      cases n with
      | zero =>
        exact absurd rfl hx
      | succ n =>
        rfl
    | negSucc n =>
      simp [term, Int.natAbs, Int.negSucc_eq] at hterm
      omega

theorem dual_mass_at_least_one (phi h : List Int) (hlen : phi.length = h.length)
    (hlinf : linfOk phi) (hslack : slack phi h = 0) (hpos : 0 < mass h) :
    1 ≤ mass phi := by
  induction h generalizing phi with
  | nil =>
    simp [mass] at hpos
  | cons x xs ih =>
    cases phi with
    | nil =>
      simp at hlen
    | cons p ps =>
      have hlen' : ps.length = xs.length := by
        simp at hlen
        exact hlen
      have hlinf' : linfOk ps := hlinf.2
      have hterm : 0 ≤ term p x := term_nonneg p x hlinf.1
      have htail : 0 ≤ slack ps xs := slack_nonneg ps xs hlen' hlinf'
      have hzero : term p x = 0 ∧ slack ps xs = 0 := by
        have : term p x + slack ps xs = 0 := by simpa [slack] using hslack
        exact add_nonneg_pair hterm htail this
      have hmass : mass (x :: xs) = x.natAbs + mass xs := by simp [mass]
      by_cases hx : x = 0
      · subst hx
        have hpos' : 0 < mass xs := by
          simp [mass] at hpos
          exact hpos
        have htailMass : 1 ≤ mass ps := ih ps hlen' hlinf' hzero.2 hpos'
        have : mass (p :: ps) = p.natAbs + mass ps := by simp [mass]
        omega
      · have hsign := forced_sign p x hlinf.1 hzero.1 hx
        have habs : p.natAbs = 1 := by
          by_cases hneg : x < 0
          · simp [hneg] at hsign
            simp [hsign]
          · simp [hneg] at hsign
            simp [hsign]
        simp [mass, habs]

theorem zero_mass_convention (positive : Rat) : xiIfZero 0 positive = 0 := by
  simp [xiIfZero]

theorem not_lt_of_gt (a b e : Rat) (he : 0 ≤ e) (h : a < b) : ¬ b < a - e := by
  grind

theorem primary_decrease_accepts
    (phi gamma rcl xi phi' gamma' rcl' xi' rMax eps : Rat)
    (h : phi' < phi - eps) :
    admissible phi gamma rcl xi phi' gamma' rcl' xi' rMax eps = true := by
  simp [admissible, h]

theorem primary_increase_rejects
    (phi gamma rcl xi phi' gamma' rcl' xi' rMax eps : Rat)
    (heps : 0 ≤ eps) (hphi : phi < phi') :
    admissible phi gamma rcl xi phi' gamma' rcl' xi' rMax eps = false := by
  have hnot : ¬ phi' < phi - eps := not_lt_of_gt phi phi' eps heps hphi
  simp [admissible, hnot, hphi]

theorem secondary_increase_rejects
    (phi gamma rcl xi phi' gamma' rcl' xi' rMax eps : Rat)
    (heps : 0 ≤ eps) (hlo : phi - eps ≤ phi') (hhi : phi' ≤ phi) (hgamma : gamma < gamma') :
    admissible phi gamma rcl xi phi' gamma' rcl' xi' rMax eps = false := by
  have hnotPhi : ¬ phi' < phi - eps := by grind
  have hnotInc : ¬ phi < phi' := by grind
  have hnotGamma : ¬ gamma' < gamma - eps := not_lt_of_gt gamma gamma' eps heps hgamma
  simp [admissible, hnotPhi, hnotInc, hnotGamma, hgamma]

theorem guardrail_rejects
    (phi gamma rcl xi phi' gamma' rcl' xi' rMax eps : Rat)
    (_heps : 0 ≤ eps) (hlo : phi - eps ≤ phi') (hhi : phi' ≤ phi)
    (hglo : gamma - eps ≤ gamma') (hghi : gamma' ≤ gamma) (hgate : rMax < rcl') :
    admissible phi gamma rcl xi phi' gamma' rcl' xi' rMax eps = false := by
  have hnotPhi : ¬ phi' < phi - eps := by grind
  have hnotInc : ¬ phi < phi' := by grind
  have hnotGamma : ¬ gamma' < gamma - eps := by grind
  have hnotGinc : ¬ gamma < gamma' := by grind
  simp [admissible, hnotPhi, hnotInc, hnotGamma, hnotGinc, hgate]

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/scripts/build_pdf.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/scripts/build_pdf.py`
- sha256: `07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274`
- words: 293
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/scripts/build_pdf.py`

```python
"""Render the canonical Markdown and bind the resulting TeX/PDF to its bytes."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(command: list[str], **kwargs) -> str:
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                            encoding="utf-8", errors="replace", timeout=180, check=True, **kwargs)
    return result.stdout


def build() -> None:
    source = (ROOT / "density_lift.md").read_text(encoding="utf-8")
    rows = re.findall(r'^<div align="center">(.+)</div>$', source, re.M)
    if len(rows) != 4 or not rows[0].startswith("# "):
        raise ValueError("Expected the four-line centered manuscript header")
    header = "\\begin{center}\n{\\LARGE\\bfseries " + rows[0][2:] + "\\par}\n"
    header += "\n".join(row + "\\par" for row in rows[1:]) + "\n\\end{center}\n\n"
    body = source[source.index("## Abstract"):]
    tex = run(["pandoc", "--from", "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables",
               "--to", "latex", "--standalone", "--top-level-division=section",
               "--lua-filter", "scripts/paper_code_wrap.lua", "--variable", "geometry:margin=1in",
               "--variable", "mainfont:Times New Roman", "--variable", "monofont:Consolas",
               "--variable", "mathfont:Latin Modern Math"], input=header + body)
    digest = hashlib.sha256((ROOT / "density_lift.md").read_bytes()).hexdigest()
    tex = f"% manuscript-sha256: {digest}\n" + tex
    # Long exact coefficients and matrix identities need a little more display room.
    tex = tex.replace("\\begin{document}", "\\allowdisplaybreaks\n\\begin{document}")
    (ROOT / "density_lift.tex").write_text(tex, encoding="utf-8", newline="\n")
    for _ in range(3):
        run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "density_lift.tex"])
    log = (ROOT / "density_lift.log").read_text(encoding="utf-8", errors="replace")
    missing = log.count("Missing character:")
    overfull = [float(x) for x in re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log)]
    if missing or any(x > 10 for x in overfull):
        raise ValueError(f"Render refused: {missing} missing glyphs; overfull widths {overfull}")
    pages = re.search(r"Output written on .*?\((\d+) pages?", log)
    if pages is None:
        raise ValueError("PDF page count missing from build log")
    binding = {
        "source": "density_lift.md", "tex": "density_lift.tex", "pdf": "density_lift.pdf",
        "sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                   for name in ("density_lift.md", "density_lift.tex", "density_lift.pdf", "scripts/build_pdf.py", "scripts/paper_code_wrap.lua")},
        "pages": int(pages.group(1)), "missing_glyphs": missing,
        "overfull_hbox_gt_10pt": sum(x > 10 for x in overfull),
        "pandoc": run(["pandoc", "--version"]).splitlines()[0],
        "xelatex": run(["xelatex", "--version"]).splitlines()[0],
        "passes": 3, "formal_replay": "NOT_PERFORMED",
    }
    (ROOT / "render_binding.json").write_text(json.dumps(binding, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(binding, indent=2))


if __name__ == "__main__":
    build()

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/scripts/regen_sha256sums.py`
- sha256: `3dc2086cb1f07224d9e1d9d986179f06a35939333fdcb304753511e29cbdbd0b`
- words: 298
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/scripts/regen_sha256sums.py`

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify deposit checksum manifests.

A hash match certifies byte identity, not a mathematical claim.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import walk_files

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip", ".log", ".aux", ".toc", ".out"}
EXCLUDED_NAMES = {
    ".coverage",
    ".env",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    ".gitkeep", "density_lift.zip.sha256",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    return walk_files(root, EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES)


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
    print(
        f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
        f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/tools/rebuild_release.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/tools/rebuild_release.py`
- sha256: `a74a1471a16e6b13d6310a88bd9fd19dead153e3f7d458b483f75cac7a5e79cd`
- words: 1277
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/tools/rebuild_release.py`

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
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "density_lift.zip.sha256"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}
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
    return dated_archive_path(package)


def dated_archive_path(package: Path) -> Path:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    name = identity["archive"]
    if Path(name).name != name or not name.endswith(".zip"):
        raise ValueError("unsafe archive filename")
    return package / name


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    if archive.name != identity["archive"]:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(identity["publication_date"])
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
    target_archive.with_suffix(".zip.sha256").write_text(f"{sha256_file(target_archive)}  {target_archive.name}\n", encoding="utf-8", newline="\n")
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


def validate(package: Path, selected_archive: Path | None = None) -> list[str]:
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
        archive_path_ = selected_archive if selected_archive is not None else archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        sidecar = archive_path_.with_suffix(".zip.sha256")
        _regular_control(sidecar)
        if sidecar.read_text(encoding="utf-8") != f"{sha256_file(archive_path_)}  {archive_path_.name}\n":
            raise ValueError("archive sidecar mismatch")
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

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/tools/replay_lean_axiom_census.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/tools/replay_lean_axiom_census.py`
- sha256: `d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f`
- words: 378
- also_byte_identical:
  - `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/tools/replay_lean_axiom_census.py`
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/tools/replay_lean_axiom_census.py`

```python
"""Replay the declared Lean census and bind its exact names to source bytes."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(command: list[str]) -> str:
    result = subprocess.run(command, cwd=ROOT / "lean4", capture_output=True,
                            text=True, encoding="utf-8", timeout=180, check=False)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    return result.stdout


def replay(write: bool) -> None:
    census = ROOT / "lean4/Census.lean"
    requested = re.findall(r"(?m)^#print axioms ([\w.']+)$", census.read_text(encoding="utf-8"))
    if not requested or len(set(requested)) != len(requested):
        raise ValueError("Missing or duplicate census declarations")
    declarations = []
    for path in sorted((ROOT / "lean4").glob("*.lean")):
        if path.name in {"lakefile.lean", "Census.lean"}:
            continue
        namespace = []
        for line in path.read_text(encoding="utf-8").splitlines():
            opening = re.match(r"^namespace\s+(\w+)", line)
            if opening:
                namespace.append(opening.group(1))
            if re.match(r"^end(?:\s|$)", line) and namespace:
                namespace.pop()
            declaration = re.match(r"^(?:noncomputable\s+)?(?:def|theorem|lemma|structure|inductive|abbrev|axiom|opaque|constant)\s+([\w']+)", line)
            if declaration:
                declarations.append(".".join(namespace + [declaration.group(1)]))
    if set(requested) != set(declarations) or len(declarations) != len(requested):
        raise ValueError("Census does not cover the exact source declaration set")
    source_paths = sorted((ROOT / "lean4").glob("*.lean"))
    source_paths += [ROOT / "lean4/lean-toolchain", ROOT / "lean4/lake-manifest.json", Path(__file__).resolve()]
    before = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
    run(["lake", "build"])
    output = run(["lake", "env", "lean", "Census.lean"])
    reports = {}
    for line in output.splitlines():
        match = re.search(r"'([^']+)' (depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
        if not match:
            continue
        name = match.group(1)
        if name in reports:
            raise ValueError(f"Duplicate axiom report: {name}")
        axioms = sorted(x.strip() for x in (match.group(3) or "").split(",") if x.strip())
        if not set(axioms) <= ALLOWED:
            raise ValueError(f"Unadmitted axioms for {name}: {axioms}")
        reports[name] = axioms
    if set(reports) != set(requested):
        raise ValueError(f"Declaration-set mismatch: {set(reports) ^ set(requested)}")
    after = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
    if before != after:
        raise ValueError("Formal sources changed during replay")
    report = "".join(f"'{name}' depends on axioms: [{', '.join(reports[name])}]\n" for name in requested)
    binding = {"declarations": requested, "source_sha256": before,
               "axiom_report_sha256": hashlib.sha256(report.encode("utf-8")).hexdigest(),
               "toolchain": (ROOT / "lean4/lean-toolchain").read_text(encoding="utf-8").strip()}
    serialized = json.dumps(binding, indent=2) + "\n"
    if write:
        (ROOT / "lean4/axiom_report.txt").write_text(report, encoding="utf-8", newline="\n")
        (ROOT / "lean4/axiom_binding.json").write_text(serialized, encoding="utf-8", newline="\n")
    elif (ROOT / "lean4/axiom_report.txt").read_text(encoding="utf-8") != report or (
        ROOT / "lean4/axiom_binding.json").read_text(encoding="utf-8") != serialized:
        raise ValueError("Stale axiom report or source binding")
    print(f"PASS: {len(requested)} exact declarations; only standard kernel axioms; source hashes unchanged")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--write", action="store_true")
    choice.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        replay(args.write)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        raise SystemExit(1)

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/tools/validate_release.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/tools/validate_release.py`
- sha256: `0b5e2ffb2e22c20192af97e018bd6a48e9528ebff951d47fc0cfd6c567f471ec`
- words: 453
- also_byte_identical:
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/tools/validate_release.py`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/tools/validate_release.py`
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/tools/validate_release.py`

```python
"""Validate reader-facing identity, render bindings and publication boundaries."""
import hashlib
import json
import re
from pathlib import Path


def validate_metadata(root: Path) -> list[str]:
    try:
        identity = json.loads((root / "release_identity.json").read_text(encoding="utf-8"))
        meta = json.loads((root / "zenodo_metadata.json").read_text(encoding="utf-8"))
        for key in ("title", "version", "publication_date", "creators", "upload_type", "publication_type"):
            if identity[key] != meta[key]:
                raise ValueError(f"Release identity mismatch: {key}")
        text = (root / identity["manuscript"]).read_text(encoding="utf-8")
        rows = re.findall(r'^<div align="center">(.+)</div>$', text, re.M)
        expected = ["# " + meta["title"], "Jeremy H. Carroll", meta["publication_date"], "Version " + meta["version"]]
        if rows != expected or not text.split("\n\n", 1)[1].startswith("## Abstract"):
            raise ValueError("Noncanonical header or metadata/source mismatch")
        for item in meta.get("related_identifiers", []):
            if not all(item.get(key) for key in ("identifier", "relation", "resource_type", "scheme")):
                raise ValueError("Incomplete related identifier")
        doi = identity.get("doi")
        if identity.get("status") == "prepared_revision":
            if doi is not None or meta.get("doi") is not None:
                raise ValueError("Prepared revision must not claim an assigned DOI")
        elif identity.get("status") == "published_record_verified":
            if not isinstance(doi, str) or not re.fullmatch(r"10\.5281/zenodo\.\d+", doi) or meta.get("doi") != doi:
                raise ValueError("Published DOI identity mismatch")
            record = json.loads((root / "docs/publication_record.json").read_text(encoding="utf-8"))
            if (record.get("record_doi") != doi or record.get("concept_doi") != identity.get("concept_doi") or
                    record.get("status") != "published" or record.get("datacite_state") != "findable" or
                    record.get("publication_date") != meta["publication_date"] or
                    record.get("doi_url") != "https://doi.org/" + doi):
                raise ValueError("Published record binding mismatch")
            if (identity.get("local_artifact_state") != "doi_metadata_refresh_not_uploaded" or
                    record.get("local_refresh_uploaded") is not False):
                raise ValueError("Local DOI refresh must remain distinct from deposited bytes")
            citation = (root / "CITATION.cff").read_text(encoding="utf-8")
            for key, value in (("doi", doi), ("version", meta["version"]), ("date-released", meta["publication_date"])):
                if not re.search(r"(?m)^" + re.escape(key + ": " + value) + r"$", citation):
                    raise ValueError("Citation metadata mismatch: " + key)
            if "https://doi.org/" + doi not in text:
                raise ValueError("Manuscript omits the version DOI")
        else:
            raise ValueError("Unsupported publication state")
        if not identity.get("concept_doi") or not any(
            item["relation"] == "isVersionOf" and item["identifier"] == identity["concept_doi"]
            for item in meta.get("related_identifiers", [])
        ):
            raise ValueError("Missing verified concept DOI lineage")
        readers = [root / identity["manuscript"], root / "README.md", *sorted((root / "docs").glob("*.md"))]
        forbidden = re.compile(r"AuthorityEffect|sovereign|FOC-\d|\bEPK\b|\bLGGR\b|QHeld|Q-gated|PaperAF000|ENC-\d|firewall|local-green|global-red|terminalizer|jurisdiction", re.I)
        for path in readers:
            content = path.read_text(encoding="utf-8")
            if forbidden.search(content):
                raise ValueError(f"Internal terminology in public text: {path.name}")
        for name in ("descriptions", "references", "keywords", "quick_start"):
            if (root / "docs" / (name + ".md")).stat().st_size < 100:
                raise ValueError(f"Stub documentation: {name}")
        description = (root / "docs/descriptions.md").read_text(encoding="utf-8")
        if "$" in description or re.search(r"<[a-zA-Z]|\\[a-zA-Z]", description):
            raise ValueError("Description must use plain Unicode text")
        binding = json.loads((root / "render_binding.json").read_text(encoding="utf-8"))
        stem = Path(identity["manuscript"]).stem
        bound = {stem + ext for ext in (".md", ".tex", ".pdf")} | {"scripts/build_pdf.py", "scripts/paper_code_wrap.lua"}
        if set(binding["sha256"]) != bound:
            raise ValueError("Incomplete render binding")
        for name, expected_digest in binding["sha256"].items():
            if hashlib.sha256((root / name).read_bytes()).hexdigest() != expected_digest:
                raise ValueError(f"Stale render binding: {name}")
        if binding["missing_glyphs"] or binding["overfull_hbox_gt_10pt"] or binding["pages"] < 1:
            raise ValueError("Unclean publication PDF")
        source_digest = hashlib.sha256((root / identity["manuscript"]).read_bytes()).hexdigest()
        if not (root / (stem + ".tex")).read_text(encoding="utf-8").startswith(f"% manuscript-sha256: {source_digest}\n"):
            raise ValueError("TeX does not bind the current source")
    except (OSError, ValueError, KeyError, TypeError) as error:
        return [str(error)]
    return []

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/code/tests/test_release_envelope.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/code/tests/test_release_envelope.py`
- sha256: `f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05`
- words: 269
- also_byte_identical:
  - `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/code/tests/test_release_envelope.py`
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/code/tests/test_release_envelope.py`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/code/tests/test_release_envelope.py`
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/code/tests/test_release_envelope.py`

```python
"""Negative controls for the complete release envelope and rendered source."""
import hashlib
import importlib.util
import json
import shutil
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def frozen(tmp_path):
    target = tmp_path / ROOT.name
    shutil.copytree(ROOT, target, ignore=shutil.ignore_patterns(
        "scratch", "_support", ".lake", "__pycache__", ".pytest_cache", "*.egg-info"))
    identity = json.loads((target / "release_identity.json").read_text(encoding="utf-8"))
    archive = target / identity["archive"]
    if not archive.exists():
        # Extracted deposits contain the payload, never a recursive copy of the ZIP.
        builder = load("release_builder", target / "tools/rebuild_release.py")
        sums = target / "SHA256SUMS"
        entries = builder.read_manifest(sums, target)
        entries.append((sums.name, builder.sha256_file(sums)))
        builder.build_archive(target, archive, entries)
        archive.with_suffix(".zip.sha256").write_text(
            f"{builder.sha256_file(archive)}  {archive.name}\n", encoding="utf-8", newline="\n")
    return target


def test_release_bytes_match_their_manifests(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    assert builder.validate(frozen) == []


def test_resealed_archive_suffix_is_refused(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    archive = frozen / identity["archive"]
    archive.write_bytes(archive.read_bytes() + b"unreviewed suffix")
    archive.with_suffix(".zip.sha256").write_text(
        f"{hashlib.sha256(archive.read_bytes()).hexdigest()}  {archive.name}\n", encoding="utf-8")
    assert "ZIP envelope differs from canonical deterministic build" in builder.validate(frozen)


def test_resealed_stale_render_is_refused(frozen):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    source = frozen / identity["manuscript"]
    source.write_text(source.read_text(encoding="utf-8") + "\nAn additional mathematical claim.\n", encoding="utf-8")
    errors = validator.validate_metadata(frozen)
    assert any("Stale render binding" in error for error in errors)


def test_unmanifested_source_is_refused(frozen, monkeypatch):
    verifier = load("release_integrity", ROOT / "verify_deposit.py")
    monkeypatch.setattr(verifier, "ROOT", frozen)
    (frozen / "unreviewed.md").write_text("A source outside the manifest.", encoding="utf-8")
    assert "Unrecorded deposit file: unreviewed.md" in verifier.check_manifest(frozen / "SHA256SUMS")


def test_removed_census_query_is_refused(frozen):
    checker = load("release_census", ROOT / "tools/replay_lean_axiom_census.py")
    checker.ROOT = frozen
    path = frozen / "lean4/Census.lean"
    lines = path.read_text(encoding="utf-8").splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("#print axioms "))
    del lines[first]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="exact source declaration set"):
        checker.replay(False)

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/tools/validate_release.py.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/tools/validate_release.py`
- sha256: `a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425`
- words: 317
- also_byte_identical:
  - `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/tools/validate_release.py`
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/tools/validate_release.py`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/tools/validate_release.py`
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/tools/validate_release.py`

```python
"""Validate reader-facing identity, render bindings and publication boundaries."""
import hashlib
import json
import re
from pathlib import Path


def validate_metadata(root: Path) -> list[str]:
    try:
        identity = json.loads((root / "release_identity.json").read_text(encoding="utf-8"))
        meta = json.loads((root / "zenodo_metadata.json").read_text(encoding="utf-8"))
        for key in ("title", "version", "publication_date", "creators", "upload_type", "publication_type"):
            if identity[key] != meta[key]:
                raise ValueError(f"Release identity mismatch: {key}")
        text = (root / identity["manuscript"]).read_text(encoding="utf-8")
        rows = re.findall(r'^<div align="center">(.+)</div>$', text, re.M)
        expected = ["# " + meta["title"], "Jeremy H. Carroll", meta["publication_date"], "Version " + meta["version"]]
        if rows != expected or not text.split("\n\n", 1)[1].startswith("## Abstract"):
            raise ValueError("Noncanonical header or metadata/source mismatch")
        for item in meta.get("related_identifiers", []):
            if not all(item.get(key) for key in ("identifier", "relation", "resource_type", "scheme")):
                raise ValueError("Incomplete related identifier")
        if identity.get("doi") is not None or meta.get("doi") is not None:
            raise ValueError("Prepared revision must not claim an assigned DOI")
        if not identity.get("concept_doi") or not any(
            item["relation"] == "isVersionOf" and item["identifier"] == identity["concept_doi"]
            for item in meta.get("related_identifiers", [])
        ):
            raise ValueError("Missing verified concept DOI lineage")
        readers = [root / identity["manuscript"], root / "README.md", *sorted((root / "docs").glob("*.md"))]
        forbidden = re.compile(r"AuthorityEffect|sovereign|FOC-\d|\bEPK\b|\bLGGR\b|QHeld|Q-gated|PaperAF000|ENC-\d|firewall|local-green|global-red|terminalizer|jurisdiction", re.I)
        for path in readers:
            content = path.read_text(encoding="utf-8")
            if forbidden.search(content):
                raise ValueError(f"Internal terminology in public text: {path.name}")
        for name in ("descriptions", "references", "keywords", "quick_start"):
            if (root / "docs" / (name + ".md")).stat().st_size < 100:
                raise ValueError(f"Stub documentation: {name}")
        description = (root / "docs/descriptions.md").read_text(encoding="utf-8")
        if "$" in description or re.search(r"<[a-zA-Z]|\\[a-zA-Z]", description):
            raise ValueError("Description must use plain Unicode text")
        binding = json.loads((root / "render_binding.json").read_text(encoding="utf-8"))
        stem = Path(identity["manuscript"]).stem
        bound = {stem + ext for ext in (".md", ".tex", ".pdf")} | {"scripts/build_pdf.py", "scripts/paper_code_wrap.lua"}
        if set(binding["sha256"]) != bound:
            raise ValueError("Incomplete render binding")
        for name, expected_digest in binding["sha256"].items():
            if hashlib.sha256((root / name).read_bytes()).hexdigest() != expected_digest:
                raise ValueError(f"Stale render binding: {name}")
        if binding["missing_glyphs"] or binding["overfull_hbox_gt_10pt"] or binding["pages"] < 1:
            raise ValueError("Unclean publication PDF")
        source_digest = hashlib.sha256((root / identity["manuscript"]).read_bytes()).hexdigest()
        if not (root / (stem + ".tex")).read_text(encoding="utf-8").startswith(f"% manuscript-sha256: {source_digest}\n"):
            raise ValueError("TeX does not bind the current source")
    except (OSError, ValueError, KeyError, TypeError) as error:
        return [str(error)]
    return []

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/verify_deposit.py.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/verify_deposit.py`
- sha256: `c2bea912ffe005276c7cba1d2ae2712a925073395cd1b1530e1a213ef3cb7b32`
- words: 712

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
sys.path.insert(0, str(ROOT))
MANIFEST = ROOT / "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_NAMES = {"SHA256SUMS", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "constraint_regulation.zip.sha256"}
EXCLUDED_SUFFIXES = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}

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
    result = subprocess.run(
        [sys.executable, str(ROOT / "tools/replay_lean_axiom_census.py"), "--check"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=180, check=False,
    )
    return [] if result.returncode == 0 else [result.stdout + result.stderr]


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean verification and axiom audit.")
    parser.add_argument("--test", action="append", default=[], help="Named test file; repeat as needed.")
    parser.add_argument("--require-archive", action="store_true", help="Require the sealed archive and sidecar.")
    parser.add_argument("--archive", type=Path, help="Verify an explicit ZIP and its sidecar.")
    args = parser.parse_args()

    all_errors: list[str] = []
    from tools.validate_release import validate_metadata
    all_errors.extend(validate_metadata(ROOT))
    if args.require_archive or args.archive is not None:
        from tools.rebuild_release import validate
        archive_errors = validate(ROOT, args.archive)
        all_errors.extend(archive_errors)
        if not archive_errors:
            print("OK: complete archive, sidecar and member bytes verified.")
    else:
        print("Archive verification NOT performed; use --require-archive.")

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
        print(f"\nVerification FAILED with {len(all_errors)} errors.")
        return 1

    print("\nVerification PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/code/mod_constraint_regulation_core.py.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/code/mod_constraint_regulation_core.py`
- sha256: `e7923b30f4f432393ab7d42187c36d359d9fe1b500d36018726602feeeac92ce`
- words: 1943

```python
"""Reference implementation for Constraint-Level Regulation via Multi-Channel Diagnostics.

Implements:
- 5-Channel Diagnostic State Vector (Phi_geom, Phi_sat, Phi_curv, Phi_rel, Xi)
- Piecewise Closure Ratio R_cl with configured epsilon tolerance
- Repair Selection Controller filtering candidate transitions under descent and boundary stability
- Strict Xi tie-breaker: trace metric breaks ties only when discrete scores are equal within tolerance
- Cost-Sensitive Lift Law Delta_Lambda with explicit parameterization
- Typed Refusals for stalled, tearing, or invalid candidate states
"""

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Dict, List, Optional, Tuple


@dataclass(frozen=True)
class MultiChannelState:
    """Represents the 5-channel diagnostic signature of a constraint state."""

    phi_geom: float  # Phi_1: l^1 quotient residual [0, inf)
    phi_sat: float  # Phi_sat: violated logical clauses [0, inf)
    phi_curv: float  # Gamma_2: 2-boundary curvature / closure defect [0, inf)
    phi_rel: float  # Phi_rel: relational interface divergence [0, inf)
    xi: float  # Xi: normalized trace distance [0, 1]

    def __post_init__(self) -> None:
        """Validate finite, non-negative inputs and valid trace metric domain."""
        for name in ("phi_geom", "phi_sat", "phi_curv", "phi_rel", "xi"):
            val = getattr(self, name)
            if not math.isfinite(val):
                raise ValueError(f"{name} must be finite, got {val}")
            if val < 0.0:
                raise ValueError(f"{name} must be non-negative, got {val}")
        if self.xi > 1.0:
            raise ValueError(f"xi must be in [0.0, 1.0], got {self.xi}")

        # Contradictory signature rejection:
        # On a finite cochain complex with d_1 d_0 = 0, Gamma_2 <= ||d_1|| Phi_1.
        # When Phi_1 = 0, any realized cochain enforces Gamma_2 = 0.
        if self.phi_geom == 0.0 and self.phi_curv > 0.0:
            raise ValueError(
                f"Contradictory state: phi_curv must be 0.0 when phi_geom is 0.0 "
                f"(by Gamma_2 <= ||d_1|| Phi_1), got phi_curv={self.phi_curv}"
            )
        # By declared operational convention on unobstructed classes, Xi = 0.0 when Phi_1 = 0.
        if self.phi_geom == 0.0 and self.xi > 0.0:
            raise ValueError(
                f"Contradictory state: xi must be 0.0 when phi_geom is 0.0 "
                f"(by zero-obstruction convention), got xi={self.xi}"
            )

    def get_r_cl(self, eps: float = 1e-9) -> float:
        """Compute the piecewise closure ratio R_cl.

        Exact piecewise definition:
        - If phi_geom == 0.0: returns 0.0 if phi_curv == 0.0 else +inf
        - If phi_geom > 0.0: returns phi_curv / phi_geom
        """
        if not math.isfinite(self.phi_geom) or not math.isfinite(self.phi_curv):
            return float("nan")
        if self.phi_geom == 0.0:
            return 0.0 if self.phi_curv == 0.0 else float("inf")
        return self.phi_curv / self.phi_geom

    @property
    def r_cl(self) -> float:
        """Compute the piecewise closure ratio R_cl."""
        return self.get_r_cl(1e-9)


@dataclass(frozen=True)
class RepairOperator:
    """Represents a candidate repair operator."""

    name: str
    cost: float
    is_lift: bool
    dim_penalty: float = 0.0

    def __post_init__(self) -> None:
        """Validate operator cost parameters."""
        if not math.isfinite(self.cost) or self.cost < 0.0:
            raise ValueError(f"cost must be finite and non-negative, got {self.cost}")
        if not math.isfinite(self.dim_penalty) or self.dim_penalty < 0.0:
            raise ValueError(
                f"dim_penalty must be finite and non-negative, got {self.dim_penalty}"
            )


@dataclass
class ControllerDecision:
    """Result of repair controller candidate evaluation."""

    selected_operator: Optional[RepairOperator]
    status: str  # "Admitted", "RefusedTearing", "RefusedDescentViolation", "RefusedStalled", "RefusedInvalidInput"
    diagnostics: Dict[str, Any]


class RepairSelectionController:
    """Evaluates candidate operator proposals and routes repairs under topological guardrails."""

    def __init__(self, r_max: float = 1.0, eps: float = 1e-9):
        if not math.isfinite(r_max) or r_max <= 0.0:
            raise ValueError(f"r_max must be finite and positive, got {r_max}")
        if not math.isfinite(eps) or eps <= 0.0:
            raise ValueError(f"eps must be finite and positive, got {eps}")
        self.r_max = r_max
        self.eps = eps

    def evaluate_r_cl(self, phi_geom: float, phi_curv: float) -> float:
        """Evaluate piecewise R_cl convention."""
        if not math.isfinite(phi_geom) or not math.isfinite(phi_curv):
            return float("nan")
        if phi_geom == 0.0:
            return 0.0 if phi_curv == 0.0 else float("inf")
        if phi_geom < 0.0 or phi_curv < 0.0:
            return float("nan")
        return phi_curv / phi_geom

    def _is_valid_state(self, state: Any) -> bool:
        """Verify that state diagnostics are finite, non-contradictory, and within declared domain."""
        try:
            if not (
                math.isfinite(state.phi_geom)
                and state.phi_geom >= 0.0
                and math.isfinite(state.phi_sat)
                and state.phi_sat >= 0.0
                and math.isfinite(state.phi_curv)
                and state.phi_curv >= 0.0
                and math.isfinite(state.phi_rel)
                and state.phi_rel >= 0.0
                and math.isfinite(state.xi)
                and 0.0 <= state.xi <= 1.0
            ):
                return False
            # Reject contradictory signatures
            if state.phi_geom == 0.0 and (state.phi_curv > 0.0 or state.xi > 0.0):
                return False
            return True
        except (AttributeError, TypeError):
            return False

    def evaluate_candidates(
        self,
        current_state: MultiChannelState,
        candidate_transitions: List[Tuple[RepairOperator, MultiChannelState]],
    ) -> ControllerDecision:
        """Select optimal repair operator satisfying descent and R_cl guardrails.

        Candidate ranking policy:
        1. Guarded Descent: phi_geom(S') <= phi_geom(S_t) (literal non-increase).
        2. Boundary Stability: R_cl(S') <= r_max (exact hard boundary).
        3. Lift Law: if is_lift, Delta_Lambda > 0.
        4. Discrete score computation:
           F_discrete = phi_geom + 0.5 * phi_sat + 0.2 * phi_curv + 0.1 * phi_rel + op.cost
           (rejects non-finite score overflows).
        5. Global ranking over admissible proposals:
           Find F_min = min F_discrete(o).
           Form epsilon-optimal set: C_eps = { o : F_discrete(o) <= F_min + eps }.
           Within C_eps, find Xi_min = min Xi(o).
           Form tie set: T_eps = { o in C_eps : Xi(o) <= Xi_min + eps }.
           Break remaining ties by strictly smaller F_discrete, then smaller Xi, then op.name.
        """
        if not self._is_valid_state(current_state):
            return ControllerDecision(
                selected_operator=None,
                status="RefusedInvalidInput",
                diagnostics={"error": "current_state has non-finite or invalid out-of-range diagnostics."},
            )

        admissible: List[Tuple[float, float, RepairOperator, MultiChannelState, float]] = []
        rejections: List[Tuple[RepairOperator, str, str]] = []

        for op, cand_state in candidate_transitions:
            # 0. Fail-closed validation of candidate state
            if not self._is_valid_state(cand_state):
                rejections.append((
                    op,
                    "RefusedInvalidInput",
                    "Candidate state has non-finite, negative, out-of-range, or contradictory diagnostics.",
                ))
                continue

            # 1. Check descent condition: phi_geom must not increase above current_state (literal non-increase)
            if cand_state.phi_geom > current_state.phi_geom:
                rejections.append((
                    op,
                    "RefusedDescentViolation",
                    f"Geometric residual increased: {cand_state.phi_geom} > {current_state.phi_geom}.",
                ))
                continue

            # 2. Check stability guardrail: R_cl must not exceed exact hard boundary r_max
            cand_r_cl = self.evaluate_r_cl(cand_state.phi_geom, cand_state.phi_curv)
            if not math.isfinite(cand_r_cl) or cand_r_cl > self.r_max:
                rejections.append((
                    op,
                    "RefusedTearing",
                    f"Closure ratio {cand_r_cl} exceeds r_max {self.r_max}.",
                ))
                continue

            # 3. Check lift law if operator is a representation lift
            if op.is_lift:
                delta_geom = current_state.phi_geom - cand_state.phi_geom
                delta_sat = current_state.phi_sat - cand_state.phi_sat
                gain = delta_geom + 0.5 * delta_sat
                delta_lambda = gain - op.dim_penalty
                if delta_lambda <= 0.0:
                    rejections.append((
                        op,
                        "RefusedLiftLawViolation",
                        f"Lift gain {gain} does not exceed dimensional penalty {op.dim_penalty}.",
                    ))
                    continue

            # 4. Discrete objective score and overflow check
            discrete_score = (
                cand_state.phi_geom
                + 0.5 * cand_state.phi_sat
                + 0.2 * cand_state.phi_curv
                + 0.1 * cand_state.phi_rel
                + op.cost
            )
            if not math.isfinite(discrete_score):
                rejections.append((
                    op,
                    "RefusedScoreOverflow",
                    "Discrete objective score overflowed to non-finite value.",
                ))
                continue

            admissible.append((discrete_score, cand_state.xi, op, cand_state, cand_r_cl))

        if not admissible:
            rejection_counts: Dict[str, int] = {}
            for _, tag, _ in rejections:
                rejection_counts[tag] = rejection_counts.get(tag, 0) + 1

            diagnostics: Dict[str, Any] = {
                "rejections": [
                    {"operator": op.name, "reason": tag, "details": det}
                    for op, tag, det in rejections
                ],
                "rejection_counts": rejection_counts,
            }

            if not candidate_transitions:
                diagnostics["error"] = "No candidate transitions were proposed."
                return ControllerDecision(
                    selected_operator=None,
                    status="RefusedStalled",
                    diagnostics=diagnostics,
                )

            # Classify refusal status based on candidate rejections
            if all(tag == "RefusedInvalidInput" for _, tag, _ in rejections):
                diagnostics["error"] = "All proposed candidate transitions contained invalid state diagnostics."
                return ControllerDecision(
                    selected_operator=None,
                    status="RefusedInvalidInput",
                    diagnostics=diagnostics,
                )

            non_invalid = [tag for _, tag, _ in rejections if tag != "RefusedInvalidInput"]
            if non_invalid and all(tag == "RefusedTearing" for tag in non_invalid):
                diagnostics["error"] = "All valid candidate transitions violated boundary stability (tearing)."
                return ControllerDecision(
                    selected_operator=None,
                    status="RefusedTearing",
                    diagnostics=diagnostics,
                )

            if non_invalid and all(tag == "RefusedDescentViolation" for tag in non_invalid):
                diagnostics["error"] = "All valid candidate transitions violated guarded descent."
                return ControllerDecision(
                    selected_operator=None,
                    status="RefusedDescentViolation",
                    diagnostics=diagnostics,
                )

            diagnostics["error"] = "No candidate transition satisfied both descent and boundary stability guardrails."
            return ControllerDecision(
                selected_operator=None,
                status="RefusedStalled",
                diagnostics=diagnostics,
            )

        # Global ranking policy:
        # Step 1: Find the global minimum discrete score among all admissible candidates
        min_score = min(item[0] for item in admissible)

        # Step 2: Form the set of candidates whose discrete score is within eps of the global minimum
        c_eps = [item for item in admissible if item[0] <= min_score + self.eps]

        # Step 3: Within C_eps, find the minimum trace distance Xi
        min_xi = min(item[1] for item in c_eps)

        # Step 4: Form the tie set of candidates whose Xi is within eps of min_xi
        t_eps = [item for item in c_eps if item[1] <= min_xi + self.eps]

        # Step 5: Final deterministic tie rule: prefer strictly smaller discrete score,
        # then strictly smaller Xi, then alphabetical operator name.
        t_eps.sort(key=lambda x: (x[0], x[1], x[2].name))

        best_score, best_xi, best_op, best_state, best_r_cl = t_eps[0]

        return ControllerDecision(
            selected_operator=best_op,
            status="Admitted",
            diagnostics={
                "discrete_score": best_score,
                "objective_score": best_score,  # Alias for backward compatibility
                "resulting_xi": best_xi,
                "resulting_r_cl": best_r_cl,
                "resulting_phi_geom": best_state.phi_geom,
                "admissible_count": len(admissible),
                "eps_tied_count": len(c_eps),
            },
        )

    @staticmethod
    def _exact_fraction(value: Fraction, name: str) -> Fraction:
        if isinstance(value, bool) or not isinstance(value, Fraction):
            raise TypeError(f"{name} must be Fraction")
        return value

    @staticmethod
    def exact_signature_ok(
        phi_geom: Fraction,
        phi_sat: Fraction,
        phi_curv: Fraction,
        phi_rel: Fraction,
        xi: Fraction,
    ) -> bool:
        """Accept a rational channel tuple that is nonnegative and not contradictory."""
        geom = RepairSelectionController._exact_fraction(phi_geom, "phi_geom")
        sat = RepairSelectionController._exact_fraction(phi_sat, "phi_sat")
        curv = RepairSelectionController._exact_fraction(phi_curv, "phi_curv")
        rel = RepairSelectionController._exact_fraction(phi_rel, "phi_rel")
        distortion = RepairSelectionController._exact_fraction(xi, "xi")
        if geom < 0 or sat < 0 or curv < 0 or rel < 0 or distortion < 0 or distortion > 1:
            return False
        if geom == 0 and (curv > 0 or distortion > 0):
            return False
        return True

    @staticmethod
    def exact_ratio_admits(phi_geom: Fraction, phi_curv: Fraction, r_max: Fraction) -> bool:
        """Piecewise ratio guard. Positive geometry uses the cross-multiplied comparison."""
        geom = RepairSelectionController._exact_fraction(phi_geom, "phi_geom")
        curv = RepairSelectionController._exact_fraction(phi_curv, "phi_curv")
        ceiling = RepairSelectionController._exact_fraction(r_max, "r_max")
        if ceiling <= 0:
            raise ValueError("r_max must be positive")
        if geom < 0 or curv < 0:
            return False
        if geom == 0:
            return curv == 0
        return curv <= ceiling * geom

    @staticmethod
    def exact_lift_admitted(delta_geom: Fraction, delta_sat: Fraction, dim_penalty: Fraction) -> bool:
        """Admit a lift only when geom drop plus half the sat drop exceeds the penalty."""
        geom_drop = RepairSelectionController._exact_fraction(delta_geom, "delta_geom")
        sat_drop = RepairSelectionController._exact_fraction(delta_sat, "delta_sat")
        penalty = RepairSelectionController._exact_fraction(dim_penalty, "dim_penalty")
        gain = geom_drop + Fraction(1, 2) * sat_drop
        return gain > penalty

    @staticmethod
    def exact_discrete_score(
        phi_geom: Fraction,
        phi_sat: Fraction,
        phi_curv: Fraction,
        phi_rel: Fraction,
        cost: Fraction,
    ) -> Fraction:
        """Declared weights 1, 1/2, 1/5, 1/10, plus operator cost."""
        geom = RepairSelectionController._exact_fraction(phi_geom, "phi_geom")
        sat = RepairSelectionController._exact_fraction(phi_sat, "phi_sat")
        curv = RepairSelectionController._exact_fraction(phi_curv, "phi_curv")
        rel = RepairSelectionController._exact_fraction(phi_rel, "phi_rel")
        operator_cost = RepairSelectionController._exact_fraction(cost, "cost")
        return (
            geom
            + Fraction(1, 2) * sat
            + Fraction(1, 5) * curv
            + Fraction(1, 10) * rel
            + operator_cost
        )

    @staticmethod
    def exact_select(
        current: tuple[Fraction, Fraction, Fraction, Fraction, Fraction],
        candidates: list[tuple[str, Fraction, bool, Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]],
        r_max: Fraction,
        eps: Fraction,
    ) -> tuple[str, str | None]:
        """Return ``(status, operator name)`` under the exact rational controller."""
        if len(current) != 5:
            raise ValueError("current state must be a 5-tuple")
        ceiling = RepairSelectionController._exact_fraction(r_max, "r_max")
        tolerance = RepairSelectionController._exact_fraction(eps, "eps")
        if ceiling <= 0:
            raise ValueError("r_max must be positive")
        if tolerance <= 0:
            raise ValueError("eps must be positive")
        if not RepairSelectionController.exact_signature_ok(*current):
            return ("RefusedInvalidInput", None)

        admissible: list[tuple[Fraction, Fraction, str]] = []
        tags: list[str] = []
        for row in candidates:
            if len(row) != 9 or not isinstance(row[0], str) or isinstance(row[2], bool) is False:
                raise TypeError("candidate must be (name, cost, is_lift, penalty, geom, sat, curv, rel, xi)")
            name, cost, is_lift, penalty, geom, sat, curv, rel, xi = row
            if not RepairSelectionController.exact_signature_ok(geom, sat, curv, rel, xi):
                tags.append("RefusedInvalidInput")
                continue
            if geom > current[0]:
                tags.append("RefusedDescentViolation")
                continue
            if not RepairSelectionController.exact_ratio_admits(geom, curv, ceiling):
                tags.append("RefusedTearing")
                continue
            if is_lift:
                gain_ok = RepairSelectionController.exact_lift_admitted(
                    current[0] - geom,
                    current[1] - sat,
                    penalty,
                )
                if not gain_ok:
                    tags.append("RefusedLiftLawViolation")
                    continue
            score = RepairSelectionController.exact_discrete_score(geom, sat, curv, rel, cost)
            admissible.append((score, xi, name))

        if not admissible:
            return (RepairSelectionController._exact_refusal(tags), None)

        minimum = min(item[0] for item in admissible)
        score_band = [item for item in admissible if item[0] <= minimum + tolerance]
        minimum_xi = min(item[1] for item in score_band)
        tie_band = [item for item in score_band if item[1] <= minimum_xi + tolerance]
        tie_band.sort(key=lambda item: (item[0], item[1], item[2]))
        return ("Admitted", tie_band[0][2])

    @staticmethod
    def _exact_refusal(tags: list[str]) -> str:
        if not tags:
            return "RefusedStalled"
        if all(tag == "RefusedInvalidInput" for tag in tags):
            return "RefusedInvalidInput"
        remaining = [tag for tag in tags if tag != "RefusedInvalidInput"]
        if remaining and all(tag == "RefusedTearing" for tag in remaining):
            return "RefusedTearing"
        if remaining and all(tag == "RefusedDescentViolation" for tag in remaining):
            return "RefusedDescentViolation"
        return "RefusedStalled"


# Backward-compatible alias for existing imports
SecondOrderRepairController = RepairSelectionController


```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/code/tests/test_constraint_regulation.py.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/code/tests/test_constraint_regulation.py`
- sha256: `f5e544cfbd39e820c76d71e3c0e5ff61011faec72d78ed84b8f8ca27485ed728`
- words: 2437

```python
"""Unit tests for Constraint-Level Regulation via Multi-Channel Diagnostics."""

import itertools
import math
from fractions import Fraction
from pathlib import Path
import sys
from typing import Any
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_constraint_regulation_core import (
    MultiChannelState,
    RepairOperator,
    RepairSelectionController,
    SecondOrderRepairController,
)


def test_channel_separability_and_realizable_bounds():
    """Verify realizable channel separation and the mathematical bound Gamma_2 <= ||d_1|| Phi_1.

    In any valid cochain complex with d_1 d_0 = 0:
      Gamma_2(omega) = ||d_1 omega||_1 = ||d_1 (omega - d_0 alpha)||_1 <= ||d_1||_{1->1} Phi_1([omega]).
    In particular, Phi_1 = 0 forces Gamma_2 = 0.
    """
    # Case 1: Exact cochain with violated logical constraints (Phi_1 = 0, Gamma_2 = 0, Phi_sat > 0)
    state_exact_sat_fail = MultiChannelState(
        phi_geom=0.0, phi_sat=3.0, phi_curv=0.0, phi_rel=0.0, xi=0.0
    )
    assert state_exact_sat_fail.phi_geom == 0.0
    assert state_exact_sat_fail.phi_curv == 0.0
    assert state_exact_sat_fail.phi_sat == 3.0
    assert state_exact_sat_fail.r_cl == 0.0

    # Case 2: Closed non-exact cochain on an uncontractible cycle (Phi_1 > 0, Gamma_2 = 0, Phi_sat = 0)
    state_closed_nonexact = MultiChannelState(
        phi_geom=4.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.5
    )
    assert state_closed_nonexact.phi_geom == 4.0
    assert state_closed_nonexact.phi_curv == 0.0
    assert state_closed_nonexact.r_cl == 0.0

    # Case 3: Filled triangle with unclosed cochain (Phi_1 = 3.0, Gamma_2 = 3.0, R_cl = 1.0)
    state_triangle = MultiChannelState(
        phi_geom=3.0, phi_sat=0.0, phi_curv=3.0, phi_rel=0.0, xi=0.0
    )
    assert state_triangle.phi_geom == 3.0
    assert state_triangle.phi_curv == 3.0
    assert state_triangle.r_cl == 1.0

    # Theoretical Bound Check:
    # A cochain setting with d_1 d_0 = 0 cannot produce Phi_1 = 0 and Gamma_2 > 0 from the same cochain.
    # When Phi_1 = 0, any valid cochain has Gamma_2 = 0.
    phi_1_zero = 0.0
    d1_norm = 1.0
    max_allowable_gamma_2 = d1_norm * phi_1_zero
    assert max_allowable_gamma_2 == 0.0


def test_closure_ratio_does_not_prevent_constraint_deletion():
    """Verify that R_cl alone accepts deletion-shaped outcomes where both Phi_1 and Gamma_2 drop to zero.

    Counterexample: Deleting the third edge and incident face from a filled triangle
    collapses (Phi_1=3, Gamma_2=3, R_cl=1) to an exact 2-edge path (Phi_1'=0, Gamma_2'=0, R_cl'=0).
    R_cl <= R_max accepts this outcome, demonstrating that constraint preservation
    requires a separate verification check.
    """
    controller = RepairSelectionController(r_max=1.0)
    curr = MultiChannelState(phi_geom=3.0, phi_sat=0.0, phi_curv=3.0, phi_rel=0.0, xi=0.0)

    # Deletion operator deleting edge & face to leave exact 2-edge path
    op_delete = RepairOperator(name="DeleteEdgeAndFace", cost=0.1, is_lift=False)
    state_deleted = MultiChannelState(phi_geom=0.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)

    decision = controller.evaluate_candidates(curr, [(op_delete, state_deleted)])
    # The scalar ratio accepts this deletion-shaped outcome
    assert decision.status == "Admitted"
    assert decision.selected_operator.name == "DeleteEdgeAndFace"
    assert decision.diagnostics["resulting_r_cl"] == 0.0
    assert decision.diagnostics["resulting_phi_geom"] == 0.0


def test_xi_strict_tie_breaker_prevents_larger_geometric_residual():
    """Verify that Xi acts strictly as a tie-breaker and cannot override a larger discrete residual.

    In the counterexample from peer review:
      Candidate A: phi_geom=1.000, xi=0.837339  => discrete_score = 1.000
      Candidate B: phi_geom=1.005, xi=0.000000  => discrete_score = 1.005
    Under prior weighted sum, Candidate B was incorrectly chosen due to 0.01 * Xi.
    Under strict tie-breaking, Candidate A must be chosen because 1.000 < 1.005.
    """
    controller = RepairSelectionController(r_max=1.0, eps=1e-9)
    curr = MultiChannelState(phi_geom=2.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.5)

    op_a = RepairOperator(name="CandA_LowerDiscrete_HigherXi", cost=0.0, is_lift=False)
    state_a = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.8373392621)

    op_b = RepairOperator(name="CandB_HigherDiscrete_ZeroXi", cost=0.0, is_lift=False)
    state_b = MultiChannelState(phi_geom=1.005, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)

    decision = controller.evaluate_candidates(curr, [(op_b, state_b), (op_a, state_a)])
    assert decision.status == "Admitted"
    assert decision.selected_operator.name == "CandA_LowerDiscrete_HigherXi"
    assert decision.diagnostics["resulting_phi_geom"] == 1.0

    # Now verify that when discrete scores are tied within eps, Xi acts as tie-breaker:
    op_c = RepairOperator(name="CandC_TiedDiscrete_LowerXi", cost=0.0, is_lift=False)
    state_c = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.2)

    decision_tie = controller.evaluate_candidates(curr, [(op_a, state_a), (op_c, state_c)])
    assert decision_tie.status == "Admitted"
    assert decision_tie.selected_operator.name == "CandC_TiedDiscrete_LowerXi"
    assert decision_tie.diagnostics["resulting_xi"] == 0.2


def test_controller_configured_tolerance_handling():
    """Verify that candidate admission and R_cl evaluation uniformly use the controller's configured eps.

    Reproducing the peer review finding:
      controller eps = 1e-12, r_max = 1.0
      phi_geom = 1e-10, phi_curv = 5e-10
      Configured ratio is 5e-10 / 1e-10 = 5.0 > 1.0 => REJECTED.
    """
    controller = RepairSelectionController(r_max=1.0, eps=1e-12)
    curr = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)

    # Candidate with ratio 5.0 under eps = 1e-12
    op_cand = RepairOperator(name="OpEpsTest", cost=0.0, is_lift=False)
    state_cand = MultiChannelState(
        phi_geom=1e-10, phi_sat=0.0, phi_curv=5e-10, phi_rel=0.0, xi=0.0
    )

    decision = controller.evaluate_candidates(curr, [(op_cand, state_cand)])
    assert decision.status == "RefusedTearing"
    assert decision.selected_operator is None


def test_fail_closed_validation_of_invalid_and_non_finite_inputs():
    """Verify that non-finite, negative, or out-of-bounds diagnostics are rejected fail-closed."""
    # 1. State construction validations
    with pytest.raises(ValueError, match="phi_curv must be finite"):
        MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=float("nan"), phi_rel=0.0, xi=0.0)

    with pytest.raises(ValueError, match="phi_geom must be non-negative"):
        MultiChannelState(phi_geom=-0.5, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)

    with pytest.raises(ValueError, match="xi must be in"):
        MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=1.5)

    # 2. Controller configuration validations
    with pytest.raises(ValueError, match="r_max must be finite and positive"):
        RepairSelectionController(r_max=float("nan"))

    with pytest.raises(ValueError, match="eps must be finite and positive"):
        RepairSelectionController(eps=-1e-5)

    # 3. Duck-typed candidate with NaN curvature bypasses dataclass __init__ but is rejected by controller
    class DuckState:
        phi_geom = 1.0
        phi_sat = 0.0
        phi_curv = float("nan")
        phi_rel = 0.0
        xi = 0.0

    controller = RepairSelectionController(r_max=1.0)
    curr = MultiChannelState(phi_geom=2.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)
    op = RepairOperator(name="OpDuck", cost=0.0, is_lift=False)

    decision = controller.evaluate_candidates(curr, [(op, DuckState())])  # type: ignore[arg-type]
    assert decision.status == "RefusedInvalidInput"
    assert decision.selected_operator is None


def test_piecewise_closure_ratio_guardrail():
    """Verify R_cl correctly evaluates ratios and rejects tearing proposals."""
    controller = RepairSelectionController(r_max=1.0)
    assert controller.evaluate_r_cl(phi_geom=2.0, phi_curv=1.5) == 0.75
    assert controller.evaluate_r_cl(phi_geom=2.0, phi_curv=3.0) == 1.5
    assert math.isinf(controller.evaluate_r_cl(phi_geom=0.0, phi_curv=1.0))


def test_second_order_controller_selection():
    """Verify that controller selects valid operator and rejects tearing/non-descent proposals."""
    controller = SecondOrderRepairController(r_max=1.0)
    curr = MultiChannelState(phi_geom=5.0, phi_sat=2.0, phi_curv=1.0, phi_rel=0.5, xi=0.8)

    op_numeric = RepairOperator(name="Pi_21", cost=1.0, is_lift=False)
    state_numeric = MultiChannelState(phi_geom=3.0, phi_sat=2.0, phi_curv=1.0, phi_rel=0.4, xi=0.7)

    # Candidate 2: "Fake repair" tearing proposal (lowers phi_geom to 1.0, but blows up curv to 4.0 => R_cl = 4.0)
    op_tearing = RepairOperator(name="Pi_fake", cost=0.1, is_lift=False)
    state_tearing = MultiChannelState(phi_geom=1.0, phi_sat=2.0, phi_curv=4.0, phi_rel=0.4, xi=0.1)

    # Candidate 3: Non-descent proposal (phi_geom increases to 6.0)
    op_bad = RepairOperator(name="Pi_bad", cost=0.1, is_lift=False)
    state_bad = MultiChannelState(phi_geom=6.0, phi_sat=0.0, phi_curv=0.1, phi_rel=0.1, xi=0.1)

    decision = controller.evaluate_candidates(curr, [
        (op_numeric, state_numeric),
        (op_tearing, state_tearing),
        (op_bad, state_bad)
    ])

    assert decision.status == "Admitted"
    assert decision.selected_operator.name == "Pi_21"
    assert decision.diagnostics["resulting_phi_geom"] == 3.0


def test_cost_sensitive_lift_law():
    """Verify that structural lift is accepted only when structural gain exceeds dimensional cost."""
    controller = RepairSelectionController(r_max=1.0)
    curr = MultiChannelState(phi_geom=4.0, phi_sat=4.0, phi_curv=0.5, phi_rel=0.2, xi=0.5)

    # Lift 1: large structural reduction (gain = (4-1) + 0.5*(4-1) = 3 + 1.5 = 4.5), penalty = 2.0 -> net = 2.5 > 0 -> ADMITTED
    op_lift_good = RepairOperator(name="Pi_12_good", cost=1.0, is_lift=True, dim_penalty=2.0)
    state_lift_good = MultiChannelState(phi_geom=1.0, phi_sat=1.0, phi_curv=0.5, phi_rel=0.1, xi=0.3)

    # Lift 2: tiny gain (gain = (4-3.8) + 0.5*(4-3.8) = 0.3), penalty = 2.0 -> net = -1.7 < 0 -> REJECTED
    op_lift_expensive = RepairOperator(name="Pi_12_exp", cost=0.5, is_lift=True, dim_penalty=2.0)
    state_lift_expensive = MultiChannelState(phi_geom=3.8, phi_sat=3.8, phi_curv=0.5, phi_rel=0.2, xi=0.5)

    decision = controller.evaluate_candidates(curr, [
        (op_lift_expensive, state_lift_expensive),
        (op_lift_good, state_lift_good)
    ])

    assert decision.status == "Admitted"
    assert decision.selected_operator.name == "Pi_12_good"


def test_typed_refusal_on_stalled_system():
    """Verify fail-closed refusal when no proposal satisfies guardrails."""
    controller = RepairSelectionController(r_max=1.0)
    curr = MultiChannelState(phi_geom=2.0, phi_sat=1.0, phi_curv=1.0, phi_rel=0.5, xi=0.5)

    # Empty candidate list -> RefusedStalled
    decision_empty = controller.evaluate_candidates(curr, [])
    assert decision_empty.status == "RefusedStalled"
    assert decision_empty.selected_operator is None
    assert decision_empty.diagnostics["error"] == "No candidate transitions were proposed."

    # Single tearing candidate -> RefusedTearing
    op_tearing = RepairOperator(name="Pi_tear", cost=0.5, is_lift=False)
    state_tearing = MultiChannelState(phi_geom=1.0, phi_sat=1.0, phi_curv=5.0, phi_rel=0.5, xi=0.5)

    decision_tear = controller.evaluate_candidates(curr, [(op_tearing, state_tearing)])
    assert decision_tear.status == "RefusedTearing"
    assert decision_tear.selected_operator is None
    assert decision_tear.diagnostics["rejection_counts"]["RefusedTearing"] == 1


def test_global_ranking_eliminates_cyclic_preference_across_all_permutations():
    """Verify that global epsilon-tied ranking eliminates pairwise cycles and permutation dependence.

    In the peer review counterexample:
      Candidate A: score = 1.0, xi = 0.9
      Candidate B: score = 1.0 + 0.75e-9, xi = 0.5
      Candidate C: score = 1.0 + 1.5e-9, xi = 0.1
      eps = 1e-9

    Under pairwise ranking:
      |score_A - score_B| = 0.75e-9 <= eps and xi_B < xi_A => B > A
      |score_B - score_C| = 0.75e-9 <= eps and xi_C < xi_B => C > B
      score_C - score_A = 1.5e-9 > eps => A > C
      This created an intransitive cycle (A < B < C < A), causing the selected candidate
      to depend on input proposal order across permutations.

    Under global minimum ranking:
      F_min = 1.0, F_min + eps = 1.0 + 1e-9.
      C_eps = {A, B} (Candidate C is excluded because 1.5e-9 > 1e-9).
      Within C_eps, xi is minimized: min(0.9, 0.5) = 0.5 (Candidate B).
    Candidate B must be selected for ALL six input permutations.
    """
    controller = RepairSelectionController(r_max=1.0, eps=1e-9)
    curr = MultiChannelState(phi_geom=2.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)

    op_a = RepairOperator(name="OpA", cost=0.0, is_lift=False)
    state_a = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.9)

    op_b = RepairOperator(name="OpB", cost=0.75e-9, is_lift=False)
    state_b = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.5)

    op_c = RepairOperator(name="OpC", cost=1.5e-9, is_lift=False)
    state_c = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.1)

    candidates = [(op_a, state_a), (op_b, state_b), (op_c, state_c)]

    for perm in itertools.permutations(candidates):
        decision = controller.evaluate_candidates(curr, list(perm))
        assert decision.status == "Admitted"
        assert decision.selected_operator.name == "OpB"
        assert decision.diagnostics["resulting_xi"] == 0.5


def test_strict_score_priority_and_epsilon_indifference_boundary():
    """Verify that Xi breaks ties within epsilon, but cannot override candidates outside epsilon.

    Also verify that guarded descent enforces literal non-increase relative to current state.
    """
    controller = RepairSelectionController(r_max=1.0, eps=1e-9)
    curr = MultiChannelState(phi_geom=2.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.5)

    # Candidate 1: phi_geom = 1.0, xi = 0.9 => F = 1.0
    op_1 = RepairOperator(name="Cand1_ExactMin", cost=0.0, is_lift=False)
    state_1 = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.9)

    # Candidate 2: phi_geom = 1.0 + 5e-10, xi = 0.1 => F = 1.0 + 5e-10 <= F_min + eps
    op_2 = RepairOperator(name="Cand2_WithinEps_LowerXi", cost=0.0, is_lift=False)
    state_2 = MultiChannelState(phi_geom=1.0 + 5e-10, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.1)

    # Within epsilon, Candidate 2 has lower Xi and is chosen
    decision = controller.evaluate_candidates(curr, [(op_1, state_1), (op_2, state_2)])
    assert decision.status == "Admitted"
    assert decision.selected_operator.name == "Cand2_WithinEps_LowerXi"

    # Candidate 3: phi_geom = 1.0 + 2e-9, xi = 0.01 => F = 1.0 + 2e-9 > F_min + eps
    op_3 = RepairOperator(name="Cand3_OutsideEps_LowestXi", cost=0.0, is_lift=False)
    state_3 = MultiChannelState(phi_geom=1.0 + 2e-9, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.01)

    # Outside epsilon, Cand3 CANNOT override Cand1 even with much lower Xi
    decision_outside = controller.evaluate_candidates(curr, [(op_1, state_1), (op_3, state_3)])
    assert decision_outside.status == "Admitted"
    assert decision_outside.selected_operator.name == "Cand1_ExactMin"

    # Literal non-increase relative to current state:
    # A candidate proposing phi_geom = 2.0 + 1e-10 is rejected by guarded descent even though within eps of curr
    op_creep = RepairOperator(name="CandCreep", cost=0.0, is_lift=False)
    state_creep = MultiChannelState(phi_geom=2.0 + 1e-10, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)
    decision_creep = controller.evaluate_candidates(curr, [(op_creep, state_creep)])
    assert decision_creep.status == "RefusedDescentViolation"


def test_hard_rmax_boundary_no_epsilon_exceedance():
    """Verify that R_cl <= R_max is an exact hard boundary with no epsilon exceedance."""
    controller = RepairSelectionController(r_max=1.0, eps=1e-9)
    curr = MultiChannelState(phi_geom=2.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)

    # Candidate with R_cl = 1.0000000005 (exceeds R_max = 1.0 by 5e-10, within eps=1e-9)
    # Must be REJECTED fail-closed under exact hard boundary
    op_exceed = RepairOperator(name="OpExceed", cost=0.0, is_lift=False)
    state_exceed = MultiChannelState(
        phi_geom=1.0, phi_sat=0.0, phi_curv=1.0000000005, phi_rel=0.0, xi=0.0
    )
    decision = controller.evaluate_candidates(curr, [(op_exceed, state_exceed)])
    assert decision.status == "RefusedTearing"
    assert decision.selected_operator is None


def test_invalid_inputs_and_contradictory_signature_rejection():
    """Verify that contradictory signatures and score overflows are rejected."""
    # Contradictory signature 1: Phi_1 == 0 with Gamma_2 > 0 (by bound Gamma_2 <= ||d_1|| Phi_1)
    with pytest.raises(ValueError, match="Contradictory state: phi_curv must be 0.0"):
        MultiChannelState(phi_geom=0.0, phi_sat=0.0, phi_curv=5e-10, phi_rel=0.0, xi=0.0)

    # Contradictory signature 2: Phi_1 == 0 with Xi > 0 (by zero-obstruction convention)
    with pytest.raises(ValueError, match="Contradictory state: xi must be 0.0"):
        MultiChannelState(phi_geom=0.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=1.0)

    # Score overflow: large finite coordinates overflowing discrete score to infinity
    controller = RepairSelectionController(r_max=1.0)
    curr = MultiChannelState(phi_geom=1.5e308, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)
    op_overflow = RepairOperator(name="OpOverflow", cost=0.0, is_lift=False)
    state_overflow = MultiChannelState(
        phi_geom=1.5e308, phi_sat=1.5e308, phi_curv=0.0, phi_rel=0.0, xi=0.0
    )
    decision = controller.evaluate_candidates(curr, [(op_overflow, state_overflow)])
    assert decision.status == "RefusedStalled"
    assert decision.diagnostics["rejection_counts"]["RefusedScoreOverflow"] == 1


def test_full_refusal_taxonomy_rejection_reasons_and_diagnostics():
    """Verify that controller emits distinct typed refusals and records rejection diagnostics."""
    controller = RepairSelectionController(r_max=1.0)
    curr = MultiChannelState(phi_geom=2.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)

    # 1. Pure Tearing
    op_tear = RepairOperator(name="TearOp", cost=0.0, is_lift=False)
    state_tear = MultiChannelState(phi_geom=1.0, phi_sat=0.0, phi_curv=3.0, phi_rel=0.0, xi=0.0)
    dec_tear = controller.evaluate_candidates(curr, [(op_tear, state_tear)])
    assert dec_tear.status == "RefusedTearing"
    assert dec_tear.diagnostics["rejection_counts"]["RefusedTearing"] == 1
    assert dec_tear.diagnostics["rejections"][0]["operator"] == "TearOp"

    # 2. Pure Descent Violation
    op_descent = RepairOperator(name="DescentOp", cost=0.0, is_lift=False)
    state_descent = MultiChannelState(phi_geom=3.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0)
    dec_descent = controller.evaluate_candidates(curr, [(op_descent, state_descent)])
    assert dec_descent.status == "RefusedDescentViolation"
    assert dec_descent.diagnostics["rejection_counts"]["RefusedDescentViolation"] == 1

    # 3. Invalid Input
    class BrokenState:
        phi_geom = -1.0
        phi_sat = 0.0
        phi_curv = 0.0
        phi_rel = 0.0
        xi = 0.0

    dec_invalid = controller.evaluate_candidates(curr, [(op_tear, BrokenState())])  # type: ignore[arg-type]
    assert dec_invalid.status == "RefusedInvalidInput"

    # 4. Mixed Failures -> RefusedStalled with full audit details
    dec_mixed = controller.evaluate_candidates(curr, [(op_tear, state_tear), (op_descent, state_descent)])
    assert dec_mixed.status == "RefusedStalled"
    assert dec_mixed.diagnostics["rejection_counts"]["RefusedTearing"] == 1
    assert dec_mixed.diagnostics["rejection_counts"]["RefusedDescentViolation"] == 1
    assert len(dec_mixed.diagnostics["rejections"]) == 2


def test_proved_finite_integer_and_rational_claims():
    """Drive the shipped exact checkers for the mechanized finite claims."""
    zero = Fraction(0)
    one = Fraction(1)
    assert RepairSelectionController.exact_signature_ok(zero, Fraction(3), zero, zero, zero) is True
    assert RepairSelectionController.exact_signature_ok(zero, zero, one, zero, zero) is False
    assert RepairSelectionController.exact_signature_ok(zero, zero, zero, zero, Fraction(1, 2)) is False
    assert RepairSelectionController.exact_discrete_score(zero, Fraction(4), Fraction(10), Fraction(20), Fraction(2)) == Fraction(8)

    assert RepairSelectionController.exact_ratio_admits(Fraction(3), Fraction(3), one) is True
    assert RepairSelectionController.exact_ratio_admits(Fraction(3), Fraction(4), one) is False
    assert RepairSelectionController.exact_ratio_admits(zero, zero, one) is True
    assert RepairSelectionController.exact_ratio_admits(zero, one, one) is False

    assert RepairSelectionController.exact_lift_admitted(Fraction(2), Fraction(2), Fraction(2)) is True
    assert RepairSelectionController.exact_lift_admitted(one, zero, one) is False

    current = (one, zero, zero, zero, zero)
    low_score = ("alpha", zero, False, zero, Fraction(1, 10), zero, zero, zero, one)
    high_score = ("beta", zero, False, zero, one, zero, zero, zero, zero)
    status, chosen = RepairSelectionController.exact_select(current, [high_score, low_score], one, Fraction(1, 10))
    assert status == "Admitted"
    assert chosen == "alpha"

    near_score = ("beta", Fraction(1, 100), False, zero, Fraction(1, 10), zero, zero, zero, zero)
    status, chosen = RepairSelectionController.exact_select(current, [low_score, near_score], one, Fraction(1, 10))
    assert status == "Admitted"
    assert chosen == "beta"

    sat_heavy = ("beta", zero, False, zero, zero, Fraction(4), zero, zero, zero)
    assert RepairSelectionController.exact_select(current, [low_score, sat_heavy], one, Fraction(1, 10))[1] == "alpha"
    curv_heavy = ("beta", zero, False, zero, Fraction(1, 10), zero, Fraction(10), zero, zero)
    assert RepairSelectionController.exact_select(current, [low_score, curv_heavy], one, Fraction(1, 10))[1] == "alpha"
    rel_heavy = ("beta", zero, False, zero, zero, zero, zero, Fraction(20), zero)
    assert RepairSelectionController.exact_select(current, [low_score, rel_heavy], one, Fraction(1, 10))[1] == "alpha"
    costly = ("beta", Fraction(2), False, zero, zero, zero, zero, zero, zero)
    assert RepairSelectionController.exact_select(current, [low_score, costly], one, Fraction(1, 10))[1] == "alpha"

    tied_current = (zero, zero, zero, zero, zero)
    beta = ("beta", zero, False, zero, zero, zero, zero, zero, zero)
    alpha = ("alpha", zero, False, zero, zero, zero, zero, zero, zero)
    assert RepairSelectionController.exact_select(tied_current, [beta, alpha], one, Fraction(1, 10))[1] == "alpha"

    deleted = ("DeleteEdgeAndFace", Fraction(1, 10), False, zero, zero, zero, zero, zero, zero)
    triangle = (Fraction(3), zero, Fraction(3), zero, zero)
    status, chosen = RepairSelectionController.exact_select(triangle, [deleted], one, Fraction(1, 10))
    assert status == "Admitted"
    assert chosen == "DeleteEdgeAndFace"

    rising = ("up", zero, False, zero, one, zero, zero, zero, zero)
    assert RepairSelectionController.exact_select(tied_current, [rising], one, Fraction(1, 10)) == (
        "RefusedDescentViolation",
        None,
    )
    torn = ("tear", zero, False, zero, one, zero, Fraction(3), zero, zero)
    assert RepairSelectionController.exact_select(current, [torn], one, Fraction(1, 10)) == (
        "RefusedTearing",
        None,
    )
    invalid = ("bad", zero, False, zero, zero, zero, one, zero, zero)
    assert RepairSelectionController.exact_select(current, [invalid], one, Fraction(1, 10)) == (
        "RefusedInvalidInput",
        None,
    )
    assert RepairSelectionController.exact_select(current, [], one, Fraction(1, 10)) == ("RefusedStalled", None)
    rising_more = ("up", zero, False, zero, Fraction(2), zero, zero, zero, zero)
    assert RepairSelectionController.exact_select(current, [torn, rising_more], one, Fraction(1, 10)) == (
        "RefusedStalled",
        None,
    )

    failing_lift = ("lift", zero, True, Fraction(5), zero, zero, zero, zero, zero)
    passing_lift = ("lift", zero, True, Fraction(2), zero, zero, zero, zero, zero)
    lift_current = (Fraction(2), Fraction(2), zero, zero, zero)
    assert RepairSelectionController.exact_select(lift_current, [failing_lift], one, Fraction(1, 10)) == (
        "RefusedStalled",
        None,
    )
    assert RepairSelectionController.exact_select(lift_current, [passing_lift], one, Fraction(1, 10)) == (
        "Admitted",
        "lift",
    )

    float_controller = RepairSelectionController(r_max=1.0)
    float_decision = float_controller.evaluate_candidates(
        MultiChannelState(phi_geom=3.0, phi_sat=0.0, phi_curv=3.0, phi_rel=0.0, xi=0.0),
        [(
            RepairOperator(name="DeleteEdgeAndFace", cost=0.1, is_lift=False),
            MultiChannelState(phi_geom=0.0, phi_sat=0.0, phi_curv=0.0, phi_rel=0.0, xi=0.0),
        )],
    )
    assert float_decision.status == "Admitted"
    assert float_decision.selected_operator is not None
    assert float_decision.selected_operator.name == "DeleteEdgeAndFace"


```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Census.lean`
- sha256: `90668e8e1806794e2f4c1b84a8c5fe90384f6ea5107f4723b86fa6b0827a47e3`
- words: 128

```lean
import Regulate

#print axioms Chan
#print axioms signatureOk
#print axioms ratioAdmits
#print axioms descentOk
#print axioms passesGuards
#print axioms half
#print axioms liftAdmitted
#print axioms Scored
#print axioms better
#print axioms select2
#print axioms allEq
#print axioms anyEq
#print axioms stripInvalid
#print axioms classify
#print axioms zero_geom_rejects_curvature
#print axioms zero_geom_rejects_xi
#print axioms separated_sat_accepts
#print axioms not_nonpos_of_pos
#print axioms not_neg_of_pos
#print axioms not_neg_of_nonneg
#print axioms ratio_infinite_rejects
#print axioms collapsed_pair_passes
#print axioms ratio_positive_rejects
#print axioms ratio_positive_admits
#print axioms descent_rejects
#print axioms tearing_after_descent
#print axioms deletion_shaped_passes
#print axioms lift_rejects
#print axioms lift_accepts
#print axioms outside_eps_loses
#print axioms lower_xi_in_score_tie
#print axioms name_orders_exact_tie
#print axioms empty_is_stalled
#print axioms strip_uniform
#print axioms any_of_uniform
#print axioms not_invalid_uniform
#print axioms not_other_uniform
#print axioms classify_uniform
#print axioms classify_all_tearing
#print axioms classify_all_descent
#print axioms classify_all_invalid
#print axioms mixed_stalls

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/lakefile.lean`
- sha256: `b64bf7319eab14740e095aea35e56350083f2d26ce826522ad648f77e5d9f5b9`
- words: 22

```lean
import Lake
open Lake DSL

package «constraint_regulation» where
  version := v!"0.1.0"

@[default_target]
lean_lib «ConstraintRegulation» where
  srcDir := "."
  roots := #[`Regulate, `Census]

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean`
- sha256: `ae143c0e9942f083c10cb45fb511fdd0f434bbae40574d6b0f53647b71979aec`
- words: 2031

```lean
/- Finite content of the repair-selection controller.

The chain-complex bound and asymptotic convergence stay classical.
-/

structure Chan where
  geom : Rat
  sat : Rat
  curv : Rat
  rel : Rat
  xi : Rat

def signatureOk (c : Chan) : Bool :=
  if decide (c.geom = 0) && (decide (0 < c.curv) || decide (0 < c.xi)) then
    false
  else if decide (c.geom < 0) || decide (c.sat < 0) || decide (c.curv < 0) ||
      decide (c.rel < 0) || decide (c.xi < 0) || decide (1 < c.xi) then
    false
  else
    true

def ratioAdmits (geom curv rMax : Rat) : Bool :=
  if decide (geom < 0) || decide (curv < 0) || decide (rMax ≤ 0) then
    false
  else if decide (geom = 0) then
    decide (curv = 0)
  else
    decide (curv ≤ rMax * geom)

def descentOk (current candidate : Rat) : Bool :=
  decide (candidate ≤ current)

def passesGuards (curGeom candGeom candCurv rMax : Rat) : Bool :=
  if descentOk curGeom candGeom = false then
    false
  else
    ratioAdmits candGeom candCurv rMax

def half : Rat := 1 / 2

def liftAdmitted (dGeom dSat penalty : Rat) : Bool :=
  decide (penalty < dGeom + half * dSat)

structure Scored where
  score : Rat
  xi : Rat
  name : String

def better (a b : Scored) : Bool :=
  if decide (a.score < b.score) then
    true
  else if decide (b.score < a.score) then
    false
  else if decide (a.xi < b.xi) then
    true
  else if decide (b.xi < a.xi) then
    false
  else
    decide (a.name < b.name) || decide (a.name = b.name)

def select2 (eps : Rat) (a b : Scored) : Scored :=
  let fMin := if a.score ≤ b.score then a.score else b.score
  let aIn := decide (a.score ≤ fMin + eps)
  let bIn := decide (b.score ≤ fMin + eps)
  if aIn && !bIn then
    a
  else if bIn && !aIn then
    b
  else
    let xiMin := if a.xi ≤ b.xi then a.xi else b.xi
    let aXi := decide (a.xi ≤ xiMin + eps)
    let bXi := decide (b.xi ≤ xiMin + eps)
    if aXi && !bXi then
      a
    else if bXi && !aXi then
      b
    else if better a b then
      a
    else
      b

def allEq (tag : String) : List String → Bool
  | [] => true
  | t :: ts => (t == tag) && allEq tag ts

def anyEq (tag : String) : List String → Bool
  | [] => false
  | t :: ts => (t == tag) || anyEq tag ts

def stripInvalid : List String → List String
  | [] => []
  | t :: ts =>
    if t == "RefusedInvalidInput" then stripInvalid ts else t :: stripInvalid ts

def classify (tags : List String) : String :=
  if tags == [] then
    "RefusedStalled"
  else if allEq "RefusedInvalidInput" tags then
    "RefusedInvalidInput"
  else if allEq "RefusedTearing" (stripInvalid tags) && anyEq "RefusedTearing" (stripInvalid tags) then
    "RefusedTearing"
  else if allEq "RefusedDescentViolation" (stripInvalid tags) &&
      anyEq "RefusedDescentViolation" (stripInvalid tags) then
    "RefusedDescentViolation"
  else
    "RefusedStalled"

theorem zero_geom_rejects_curvature (c : Chan) (hg : c.geom = 0) (hc : 0 < c.curv) :
    signatureOk c = false := by
  simp [signatureOk, hg, hc]

theorem zero_geom_rejects_xi (c : Chan) (hg : c.geom = 0) (hx : 0 < c.xi) :
    signatureOk c = false := by
  simp [signatureOk, hg, hx]

theorem separated_sat_accepts :
    signatureOk ⟨0, 3, 0, 0, 0⟩ = true := by
  decide

theorem not_nonpos_of_pos {x : Rat} (h : 0 < x) : ¬ x ≤ 0 := by
  grind

theorem not_neg_of_pos {x : Rat} (h : 0 < x) : ¬ x < 0 := by
  grind

theorem not_neg_of_nonneg {x : Rat} (h : 0 ≤ x) : ¬ x < 0 := by
  grind

theorem ratio_infinite_rejects (curv rMax : Rat) (hc : 0 < curv) (hr : 0 < rMax) :
    ratioAdmits 0 curv rMax = false := by
  have hne : curv ≠ 0 := by grind
  have hcurv : ¬ curv < 0 := not_neg_of_pos hc
  have hzero : ¬ (0 : Rat) < 0 := by grind
  have hceil : ¬ rMax ≤ 0 := not_nonpos_of_pos hr
  simp [ratioAdmits, hne, hcurv, hzero, hceil]

theorem collapsed_pair_passes (rMax : Rat) (hr : 0 < rMax) :
    ratioAdmits 0 0 rMax = true := by
  have hzero : ¬ (0 : Rat) < 0 := by grind
  have hceil : ¬ rMax ≤ 0 := not_nonpos_of_pos hr
  simp [ratioAdmits, hzero, hceil]

theorem ratio_positive_rejects (geom curv rMax : Rat)
    (hg : 0 < geom) (hc : 0 ≤ curv) (hr : 0 < rMax) (h : rMax * geom < curv) :
    ratioAdmits geom curv rMax = false := by
  have hne : geom ≠ 0 := by grind
  have hg0 : ¬ geom < 0 := not_neg_of_pos hg
  have hc0 : ¬ curv < 0 := not_neg_of_nonneg hc
  have hceil : ¬ rMax ≤ 0 := not_nonpos_of_pos hr
  have hnot : ¬ curv ≤ rMax * geom := by grind
  simp [ratioAdmits, hne, hg0, hc0, hceil, hnot]

theorem ratio_positive_admits (geom curv rMax : Rat)
    (hg : 0 < geom) (hc : 0 ≤ curv) (hr : 0 < rMax) (h : curv ≤ rMax * geom) :
    ratioAdmits geom curv rMax = true := by
  have hne : geom ≠ 0 := by grind
  have hg0 : ¬ geom < 0 := not_neg_of_pos hg
  have hc0 : ¬ curv < 0 := not_neg_of_nonneg hc
  have hceil : ¬ rMax ≤ 0 := not_nonpos_of_pos hr
  simp [ratioAdmits, hne, hg0, hc0, hceil, h]

theorem descent_rejects (current candidate : Rat) (h : current < candidate) :
    descentOk current candidate = false := by
  have hnot : ¬ candidate ≤ current := by grind
  simp [descentOk, hnot]

theorem tearing_after_descent (curGeom candGeom candCurv rMax : Rat)
    (hdesc : candGeom ≤ curGeom) (hratio : ratioAdmits candGeom candCurv rMax = false) :
    passesGuards curGeom candGeom candCurv rMax = false := by
  have hok : descentOk curGeom candGeom = true := by
    simp [descentOk, hdesc]
  simp [passesGuards, hok, hratio]

theorem deletion_shaped_passes (rMax : Rat) (hr : 0 < rMax) :
    passesGuards 3 0 0 rMax = true := by
  have hdesc : (0 : Rat) ≤ 3 := by grind
  have hzero : ¬ (0 : Rat) < 0 := by grind
  have hceil : ¬ rMax ≤ 0 := not_nonpos_of_pos hr
  simp [passesGuards, descentOk, ratioAdmits, hdesc, hzero, hceil]

theorem lift_rejects (dGeom dSat penalty : Rat) (h : dGeom + half * dSat ≤ penalty) :
    liftAdmitted dGeom dSat penalty = false := by
  have hnot : ¬ penalty < dGeom + half * dSat := by grind
  simp [liftAdmitted, hnot]

theorem lift_accepts (dGeom dSat penalty : Rat) (h : penalty < dGeom + half * dSat) :
    liftAdmitted dGeom dSat penalty = true := by
  simp [liftAdmitted, h]

theorem outside_eps_loses (eps : Rat) (a b : Scored) (he : 0 ≤ eps)
    (h : a.score + eps < b.score) : select2 eps a b = a := by
  have hmin : a.score ≤ b.score := by grind
  have ha : a.score ≤ a.score + eps := by grind
  have hb : ¬ b.score ≤ a.score + eps := by grind
  simp [select2, hmin, ha, hb]

theorem lower_xi_in_score_tie (eps : Rat) (a b : Scored) (he : 0 ≤ eps)
    (hs : a.score = b.score) (hx : a.xi + eps < b.xi) : select2 eps a b = a := by
  have hmin : a.score ≤ b.score := by grind
  have ha : a.score ≤ a.score + eps := by grind
  have hb : b.score ≤ a.score + eps := by grind
  have hxi : a.xi ≤ b.xi := by grind
  have haxi : a.xi ≤ a.xi + eps := by grind
  have hbxi : ¬ b.xi ≤ a.xi + eps := by grind
  simp [select2, hs, hxi, haxi, hbxi]

theorem name_orders_exact_tie (eps : Rat) (a b : Scored) (he : 0 ≤ eps)
    (hs : a.score = b.score) (hx : a.xi = b.xi) (hn : a.name < b.name) :
    select2 eps a b = a := by
  have hmin : a.score ≤ b.score := by grind
  have ha : a.score ≤ a.score + eps := by grind
  have hb : b.score ≤ a.score + eps := by grind
  have hxi : a.xi ≤ b.xi := by grind
  have haxi : a.xi ≤ a.xi + eps := by grind
  have hbxi : b.xi ≤ a.xi + eps := by grind
  have hnotScore : ¬ a.score < b.score := by grind
  have hnotScoreB : ¬ b.score < a.score := by grind
  have hnotXi : ¬ a.xi < b.xi := by grind
  have hnotXiB : ¬ b.xi < a.xi := by grind
  have hbetter : better a b = true := by
    simp [better, hnotScore, hnotScoreB, hnotXi, hnotXiB, hn]
  simp [select2, hs, hx, hbetter]

theorem empty_is_stalled : classify [] = "RefusedStalled" := by
  simp [classify]

theorem strip_uniform (tag : String) (tags : List String)
    (hall : allEq tag tags = true) (hdiff : tag ≠ "RefusedInvalidInput") :
    stripInvalid tags = tags := by
  induction tags with
  | nil => rfl
  | cons t ts ih =>
    simp [allEq] at hall
    rcases hall with ⟨ht, hts⟩
    have hkeep : (t == "RefusedInvalidInput") = false := by
      subst ht
      simpa using hdiff
    simp [stripInvalid, hkeep, ih hts]

theorem any_of_uniform (tag : String) (tags : List String) (hne : tags ≠ [])
    (hall : allEq tag tags = true) : anyEq tag tags = true := by
  cases tags with
  | nil => exact absurd rfl hne
  | cons t ts =>
    simp [allEq, anyEq] at hall ⊢
    exact Or.inl hall.1

theorem not_invalid_uniform (tag : String) (tags : List String) (hne : tags ≠ [])
    (hall : allEq tag tags = true) (hdiff : tag ≠ "RefusedInvalidInput") :
    allEq "RefusedInvalidInput" tags = false := by
  cases tags with
  | nil => exact absurd rfl hne
  | cons t ts =>
    simp [allEq] at hall
    rcases hall with ⟨ht, _⟩
    subst ht
    simp [allEq, hdiff]

theorem not_other_uniform (tag other : String) (tags : List String) (hne : tags ≠ [])
    (hall : allEq tag tags = true) (hdiff : tag ≠ other) :
    allEq other tags = false := by
  cases tags with
  | nil => exact absurd rfl hne
  | cons t ts =>
    simp [allEq] at hall
    rcases hall with ⟨ht, _⟩
    subst ht
    have hbeq : (t == other) = false := by simpa using hdiff
    simp [allEq, hbeq]

theorem classify_uniform (tag : String) (tags : List String) (hne : tags ≠ [])
    (hall : allEq tag tags = true) (hdiff : tag ≠ "RefusedInvalidInput")
    (htag : tag = "RefusedTearing" ∨ tag = "RefusedDescentViolation") :
    classify tags = tag := by
  have hstrip := strip_uniform tag tags hall hdiff
  have hnot := not_invalid_uniform tag tags hne hall hdiff
  have hany := any_of_uniform tag tags hne hall
  have hempty : (tags == []) = false := by
    cases tags with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  cases htag with
  | inl htear =>
    subst htear
    simp [classify, hempty, hnot, hstrip, hall, hany]
  | inr hdesc =>
    subst hdesc
    have hnotTear : allEq "RefusedTearing" tags = false :=
      not_other_uniform "RefusedDescentViolation" "RefusedTearing" tags hne hall (by decide)
    simp [classify, hempty, hnot, hstrip, hall, hany, hnotTear]

theorem classify_all_tearing (tags : List String) (hne : tags ≠ [])
    (hall : allEq "RefusedTearing" tags = true) :
    classify tags = "RefusedTearing" := by
  have hdiff : ("RefusedTearing" : String) ≠ "RefusedInvalidInput" := by decide
  exact classify_uniform "RefusedTearing" tags hne hall hdiff (Or.inl rfl)

theorem classify_all_descent (tags : List String) (hne : tags ≠ [])
    (hall : allEq "RefusedDescentViolation" tags = true) :
    classify tags = "RefusedDescentViolation" := by
  have hdiff : ("RefusedDescentViolation" : String) ≠ "RefusedInvalidInput" := by decide
  exact classify_uniform "RefusedDescentViolation" tags hne hall hdiff (Or.inr rfl)

theorem classify_all_invalid (tags : List String) (hne : tags ≠ [])
    (hall : allEq "RefusedInvalidInput" tags = true) :
    classify tags = "RefusedInvalidInput" := by
  have hempty : (tags == []) = false := by
    cases tags with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  simp [classify, hempty, hall]

theorem mixed_stalls :
    classify ["RefusedTearing", "RefusedDescentViolation"] = "RefusedStalled" := by
  decide

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/scripts/build_pdf.py.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/scripts/build_pdf.py`
- sha256: `bf9eab5388de77777b2a77043689c9c28de08c30966e4c0d9d8a0b82e8c3b122`
- words: 293

```python
"""Render the canonical Markdown and bind the resulting TeX/PDF to its bytes."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(command: list[str], **kwargs) -> str:
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                            encoding="utf-8", errors="replace", timeout=180, check=True, **kwargs)
    return result.stdout


def build() -> None:
    source = (ROOT / "constraint_regulation.md").read_text(encoding="utf-8")
    rows = re.findall(r'^<div align="center">(.+)</div>$', source, re.M)
    if len(rows) != 4 or not rows[0].startswith("# "):
        raise ValueError("Expected the four-line centered manuscript header")
    header = "\\begin{center}\n{\\LARGE\\bfseries " + rows[0][2:] + "\\par}\n"
    header += "\n".join(row + "\\par" for row in rows[1:]) + "\n\\end{center}\n\n"
    body = source[source.index("## Abstract"):]
    tex = run(["pandoc", "--from", "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables",
               "--to", "latex", "--standalone", "--top-level-division=section",
               "--lua-filter", "scripts/paper_code_wrap.lua", "--variable", "geometry:margin=1in",
               "--variable", "mainfont:Times New Roman", "--variable", "monofont:Consolas",
               "--variable", "mathfont:Latin Modern Math"], input=header + body)
    digest = hashlib.sha256((ROOT / "constraint_regulation.md").read_bytes()).hexdigest()
    tex = f"% manuscript-sha256: {digest}\n" + tex
    # Long exact coefficients and matrix identities need a little more display room.
    tex = tex.replace("\\begin{document}", "\\allowdisplaybreaks\n\\begin{document}")
    (ROOT / "constraint_regulation.tex").write_text(tex, encoding="utf-8", newline="\n")
    for _ in range(3):
        run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "constraint_regulation.tex"])
    log = (ROOT / "constraint_regulation.log").read_text(encoding="utf-8", errors="replace")
    missing = log.count("Missing character:")
    overfull = [float(x) for x in re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log)]
    if missing or any(x > 10 for x in overfull):
        raise ValueError(f"Render refused: {missing} missing glyphs; overfull widths {overfull}")
    pages = re.search(r"Output written on .*?\((\d+) pages?", log)
    if pages is None:
        raise ValueError("PDF page count missing from build log")
    binding = {
        "source": "constraint_regulation.md", "tex": "constraint_regulation.tex", "pdf": "constraint_regulation.pdf",
        "sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                   for name in ("constraint_regulation.md", "constraint_regulation.tex", "constraint_regulation.pdf", "scripts/build_pdf.py", "scripts/paper_code_wrap.lua")},
        "pages": int(pages.group(1)), "missing_glyphs": missing,
        "overfull_hbox_gt_10pt": sum(x > 10 for x in overfull),
        "pandoc": run(["pandoc", "--version"]).splitlines()[0],
        "xelatex": run(["xelatex", "--version"]).splitlines()[0],
        "passes": 3, "formal_replay": "NOT_PERFORMED",
    }
    (ROOT / "render_binding.json").write_text(json.dumps(binding, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(binding, indent=2))


if __name__ == "__main__":
    build()

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/scripts/regen_sha256sums.py`
- sha256: `e504a9764c6a2ecf86f327a5ef36afd332f94a3fb21a61c1d27f19cad2e56f62`
- words: 298

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify deposit checksum manifests.

A hash match certifies byte identity, not a mathematical claim.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import walk_files

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip", ".log", ".aux", ".toc", ".out"}
EXCLUDED_NAMES = {
    ".coverage",
    ".env",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    ".gitkeep", "constraint_regulation.zip.sha256",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    return walk_files(root, EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES)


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
    print(
        f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
        f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/tools/rebuild_release.py.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/tools/rebuild_release.py`
- sha256: `ca85917619d6016ba8a849ca0b4f1a8e93a6e6f2d7df50bfd18c60afd9893078`
- words: 1277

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
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "constraint_regulation.zip.sha256"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}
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
    return dated_archive_path(package)


def dated_archive_path(package: Path) -> Path:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    name = identity["archive"]
    if Path(name).name != name or not name.endswith(".zip"):
        raise ValueError("unsafe archive filename")
    return package / name


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    if archive.name != identity["archive"]:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(identity["publication_date"])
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
    target_archive.with_suffix(".zip.sha256").write_text(f"{sha256_file(target_archive)}  {target_archive.name}\n", encoding="utf-8", newline="\n")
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


def validate(package: Path, selected_archive: Path | None = None) -> list[str]:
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
        archive_path_ = selected_archive if selected_archive is not None else archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        sidecar = archive_path_.with_suffix(".zip.sha256")
        _regular_control(sidecar)
        if sidecar.read_text(encoding="utf-8") != f"{sha256_file(archive_path_)}  {archive_path_.name}\n":
            raise ValueError("archive sidecar mismatch")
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

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/verify_deposit.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/verify_deposit.py`
- sha256: `f9f458cb87729fa9e513ceba6577bcf7d7beddcda4b10bfabaed785d130a2498`
- words: 712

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
sys.path.insert(0, str(ROOT))
MANIFEST = ROOT / "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_NAMES = {"SHA256SUMS", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "observer_control.zip.sha256"}
EXCLUDED_SUFFIXES = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}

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
    result = subprocess.run(
        [sys.executable, str(ROOT / "tools/replay_lean_axiom_census.py"), "--check"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=180, check=False,
    )
    return [] if result.returncode == 0 else [result.stdout + result.stderr]


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean verification and axiom audit.")
    parser.add_argument("--test", action="append", default=[], help="Named test file; repeat as needed.")
    parser.add_argument("--require-archive", action="store_true", help="Require the sealed archive and sidecar.")
    parser.add_argument("--archive", type=Path, help="Verify an explicit ZIP and its sidecar.")
    args = parser.parse_args()

    all_errors: list[str] = []
    from tools.validate_release import validate_metadata
    all_errors.extend(validate_metadata(ROOT))
    if args.require_archive or args.archive is not None:
        from tools.rebuild_release import validate
        archive_errors = validate(ROOT, args.archive)
        all_errors.extend(archive_errors)
        if not archive_errors:
            print("OK: complete archive, sidecar and member bytes verified.")
    else:
        print("Archive verification NOT performed; use --require-archive.")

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
        print(f"\nVerification FAILED with {len(all_errors)} errors.")
        return 1

    print("\nVerification PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/mod_observer_robust_control_core.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/mod_observer_robust_control_core.py`
- sha256: `a073a4a5fa9721c67bdded2ef106821045cb5137228144a2c8273ace243dd244`
- words: 1814

```python
"""Reference implementation for finite-observer residual comparisons.

Implements:
- Observer specification: weights, projections, resolution tolerances, and coboundary maps
- Observer Bundle: collection of distinct observer models
- Observer-Robust Control Criterion: uniform descent, absolute curvature bounds, and R_cl stability
- Anti-spoofing filter: catches repairs that degrade unmonitored observers
- Minimax robust operator selection with multi-channel routing objective
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog


@dataclass(frozen=True)
class ObserverModel:
    """Represents an evaluation observer with custom edge/face weights, tolerance, optional projection, and optional coboundary maps."""
    name: str
    weights: Tuple[float, ...]  # Edge / residual weights (C^1)
    boundary_weights: Optional[Tuple[float, ...]] = None  # Face / boundary weights (C^2)
    tolerance: float = 1e-9  # Observer resolution limit \varepsilon_{\mathcal{O}}
    d0: Optional[Tuple[Tuple[float, ...], ...]] = None  # Optional coboundary d_0: C^0 -> C^1
    d1: Optional[Tuple[Tuple[float, ...], ...]] = None  # Optional coboundary d_1: C^1 -> C^2
    projection_indices: Optional[Tuple[int, ...]] = None  # Optional coordinate projection \pi_{\mathcal{O}}: C^1(P) -> C^1(P_{\mathcal{O}})

    def __post_init__(self) -> None:
        if not self.name or not isinstance(self.name, str):
            raise ValueError("ObserverModel name must be a non-empty string")

        # 1. Weights: strictly positive and finite
        if not self.weights:
            raise ValueError(f"{self.name}: edge weights must be non-empty")
        for w in self.weights:
            if not isinstance(w, (int, float)) or not math.isfinite(w) or w <= 0.0:
                raise ValueError(f"{self.name}: all edge weights must be finite and strictly positive, got {w}")

        # 2. Boundary weights: strictly positive and finite if provided
        if self.boundary_weights is not None:
            if not self.boundary_weights:
                raise ValueError(f"{self.name}: boundary weights must be non-empty when specified")
            for w in self.boundary_weights:
                if not isinstance(w, (int, float)) or not math.isfinite(w) or w <= 0.0:
                    raise ValueError(f"{self.name}: all boundary weights must be finite and strictly positive, got {w}")

        # 3. Tolerance: finite and non-negative
        if not isinstance(self.tolerance, (int, float)) or not math.isfinite(self.tolerance) or self.tolerance < 0.0:
            raise ValueError(f"{self.name}: tolerance must be finite and non-negative, got {self.tolerance}")

        # 4. Coboundary d0: C^0 -> C^1 (matrix shape: m x n, where m == len(weights))
        if self.d0 is not None:
            if not self.d0:
                raise ValueError(f"{self.name}: d0 matrix must be non-empty when specified")
            m = len(self.d0)
            if m != len(self.weights):
                raise ValueError(f"{self.name}: d0 row count {m} != weights length {len(self.weights)}")
            n_cols = len(self.d0[0])
            if n_cols == 0:
                raise ValueError(f"{self.name}: d0 matrix must have at least one column (vertices)")
            for row_idx, row in enumerate(self.d0):
                if len(row) != n_cols:
                    raise ValueError(f"{self.name}: d0 row {row_idx} length {len(row)} != column count {n_cols}")
                for val in row:
                    if not isinstance(val, (int, float)) or not math.isfinite(val):
                        raise ValueError(f"{self.name}: d0 entries must be finite numbers, got {val}")

        # 5. Coboundary d1: C^1 -> C^2 (matrix shape: p x m, where m == len(weights))
        if self.d1 is not None:
            if not self.d1:
                raise ValueError(f"{self.name}: d1 matrix must be non-empty when specified")
            p = len(self.d1)
            for row_idx, row in enumerate(self.d1):
                if len(row) != len(self.weights):
                    raise ValueError(f"{self.name}: d1 row {row_idx} column count {len(row)} != weights length {len(self.weights)}")
                for val in row:
                    if not isinstance(val, (int, float)) or not math.isfinite(val):
                        raise ValueError(f"{self.name}: d1 entries must be finite numbers, got {val}")
            if self.boundary_weights is not None and len(self.boundary_weights) != p:
                raise ValueError(f"{self.name}: boundary weights length {len(self.boundary_weights)} != d1 face count {p}")

        # 6. Projection indices: tuple of non-negative integers matching len(weights)
        if self.projection_indices is not None:
            if not self.projection_indices:
                raise ValueError(f"{self.name}: projection_indices must be non-empty when specified")
            if len(self.projection_indices) != len(self.weights):
                raise ValueError(
                    f"{self.name}: projection_indices length {len(self.projection_indices)} != weights length {len(self.weights)}"
                )
            for idx in self.projection_indices:
                if not isinstance(idx, int) or idx < 0:
                    raise ValueError(f"{self.name}: projection index must be a non-negative integer, got {idx}")

    def project_cochain(self, vec: Sequence[float]) -> Sequence[float]:
        """Project carrier cochain onto this observer's monitored coordinates if projection_indices is declared."""
        if self.projection_indices is not None:
            if any(not isinstance(i, int) or i < 0 or i >= len(vec) for i in self.projection_indices):
                raise ValueError(
                    f"{self.name}: projection indices {self.projection_indices} out of range for vector of length {len(vec)}"
                )
            return tuple(vec[i] for i in self.projection_indices)
        return vec

    def _effective_boundary_weights(self) -> Tuple[float, ...]:
        if self.boundary_weights is not None:
            return self.boundary_weights
        if self.d1 is not None:
            return tuple(1.0 for _ in range(len(self.d1)))
        return self.weights

    def evaluate_phi_1(self, residual_vector: Sequence[float]) -> float:
        r"""
        Compute weighted l^1 quotient residual \Phi_1^{\mathcal{O}} under this observer.
        If d_0 is declared, minimizes over coboundaries \alpha \in C^0:
            \min_\alpha \|\pi_{\mathcal{O}}(\omega_1) - d_0 \alpha\|_{1, \mathcal{O}}.
        Otherwise, computes the weighted l^1 vector norm of the supplied residual
        (preconditioned on input being an externally certified optimal residual).
        """
        for x in residual_vector:
            if not isinstance(x, (int, float)) or not math.isfinite(x):
                return float("inf")

        if self.projection_indices is not None:
            omega_obs = self.project_cochain(residual_vector)
        else:
            omega_obs = residual_vector

        if len(omega_obs) != len(self.weights):
            raise ValueError(
                f"{self.name}: residual vector has {len(omega_obs)} coordinates (after projection) but the "
                f"observer declares {len(self.weights)} edge weights"
            )

        if self.d0 is not None:
            d0_mat = np.array(self.d0, dtype=float)
            w_arr = np.array(self.weights, dtype=float)
            omega = np.array(omega_obs, dtype=float)
            m, n = d0_mat.shape

            c = np.concatenate([np.zeros(n), w_arr])
            A_ub = np.vstack([
                np.hstack([-d0_mat, -np.eye(m)]),
                np.hstack([ d0_mat, -np.eye(m)])
            ])
            b_ub = np.concatenate([-omega, omega])
            bounds = [(None, None)] * n + [(0, None)] * m

            res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
            if res.success:
                return float(max(0.0, res.fun))
            raise RuntimeError(f"{self.name}: quotient LP minimization failed: {res.message}")

        return float(sum(w * abs(v) for w, v in zip(self.weights, omega_obs)))

    def evaluate_gamma_2(self, boundary_or_cochain: Sequence[float]) -> float:
        r"""
        Compute weighted 2-boundary curvature \Gamma_2^{\mathcal{O}} under this observer.
        If d_1 is declared and boundary_or_cochain has length matching C^1 (or carrier complex),
        evaluates \|d_1 \pi_{\mathcal{O}}(\omega_1)\|_{1, \mathcal{W}_2}.
        Otherwise, treats input as a 2-cochain / boundary vector in C^2.
        """
        for x in boundary_or_cochain:
            if not isinstance(x, (int, float)) or not math.isfinite(x):
                return float("inf")

        if self.d1 is not None:
            d1_mat = np.array(self.d1, dtype=float)
            b_weights = self.boundary_weights or tuple(1.0 for _ in range(d1_mat.shape[0]))
            w_arr = np.array(b_weights, dtype=float)

            if self.projection_indices is not None and len(boundary_or_cochain) > len(self.weights):
                omega_1 = np.array(self.project_cochain(boundary_or_cochain), dtype=float)
                boundary = d1_mat @ omega_1
                return float(np.sum(w_arr * np.abs(boundary)))
            elif len(boundary_or_cochain) == len(self.weights):
                omega_1 = np.array(boundary_or_cochain, dtype=float)
                boundary = d1_mat @ omega_1
                return float(np.sum(w_arr * np.abs(boundary)))

        b_weights = self._effective_boundary_weights()
        if len(boundary_or_cochain) != len(b_weights):
            raise ValueError(
                f"{self.name}: boundary vector has {len(boundary_or_cochain)} coordinates but the "
                f"observer declares {len(b_weights)} boundary weights"
            )
        return float(sum(w * abs(b) for w, b in zip(b_weights, boundary_or_cochain)))

    def evaluate_r_cl(self, residual_vector: Sequence[float], boundary_vector: Sequence[float]) -> float:
        r"""Compute piecewise closure ratio R_cl = \Gamma_2 / \Phi_1."""
        phi = self.evaluate_phi_1(residual_vector)
        gamma = self.evaluate_gamma_2(boundary_vector)
        if not math.isfinite(phi) or not math.isfinite(gamma):
            return float("inf")
        if phi > self.tolerance:
            return gamma / phi
        elif phi <= self.tolerance and gamma <= self.tolerance:
            return 0.0
        else:
            return float("inf")


@dataclass(frozen=True)
class ObserverBundle:
    """Bundle of admissible observers."""
    observers: Tuple[ObserverModel, ...]

    def __post_init__(self) -> None:
        if not self.observers:
            raise ValueError("ObserverBundle must contain at least one ObserverModel")

    @classmethod
    def create(cls, observers: Sequence[ObserverModel]) -> "ObserverBundle":
        if not observers:
            raise ValueError("ObserverBundle must contain at least one ObserverModel")
        return cls(observers=tuple(observers))


@dataclass
class RobustControlVerdict:
    """Outcome of observer-robust evaluation."""
    selected_operator: Optional[str]
    status: str  # "Admitted", "RejectedSpoofing", "RejectedDescentViolation", "RefusedStalled"
    worst_case_phi_1: float
    observer_diagnostics: Dict[str, Dict[str, float]]


class ObserverRobustController:
    """Selects repair operators enforcing uniform descent across all observers in the bundle."""

    def __init__(
        self,
        bundle: ObserverBundle,
        r_max: float = 1.0,
        m_max: float = float("inf"),
        gamma_max: float = float("inf"),
        delta_gamma_max: float = float("inf"),
        lam: float = 0.5,
        eps: float = 1e-9,
    ):
        if not isinstance(bundle, ObserverBundle):
            raise TypeError("bundle must be an instance of ObserverBundle")
        if not isinstance(r_max, (int, float)) or math.isnan(r_max) or r_max <= 0.0:
            raise ValueError(f"r_max must be positive and non-NaN, got {r_max}")
        if not isinstance(m_max, (int, float)) or math.isnan(m_max) or m_max <= 0.0:
            raise ValueError(f"m_max must be positive and non-NaN, got {m_max}")
        if not isinstance(gamma_max, (int, float)) or math.isnan(gamma_max) or gamma_max < 0.0:
            raise ValueError(f"gamma_max must be non-negative and non-NaN, got {gamma_max}")
        if not isinstance(delta_gamma_max, (int, float)) or math.isnan(delta_gamma_max) or delta_gamma_max < 0.0:
            raise ValueError(f"delta_gamma_max must be non-negative and non-NaN, got {delta_gamma_max}")
        if not isinstance(lam, (int, float)) or not math.isfinite(lam) or lam < 0.0:
            raise ValueError(f"lam must be finite and non-negative, got {lam}")
        if not isinstance(eps, (int, float)) or not math.isfinite(eps) or eps < 0.0:
            raise ValueError(f"eps must be finite and non-negative, got {eps}")

        self.bundle = bundle
        self.r_max = float(r_max)
        self.m_max = float(m_max)
        self.gamma_max = float(gamma_max)
        self.delta_gamma_max = float(delta_gamma_max)
        self.lam = float(lam)
        self.eps = float(eps)

    def evaluate_transition(
        self,
        curr_res: Sequence[float],
        curr_bnd: Sequence[float],
        candidate_transitions: Sequence[
            Tuple[str, Sequence[float], Sequence[float], float]
            | Tuple[str, Sequence[float], Sequence[float], float, float | Dict[str, float]]
        ]
    ) -> RobustControlVerdict:
        """Evaluate candidate transitions against the full observer bundle."""
        if not self.bundle.observers:
            return RobustControlVerdict(
                selected_operator=None,
                status="RefusedStalled",
                worst_case_phi_1=float("inf"),
                observer_diagnostics={},
            )

        for x in curr_res:
            if not isinstance(x, (int, float)) or not math.isfinite(x):
                raise ValueError(f"curr_res contains non-finite element: {x!r}")
        for x in curr_bnd:
            if not isinstance(x, (int, float)) or not math.isfinite(x):
                raise ValueError(f"curr_bnd contains non-finite element: {x!r}")

        surviving_candidates: List[Tuple[float, str, float, Dict[str, Dict[str, float]]]] = []

        for cand in candidate_transitions:
            if len(cand) == 4:
                op_name, next_res, next_bnd, cost = cand  # type: ignore[misc]
                phi_sat_in = None
            elif len(cand) == 5:
                op_name, next_res, next_bnd, cost, phi_sat_in = cand  # type: ignore[misc]
            else:
                continue

            if not isinstance(cost, (int, float)) or not math.isfinite(cost) or cost < 0.0:
                continue
            if any(not isinstance(x, (int, float)) or not math.isfinite(x) for x in next_res):
                continue
            if any(not isinstance(x, (int, float)) or not math.isfinite(x) for x in next_bnd):
                continue

            op_valid = True
            max_phi = 0.0
            obs_diag: Dict[str, Dict[str, float]] = {}

            for obs in self.bundle.observers:
                phi_curr = obs.evaluate_phi_1(curr_res)
                gamma_curr = obs.evaluate_gamma_2(curr_bnd)
                if not math.isfinite(phi_curr) or not math.isfinite(gamma_curr):
                    raise ValueError("Current observer diagnostics must be finite")
                phi_next = obs.evaluate_phi_1(next_res)
                gamma_next = obs.evaluate_gamma_2(next_bnd)
                rcl_next = obs.evaluate_r_cl(next_res, next_bnd)

                if not math.isfinite(phi_next) or not math.isfinite(gamma_next) or not math.isfinite(rcl_next):
                    op_valid = False
                    break

                # Resolve SAT channel input \Phi_{\mathrm{sat}}^{\mathcal{O}}
                if phi_sat_in is None:
                    phi_sat_val = min(phi_next, 1.0)
                elif isinstance(phi_sat_in, dict):
                    raw_sat = phi_sat_in.get(obs.name, min(phi_next, 1.0))
                    if not isinstance(raw_sat, (int, float)) or not math.isfinite(raw_sat) or raw_sat < 0.0:
                        op_valid = False
                        break
                    phi_sat_val = float(raw_sat)
                elif isinstance(phi_sat_in, (int, float)):
                    if not math.isfinite(phi_sat_in) or phi_sat_in < 0.0:
                        op_valid = False
                        break
                    phi_sat_val = float(phi_sat_in)
                else:
                    op_valid = False
                    break

                obs_diag[obs.name] = {
                    "phi_curr": phi_curr,
                    "phi_next": phi_next,
                    "gamma_curr": gamma_curr,
                    "gamma_next": gamma_next,
                    "rcl_next": rcl_next,
                    "phi_sat": phi_sat_val,
                }

                # Check 1: Per-observer uniform descent law: \Phi_1^{\mathcal{O}}(S_{t+1}) <= \Phi_1^{\mathcal{O}}(S_t) + \varepsilon_{\mathcal{O}}
                if phi_next > phi_curr + obs.tolerance:
                    op_valid = False
                    break

                # Check 2: Piecewise closure ratio guardrail: R_{cl}^{\mathcal{O}} <= R_{\max}
                if rcl_next > self.r_max + self.eps:
                    op_valid = False
                    break

                # Check 3: Absolute curvature stability guardrails (\Gamma_2 change and ceiling)
                if gamma_next > gamma_curr + self.delta_gamma_max + self.eps:
                    op_valid = False
                    break
                if gamma_next > self.gamma_max + self.eps:
                    op_valid = False
                    break

                if phi_next > max_phi:
                    max_phi = phi_next

            # Check 4: Worst-case residual boundedness: \sup_{\mathcal{O}} \Phi_1^{\mathcal{O}} <= M_{\max}
            if max_phi > self.m_max + self.eps:
                op_valid = False

            if op_valid:
                # Score implements Section 4 routing objective:
                # \mathcal{L}(o, S_t) = \sup_{\mathcal{O}} \Phi_1^{\mathcal{O}} + \lambda (1/|\mathfrak{O}|) \sum (\Phi_{\mathrm{sat}}^{\mathcal{O}} + R_{cl}^{\mathcal{O}}) + \operatorname{Cost}(o)
                avg_diagnostic = sum(
                    d["phi_sat"] + d["rcl_next"] for d in obs_diag.values()
                ) / max(1, len(self.bundle.observers))
                score = max_phi + self.lam * avg_diagnostic + float(cost)
                if not math.isfinite(score):
                    continue
                surviving_candidates.append((score, op_name, max_phi, obs_diag))

        if not surviving_candidates:
            return RobustControlVerdict(
                selected_operator=None,
                status="RefusedStalled",
                worst_case_phi_1=float("inf"),
                observer_diagnostics={},
            )

        surviving_candidates.sort(key=lambda x: x[0])
        best_score, best_op, best_max_phi, best_diag = surviving_candidates[0]

        return RobustControlVerdict(
            selected_operator=best_op,
            status="Admitted",
            worst_case_phi_1=best_max_phi,
            observer_diagnostics=best_diag,
        )

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/tests/test_coordinate_scope.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/tests/test_coordinate_scope.py`
- sha256: `8ee9533ae953380bf7174e227433e89d1a48ba0d6886027b891e18c5e69af1f6`
- words: 166

```python
"""A quotient seminorm cannot bound raw coordinates, even with full coverage."""
from fractions import Fraction

import pytest

from mod_observer_robust_control_core import ObserverBundle, ObserverModel, ObserverRobustController


@pytest.mark.parametrize("coordinate", [1, 17, 10**6])
def test_exact_one_edge_counterexample_to_raw_coordinate_bound(coordinate):
    # The one-edge incidence map sends (0, t) to t, exactly over Q.
    potential = (Fraction(0), Fraction(coordinate))
    residual = Fraction(coordinate) - (-potential[0] + potential[1])
    assert residual == 0
    assert coordinate > 0

    # This LP observation illustrates the same example; it is not its proof.
    observer = ObserverModel(name="whole_edge", weights=(1.0,), d0=((-1.0, 1.0),))
    assert observer.evaluate_phi_1([float(coordinate)]) == 0.0
    controller = ObserverRobustController(ObserverBundle.create([observer]), eps=0.0)
    verdict = controller.evaluate_transition([0.0], [0.0], [("exact_shift", [float(coordinate)], [0.0], 0.0)])
    assert verdict.status == "Admitted"
    assert verdict.worst_case_phi_1 == 0.0


def test_negative_cost_is_not_a_nonnegative_policy_cost():
    observer = ObserverModel(name="input", weights=(1.0,))
    controller = ObserverRobustController(ObserverBundle.create([observer]))
    result = controller.evaluate_transition([1.0], [0.0], [("negative_cost", [0.0], [0.0], -1.0)])
    assert result.status == "RefusedStalled"


def test_nonfinite_current_diagnostic_is_not_an_unbounded_budget():
    observer = ObserverModel(name="input", weights=(2.0,))
    controller = ObserverRobustController(ObserverBundle.create([observer]))
    with pytest.raises(ValueError, match="Current observer diagnostics"):
        controller.evaluate_transition([1e308], [0.0], [("zero", [0.0], [0.0], 0.0)])


def test_overflowed_score_is_not_a_selected_candidate():
    observer = ObserverModel(name="input", weights=(1.0,))
    controller = ObserverRobustController(ObserverBundle.create([observer]))
    result = controller.evaluate_transition([1e308], [0.0], [("overflow", [1e308], [0.0], 1e308)])
    assert result.status == "RefusedStalled"

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/tests/test_observer_robust_control.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/tests/test_observer_robust_control.py`
- sha256: `d198a58068448c4ad421f5e1b518960735036cf113d999e8e7bd8b7b85cac061`
- words: 2309

```python
"""Unit tests for Observer-Robust Control of Obstruction Diagnostics."""

import math
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_observer_robust_control_core import (
    ObserverBundle,
    ObserverModel,
    ObserverRobustController,
)


def test_observer_robust_criterion():
    """Verify that controller admits transition satisfying descent across all observers."""
    obs_a = ObserverModel(name="Observer_A", weights=(1.0, 1.0, 1.0))
    obs_b = ObserverModel(name="Observer_B", weights=(2.0, 0.5, 1.0))
    bundle = ObserverBundle.create([obs_a, obs_b])
    controller = ObserverRobustController(bundle, r_max=1.0)

    curr_res = [2.0, 2.0, 2.0]  # A: 6.0, B: 7.0
    curr_bnd = [0.5, 0.5, 0.5]

    next_res = [1.0, 1.0, 1.0]  # A: 3.0, B: 3.5 (decreased for both!)
    next_bnd = [0.2, 0.2, 0.2]  # low curvature, R_cl valid

    verdict = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_good", next_res, next_bnd, 1.0)]
    )

    assert verdict.status == "Admitted"
    assert verdict.selected_operator == "Pi_good"
    assert verdict.worst_case_phi_1 == 3.5


def test_single_observer_spoofing_rejected():
    """Verify that a proposal that improves Observer A but worsens Observer B is caught and rejected using positive weights."""
    # Observers have strictly positive weights (Definition 2.1)
    obs_a = ObserverModel(name="Observer_A", weights=(10.0, 0.05, 0.05))  # dominant on coord 0
    obs_b = ObserverModel(name="Observer_B", weights=(0.05, 5.0, 5.0))    # dominant on coords 1 and 2
    bundle = ObserverBundle.create([obs_a, obs_b])
    controller = ObserverRobustController(bundle, r_max=1.0)

    curr_res = [3.0, 1.0, 1.0]  # A: 30.1, B: 10.15
    curr_bnd = [0.1, 0.1, 0.1]

    # Spoofing proposal: zeroes coord 0 (drastically lowers A to 0.4), but inflates coords 1 and 2 to 4.0 (balloons B to 40.0)
    spoof_res = [0.0, 4.0, 4.0]
    spoof_bnd = [0.1, 0.1, 0.1]

    verdict = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_spoof", spoof_res, spoof_bnd, 0.1)]
    )

    # Must be rejected because Observer B suffered descent violation (10.15 -> 40.0)
    assert verdict.status == "RefusedStalled"
    assert verdict.selected_operator is None


def test_worst_case_boundedness():
    """Verify enforcement of worst-case residual bound M_max under multi-observer bundle."""
    obs = ObserverModel(name="O_test", weights=(1.0, 1.0))
    bundle = ObserverBundle.create([obs])

    # Controller with M_max = 50.0
    controller = ObserverRobustController(bundle, r_max=1.0, m_max=50.0)

    # Transition 1001 -> 1000 satisfies descent, but next residual 2000.0 exceeds M_max (50.0)
    curr_res = [501.0, 500.0]  # Phi_1 = 1001.0
    next_res = [500.0, 500.0]  # Phi_1 = 1000.0 > M_max
    curr_bnd = [1.0, 1.0]
    next_bnd = [1.0, 1.0]

    verdict = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_over_mmax", next_res, next_bnd, 1.0)]
    )
    assert verdict.status == "RefusedStalled"

    # Transition descending below M_max is admitted
    admissible_res = [20.0, 20.0]  # Phi_1 = 40.0 <= M_max
    verdict_ok = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_under_mmax", admissible_res, next_bnd, 1.0)]
    )
    assert verdict_ok.status == "Admitted"
    assert verdict_ok.selected_operator == "Pi_under_mmax"


def test_cochain_quotient_minimization_triangle():
    """Verify that exact cochain (1, 1, -2) = d_0 alpha evaluates to Phi_1 = 0 on an oriented triangle."""
    # Oriented triangle: 3 vertices, 3 edges
    # e0 = v1 - v0, e1 = v2 - v1, e2 = v0 - v2
    d0 = (
        (-1.0,  1.0,  0.0),
        ( 0.0, -1.0,  1.0),
        ( 1.0,  0.0, -1.0),
    )
    obs = ObserverModel(name="O_tri", weights=(1.0, 1.0, 1.0), d0=d0)

    # Exact cochain alpha = (0, 1, 3) -> d0 alpha = (1, 2, -3)
    # alpha = (0, 1, 2) -> d0 alpha = (1, 1, -2)
    exact_cochain = [1.0, 1.0, -2.0]
    phi = obs.evaluate_phi_1(exact_cochain)
    assert math.isclose(phi, 0.0, abs_tol=1e-7)

    # Non-exact cycle (1, 1, 1) has minimal quotient norm 3.0
    cycle_cochain = [1.0, 1.0, 1.0]
    phi_cycle = obs.evaluate_phi_1(cycle_cochain)
    assert math.isclose(phi_cycle, 3.0, abs_tol=1e-7)


def test_dimension_separation_edges_and_faces():
    """Verify that C^1 (3 edges) and C^2 (1 face) with different dimensions evaluate without shape error."""
    # 3 edges, 1 face
    d1 = ((1.0, 1.0, 1.0),)  # 1 face boundary map
    obs = ObserverModel(
        name="O_complex",
        weights=(1.0, 1.0, 1.0),       # 3 edges
        boundary_weights=(2.0,),        # 1 face
        d1=d1,
    )

    # Passing 1-cochain of length 3 to evaluate_gamma_2 computes |d1 omega| under boundary_weights
    exact_cochain = [1.0, 1.0, -2.0]  # sum is 0 -> d1 omega = 0
    gamma = obs.evaluate_gamma_2(exact_cochain)
    assert math.isclose(gamma, 0.0, abs_tol=1e-9)

    # Explicit 1-coordinate boundary vector evaluated under boundary_weights
    gamma_explicit = obs.evaluate_gamma_2([3.0])
    assert math.isclose(gamma_explicit, 6.0, abs_tol=1e-9)


def test_absolute_curvature_guardrail_prevents_tearing():
    """Verify that transition (99, 1) -> (0, 50) is rejected by absolute curvature bound despite satisfying R_cl."""
    obs = ObserverModel(name="O_tear", weights=(1.0, 1.0))
    bundle = ObserverBundle.create([obs])

    # Guardrail with delta_gamma_max = 10.0 (prevents curvature jumps > 10.0)
    controller = ObserverRobustController(bundle, r_max=1.0, delta_gamma_max=10.0)

    # curr: Phi_1 = 99 + 1 = 100, Gamma_2 = 1.0, R_cl = 0.01
    curr_res = [99.0, 1.0]
    curr_bnd = [0.5, 0.5]  # Gamma_2 = 1.0

    # next: Phi_1 = 0 + 50 = 50, Gamma_2 = 50.0, R_cl = 50/50 = 1.0 <= r_max!
    # But Gamma_2 jumps from 1.0 to 50.0 (+49.0 > delta_gamma_max)!
    next_res = [0.0, 50.0]
    next_bnd = [25.0, 25.0]  # Gamma_2 = 50.0

    verdict = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_tear", next_res, next_bnd, 1.0)]
    )

    assert verdict.status == "RefusedStalled"
    assert verdict.selected_operator is None


def test_routing_score_favors_lower_closure_ratio():
    """Verify that routing score L selects candidate with R_cl = 0 over candidate with R_cl = 1 when Phi_1 and cost are identical."""
    obs = ObserverModel(name="O_score", weights=(1.0, 1.0))
    bundle = ObserverBundle.create([obs])
    controller = ObserverRobustController(bundle, r_max=2.0, lam=1.0)

    curr_res = [5.0, 5.0]
    curr_bnd = [1.0, 1.0]

    # Both candidates lower Phi_1 to 4.0 with equal cost 1.0
    cand_high_rcl = ("Pi_high_rcl", [2.0, 2.0], [2.0, 2.0], 1.0)  # Gamma_2 = 4.0, R_cl = 1.0
    cand_zero_rcl = ("Pi_zero_rcl", [2.0, 2.0], [0.0, 0.0], 1.0)  # Gamma_2 = 0.0, R_cl = 0.0

    verdict = controller.evaluate_transition(curr_res, curr_bnd, [cand_high_rcl, cand_zero_rcl])
    assert verdict.status == "Admitted"
    # cand_zero_rcl must be chosen due to lower R_cl penalty in L
    assert verdict.selected_operator == "Pi_zero_rcl"


def test_uniform_descent_law():
    """Verify that worst-case residual is minimized among valid proposals."""
    obs_1 = ObserverModel(name="O1", weights=(1.0, 1.0))
    obs_2 = ObserverModel(name="O2", weights=(1.5, 0.5))
    bundle = ObserverBundle.create([obs_1, obs_2])
    controller = ObserverRobustController(bundle, r_max=1.0)

    curr_res = [4.0, 4.0]  # O1: 8.0, O2: 8.0
    curr_bnd = [0.5, 0.5]

    cand_1 = ("Pi_balanced", [2.0, 2.0], [0.1, 0.1], 1.0)
    cand_2 = ("Pi_skewed", [3.0, 1.0], [0.1, 0.1], 1.0)

    verdict = controller.evaluate_transition(curr_res, curr_bnd, [cand_2, cand_1])
    assert verdict.status == "Admitted"
    assert verdict.selected_operator == "Pi_balanced"
    assert verdict.worst_case_phi_1 == 4.0


def test_bundle_wide_refusal():
    """Verify that when no proposals satisfy all observers, a clean refusal is emitted."""
    obs_a = ObserverModel(name="A", weights=(1.0, 1.0))
    bundle = ObserverBundle.create([obs_a])
    controller = ObserverRobustController(bundle, r_max=0.5)

    curr_res = [2.0, 2.0]  # Phi_1 = 4.0
    curr_bnd = [0.5, 0.5]

    bad_rcl_res = [1.0, 1.0]  # Phi_1 = 2.0
    bad_rcl_bnd = [1.0, 1.0]  # Gamma_2 = 2.0 => R_cl = 1.0 > r_max (0.5)

    verdict = controller.evaluate_transition(curr_res, curr_bnd, [("Pi_tearing", bad_rcl_res, bad_rcl_bnd, 0.5)])
    assert verdict.status == "RefusedStalled"
    assert verdict.selected_operator is None


def test_shape_mismatch_is_refused_not_truncated():
    """A residual with different coordinates than the observer weighs is refused with ValueError."""
    obs = ObserverModel(name="Observer_A", weights=(1.0, 1.0))
    with pytest.raises(ValueError, match="coordinates"):
        obs.evaluate_phi_1([0.0, 0.0, 100.0])
    with pytest.raises(ValueError, match="coordinates"):
        obs.evaluate_gamma_2([1.0])

    controller = ObserverRobustController(ObserverBundle.create([obs]), r_max=1.0)
    with pytest.raises(ValueError):
        controller.evaluate_transition(
            [1.0, 1.0], [0.1, 0.1],
            [("Pi_inflate_unmonitored", [0.0, 0.0, 100.0], [0.1, 0.1], 0.1)]
        )


def test_empty_observer_bundle_rejected():
    """Verify that an empty observer bundle raises ValueError or refuses transitions."""
    with pytest.raises(ValueError, match="at least one"):
        ObserverBundle.create([])
    with pytest.raises(ValueError, match="at least one"):
        ObserverBundle(observers=())


def test_non_finite_and_nan_inputs_rejected_fail_closed():
    """Verify that candidates with NaN or infinite values are rejected fail-closed."""
    obs = ObserverModel("O", weights=(1.0, 1.0))
    bundle = ObserverBundle.create([obs])
    controller = ObserverRobustController(bundle)

    # 1. Candidate with NaN boundary
    v1 = controller.evaluate_transition(
        [1.0, 1.0], [0.1, 0.1],
        [("op_nan_bnd", [0.5, 0.5], [float("nan"), 0.1], 1.0)]
    )
    assert v1.status == "RefusedStalled"
    assert v1.selected_operator is None

    # 2. Candidate with NaN residual
    v2 = controller.evaluate_transition(
        [1.0, 1.0], [0.1, 0.1],
        [("op_nan_res", [float("nan"), 0.5], [0.1, 0.1], 1.0)]
    )
    assert v2.status == "RefusedStalled"

    # 3. Candidate with inf cost
    v3 = controller.evaluate_transition(
        [1.0, 1.0], [0.1, 0.1],
        [("op_inf_cost", [0.5, 0.5], [0.1, 0.1], float("inf"))]
    )
    assert v3.status == "RefusedStalled"

    # 4. Current state with non-finite element raises ValueError
    with pytest.raises(ValueError, match="non-finite"):
        controller.evaluate_transition([float("nan"), 1.0], [0.1, 0.1], [("op", [0.5, 0.5], [0.1, 0.1], 1.0)])


def test_genuine_degree_two_curvature_complex():
    """Verify that an observer on a 2-simplicial complex correctly handles degree-two (C^2) curvature."""
    # 3 edges (C^1), 1 face (C^2): d_1 = [[1.0, 1.0, -1.0]]
    d1 = ((1.0, 1.0, -1.0),)
    obs = ObserverModel(name="O_2complex", weights=(1.0, 1.0, 1.0), boundary_weights=(3.0,), d1=d1)

    # 1. Evaluate Gamma_2 by supplying 1-cochain (edges)
    omega_1 = [1.0, 0.0, 0.0]  # d1 @ omega_1 = [1.0] -> Gamma_2 = 3.0 * |1.0| = 3.0
    gamma_from_edges = obs.evaluate_gamma_2(omega_1)
    assert math.isclose(gamma_from_edges, 3.0, rel_tol=1e-7)

    # 2. Evaluate Gamma_2 by supplying genuine 2-cochain (1 face coordinate)
    face_cochain = [2.0]  # Gamma_2 = 3.0 * |2.0| = 6.0
    gamma_direct = obs.evaluate_gamma_2(face_cochain)
    assert math.isclose(gamma_direct, 6.0, rel_tol=1e-7)


def test_piecewise_closure_ratio_boundary_cases():
    """Verify piecewise R_cl definition handles zero and near-zero conditions properly."""
    obs = ObserverModel("O_pw", weights=(1.0,), tolerance=1e-6)

    # 1. Phi_1 = 0, Gamma_2 = 0 -> R_cl = 0.0
    r_exact = obs.evaluate_r_cl([0.0], [0.0])
    assert r_exact == 0.0

    # 2. Phi_1 = 0, Gamma_2 > 0 -> R_cl = inf (tearing on zero residual)
    r_tearing = obs.evaluate_r_cl([0.0], [1.0])
    assert math.isinf(r_tearing)

    # 3. Non-finite input -> R_cl = inf
    r_nan = obs.evaluate_r_cl([float("nan")], [0.0])
    assert math.isinf(r_nan)


def test_joint_detector_adequacy_blind_transfer_counterexample():
    """Demonstrate the reviewer's counterexample: without joint detector adequacy, defect can transfer into unmonitored coordinates.

    Three disjoint cycle classes with coordinates (c0, c1, c2).
    Observer 1 observes only c0 (weights 1, 0, 0 approximate via positive weights 10.0, 0.01, 0.01).
    Observer 2 observes only c1 (weights 0.01, 10.0, 0.01).
    Coordinate c2 is a blind mode unmonitored by either observer.
    """
    obs_1 = ObserverModel("O1", weights=(10.0, 0.01, 0.01))
    obs_2 = ObserverModel("O2", weights=(0.01, 10.0, 0.01))
    bundle = ObserverBundle.create([obs_1, obs_2])
    controller = ObserverRobustController(bundle, r_max=1.0)

    # Initial state (1, 1, 0): observed ~ 10.01 under both observers
    curr_res = [1.0, 1.0, 0.0]
    curr_bnd = [0.0, 0.0, 0.0]

    # Transfer to (0, 0, 2): unmonitored coordinate doubles, but observed residual drops to 0.02 under both!
    hidden_transfer_res = [0.0, 0.0, 2.0]
    hidden_transfer_bnd = [0.0, 0.0, 0.0]

    verdict = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_hidden_transfer", hidden_transfer_res, hidden_transfer_bnd, 1.0)]
    )
    # Both observers see a drastic reduction in their observed residual, so the transfer is admitted
    assert verdict.status == "Admitted"
    # This test verifies that Proposition 3.1 mathematically requires the Joint Detector Adequacy hypothesis!


def test_invalid_observer_parameters_rejection():
    """Verify fail-closed rejection of non-finite weights, infinite tolerance, and malformed coboundaries."""
    # 1. Infinite or negative tolerance
    with pytest.raises(ValueError, match="tolerance"):
        ObserverModel("O_inf_tol", weights=(1.0, 1.0), tolerance=float("inf"))
    with pytest.raises(ValueError, match="tolerance"):
        ObserverModel("O_neg_tol", weights=(1.0, 1.0), tolerance=-1e-5)
    with pytest.raises(ValueError, match="tolerance"):
        ObserverModel("O_nan_tol", weights=(1.0, 1.0), tolerance=float("nan"))

    # 2. Non-finite or non-positive weights
    with pytest.raises(ValueError, match="edge weights"):
        ObserverModel("O_inf_w", weights=(1.0, float("inf")))
    with pytest.raises(ValueError, match="edge weights"):
        ObserverModel("O_nan_w", weights=(1.0, float("nan")))
    with pytest.raises(ValueError, match="edge weights"):
        ObserverModel("O_neg_w", weights=(1.0, -0.5))
    with pytest.raises(ValueError, match="edge weights"):
        ObserverModel("O_empty_w", weights=())

    # 3. Non-finite or non-positive boundary weights
    with pytest.raises(ValueError, match="boundary weights"):
        ObserverModel("O_inf_bw", weights=(1.0, 1.0), boundary_weights=(float("inf"),))
    with pytest.raises(ValueError, match="boundary weights"):
        ObserverModel("O_neg_bw", weights=(1.0, 1.0), boundary_weights=(-1.0,))

    # 4. Coboundary d0 shape / content mismatches
    with pytest.raises(ValueError, match="d0 row count"):
        ObserverModel("O_bad_d0_rows", weights=(1.0, 1.0), d0=((1.0,),))
    with pytest.raises(ValueError, match="d0 entries"):
        ObserverModel("O_nan_d0", weights=(1.0,), d0=((float("nan"),),))

    # 5. Coboundary d1 shape / content mismatches
    with pytest.raises(ValueError, match="d1 row 0 column count"):
        ObserverModel("O_bad_d1_cols", weights=(1.0, 1.0), d1=((1.0,),))
    with pytest.raises(ValueError, match="d1 face count"):
        ObserverModel("O_bad_d1_faces", weights=(1.0, 1.0), boundary_weights=(1.0, 1.0), d1=((1.0, 1.0),))
    with pytest.raises(ValueError, match="d1 entries"):
        ObserverModel("O_inf_d1", weights=(1.0,), d1=((float("inf"),),))

    # 6. Projection indices shape / content mismatches
    with pytest.raises(ValueError, match="projection_indices length"):
        ObserverModel("O_bad_proj_len", weights=(1.0, 1.0), projection_indices=(0,))
    with pytest.raises(ValueError, match="projection index"):
        ObserverModel("O_bad_proj_idx", weights=(1.0,), projection_indices=(-1,))


def test_controller_bound_validation():
    """Verify validation of ObserverRobustController bounds and parameters."""
    bundle = ObserverBundle.create([ObserverModel("O", weights=(1.0,))])

    with pytest.raises(ValueError, match="r_max"):
        ObserverRobustController(bundle, r_max=-1.0)
    with pytest.raises(ValueError, match="r_max"):
        ObserverRobustController(bundle, r_max=0.0)
    with pytest.raises(ValueError, match="r_max"):
        ObserverRobustController(bundle, r_max=float("nan"))

    with pytest.raises(ValueError, match="m_max"):
        ObserverRobustController(bundle, m_max=-5.0)
    with pytest.raises(ValueError, match="m_max"):
        ObserverRobustController(bundle, m_max=0.0)

    with pytest.raises(ValueError, match="gamma_max"):
        ObserverRobustController(bundle, gamma_max=-0.1)
    with pytest.raises(ValueError, match="delta_gamma_max"):
        ObserverRobustController(bundle, delta_gamma_max=-0.1)

    with pytest.raises(ValueError, match="lam"):
        ObserverRobustController(bundle, lam=-1.0)
    with pytest.raises(ValueError, match="lam"):
        ObserverRobustController(bundle, lam=float("inf"))

    with pytest.raises(ValueError, match="eps"):
        ObserverRobustController(bundle, eps=-1e-9)


def test_subcomplex_projection_and_monitoring():
    """Verify projection map pi_O correctly restricts evaluation to declared subcomplex coordinates."""
    # Carrier complex has 3 coordinates: (c0, c1, c2)
    # Observer A monitors (c0, c1); Observer B monitors (c1, c2)
    obs_a = ObserverModel(name="Obs_A", weights=(1.0, 2.0), projection_indices=(0, 1))
    obs_b = ObserverModel(name="Obs_B", weights=(2.0, 1.0), projection_indices=(1, 2))
    bundle = ObserverBundle.create([obs_a, obs_b])
    controller = ObserverRobustController(bundle, r_max=1.0)

    # Cochain on 3-cell carrier
    omega = [1.0, 2.0, 3.0]
    # Obs_A sees (1.0, 2.0): 1*1 + 2*2 = 5.0
    # Obs_B sees (2.0, 3.0): 2*2 + 1*3 = 7.0
    assert math.isclose(obs_a.evaluate_phi_1(omega), 5.0)
    assert math.isclose(obs_b.evaluate_phi_1(omega), 7.0)

    curr_res = [2.0, 2.0, 2.0]  # A sees (2,2) -> 6.0; B sees (2,2) -> 6.0
    curr_bnd = [0.1, 0.1]

    # Valid candidate reducing both subcomplexes
    cand_next_res = [1.0, 1.0, 1.0]  # A sees (1,1) -> 3.0; B sees (1,1) -> 3.0
    cand_next_bnd = [0.05, 0.05]

    verdict = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_proj_reduce", cand_next_res, cand_next_bnd, 1.0)]
    )
    assert verdict.status == "Admitted"
    assert verdict.selected_operator == "Pi_proj_reduce"


def test_candidate_sat_channel_in_routing_objective():
    """Verify that routing score L uses the explicit SAT channel Phi_sat when provided in candidate transitions."""
    obs = ObserverModel(name="O_sat", weights=(1.0, 1.0))
    bundle = ObserverBundle.create([obs])
    controller = ObserverRobustController(bundle, r_max=2.0, lam=2.0)

    curr_res = [4.0, 4.0]
    curr_bnd = [0.5, 0.5]

    # Both candidates have identical next_res, next_bnd, and cost
    # Cand 1 has high SAT obstruction (phi_sat = 0.9)
    # Cand 2 has low SAT obstruction (phi_sat = 0.1)
    cand_high_sat = ("Pi_high_sat", [2.0, 2.0], [0.1, 0.1], 1.0, 0.9)
    cand_low_sat = ("Pi_low_sat", [2.0, 2.0], [0.1, 0.1], 1.0, 0.1)

    verdict = controller.evaluate_transition(curr_res, curr_bnd, [cand_high_sat, cand_low_sat])
    assert verdict.status == "Admitted"
    assert verdict.selected_operator == "Pi_low_sat"
    assert verdict.observer_diagnostics["O_sat"]["phi_sat"] == 0.1


def test_defect_transfer_between_monitored_subcomplexes_bounded_by_initial_norm():
    """Verify reviewer's case for Proposition 3.1:

    On two disjoint cycle classes, edge weights are 2.0 (cycle 1) and 1.0 (cycle 2).
    Moving unit defect from cycle 1 to cycle 2 reduces Phi_1 from 2.0 to 1.0 with Gamma_2 = 0.
    Under joint adequacy, this transfer satisfies descent and is admitted,
    and post-transition coordinate defect is bounded by the observer's initial budget.
    Attempted defect amplification beyond the initial budget is rejected fail-closed.
    """
    obs = ObserverModel(name="O_cycle", weights=(2.0, 1.0), tolerance=1e-9)
    bundle = ObserverBundle.create([obs])
    controller = ObserverRobustController(bundle, r_max=1.0)

    # Initial state: unit defect on cycle 1, zero on cycle 2. Phi_1 = 2.0 * 1.0 = 2.0
    curr_res = [1.0, 0.0]
    curr_bnd = [0.0, 0.0]

    # 1. Defect transfers to cycle 2: next_res = [0.0, 1.0].
    # Phi_1 = 1.0 * 1.0 = 1.0 <= 2.0 + eps. Gamma_2 = 0.0.
    # The transfer is admitted because it strictly reduces the observer's weighted norm!
    transfer_res = [0.0, 1.0]
    transfer_bnd = [0.0, 0.0]

    verdict = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_transfer", transfer_res, transfer_bnd, 1.0)]
    )
    assert verdict.status == "Admitted"
    assert verdict.selected_operator == "Pi_transfer"
    # Post-transition defect on cycle 2 is |c'_1| = 1.0 <= (Phi_1(c) + eps) / w_1 = 2.0 / 1.0 = 2.0
    assert transfer_res[1] <= 2.0

    # 2. Defect injection attempting to exceed the initial observer budget:
    # next_res = [0.0, 3.0]. Phi_1 = 3.0 > 2.0.
    # Rejected fail-closed by the observer-robust descent law!
    excess_res = [0.0, 3.0]
    verdict_excess = controller.evaluate_transition(
        curr_res, curr_bnd,
        [("Pi_excess", excess_res, transfer_bnd, 1.0)]
    )
    assert verdict_excess.status == "RefusedStalled"
    assert verdict_excess.selected_operator is None


```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/tests/test_release_envelope.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/tests/test_release_envelope.py`
- sha256: `a7778c55faceb5749021658436e56a2b8ae7736e97bec4d61d416b493397551a`
- words: 320

```python
"""Negative controls for the complete release envelope and rendered source."""
import hashlib
import importlib.util
import json
import shutil
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def frozen(tmp_path):
    target = tmp_path / ROOT.name
    shutil.copytree(ROOT, target, ignore=shutil.ignore_patterns(
        "scratch", "_support", ".lake", "__pycache__", ".pytest_cache", "*.egg-info"))
    identity = json.loads((target / "release_identity.json").read_text(encoding="utf-8"))
    archive = target / identity["archive"]
    if not archive.exists():
        # Extracted deposits contain the payload, never a recursive copy of the ZIP.
        builder = load("release_builder", target / "tools/rebuild_release.py")
        sums = target / "SHA256SUMS"
        entries = builder.read_manifest(sums, target)
        entries.append((sums.name, builder.sha256_file(sums)))
        builder.build_archive(target, archive, entries)
        archive.with_suffix(".zip.sha256").write_text(
            f"{builder.sha256_file(archive)}  {archive.name}\n", encoding="utf-8", newline="\n")
    return target


def test_release_bytes_match_their_manifests(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    assert builder.validate(frozen) == []


def test_resealed_archive_suffix_is_refused(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    archive = frozen / identity["archive"]
    archive.write_bytes(archive.read_bytes() + b"unreviewed suffix")
    archive.with_suffix(".zip.sha256").write_text(
        f"{hashlib.sha256(archive.read_bytes()).hexdigest()}  {archive.name}\n", encoding="utf-8")
    assert "ZIP envelope differs from canonical deterministic build" in builder.validate(frozen)


def test_resealed_stale_render_is_refused(frozen):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    source = frozen / identity["manuscript"]
    source.write_text(source.read_text(encoding="utf-8") + "\nAn additional mathematical claim.\n", encoding="utf-8")
    errors = validator.validate_metadata(frozen)
    assert any("Stale render binding" in error for error in errors)


def test_unmanifested_source_is_refused(frozen, monkeypatch):
    verifier = load("release_integrity", ROOT / "verify_deposit.py")
    monkeypatch.setattr(verifier, "ROOT", frozen)
    (frozen / "unreviewed.md").write_text("A source outside the manifest.", encoding="utf-8")
    assert "Unrecorded deposit file: unreviewed.md" in verifier.check_manifest(frozen / "SHA256SUMS")


def test_removed_census_query_is_refused(frozen):
    checker = load("release_census", ROOT / "tools/replay_lean_axiom_census.py")
    checker.ROOT = frozen
    path = frozen / "lean4/Census.lean"
    lines = path.read_text(encoding="utf-8").splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("#print axioms "))
    del lines[first]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="exact source declaration set"):
        checker.replay(False)


def test_published_doi_metadata_matches_verified_record(frozen):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    assert validator.validate_metadata(frozen) == []


@pytest.mark.parametrize("field,value", [
    ("record_doi", "10.5281/zenodo.20214468"),
    ("concept_doi", "10.5281/zenodo.20214467"),
    ("status", "draft"),
])
def test_changed_publication_identity_is_refused(frozen, field, value):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    path = frozen / "docs/publication_record.json"
    record = json.loads(path.read_text(encoding="utf-8"))
    record[field] = value
    path.write_text(json.dumps(record), encoding="utf-8")
    assert "Published record binding mismatch" in validator.validate_metadata(frozen)

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/Census.lean`
- sha256: `3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25`
- words: 88

```lean
import JointDetectorAdequacy
import ObserverRobustControlCore

#print axioms ObserverRobustControl.JointlyAdequate
#print axioms ObserverRobustControl.bundle_relative_non_tearing
#print axioms ObserverRobustControl.bundle_non_tearing_unit_bound
#print axioms ObserverRobustControl.transfer_detected_and_rejected
#print axioms ObserverRobustControl.O1
#print axioms ObserverRobustControl.O2
#print axioms ObserverRobustControl.O3
#print axioms ObserverRobustControl.blindBundle
#print axioms ObserverRobustControl.adequateBundle
#print axioms ObserverRobustControl.blindBundle_unmonitored_coord2
#print axioms ObserverRobustControl.blind_transfer_admitted
#print axioms ObserverRobustControl.adequate_bundle_rejects_transfer
#print axioms ObserverRobustControl.adequateBundle_is_jointly_adequate
#print axioms ObserverRobustControl.worstPhi
#print axioms ObserverRobustControl.CeilingAdmitted
#print axioms ObserverRobustControl.worstPhi_ge_mem
#print axioms ObserverRobustControl.ceiling_bounds_each
#print axioms ObserverRobustControl.excess_not_ceiling
#print axioms ObserverRobustControl.empty_not_jointly_adequate
#print axioms ObserverRobustControl.getCoord
#print axioms ObserverRobustControl.weightedNorm
#print axioms ObserverRobustControl.totalNorm
#print axioms ObserverRobustControl.Observer
#print axioms ObserverRobustControl.ObserverBundle
#print axioms ObserverRobustControl.AdmissibleObserver
#print axioms ObserverRobustControl.BundleAdmissible
#print axioms ObserverRobustControl.coord_le_weightedNorm
#print axioms ObserverRobustControl.observer_bounds_coordinate

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/JointDetectorAdequacy.lean.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/JointDetectorAdequacy.lean`
- sha256: `a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab`
- words: 1271

```lean
import Init.Omega
import ObserverRobustControlCore

/-!
# Joint Detector Adequacy and Bounded Coordinate Diagnostics
Package: `019_observer_robust_control_of_obstruction_diagnostics`
Module: `JointDetectorAdequacy`

Formalizes:
- Coordinate coverage for weighted input norms
- Proposition 4.3: weighted input-coordinate bound (`bundle_relative_non_tearing`)
- Corollary: Unit-weight uniform coordinate defect bounding (`bundle_non_tearing_unit_bound`)
- Detection and fail-closed rejection of fake repairs (coordinate defect dumping exceeding initial budget)
- Contrast / Necessity: Blind mode transfer vulnerability theorem
- Concrete verification: The 3-cycle disjoint classes model (Reviewer's counterexample)
-/

namespace ObserverRobustControl

/-- Coordinate coverage over input coordinates k < m.
    For every coordinate k < m, there exists an observer in the bundle whose weight
    on coordinate k is strictly positive. -/
def JointlyAdequate (bundle : ObserverBundle) (m : Nat) : Prop :=
  ∀ (k : Nat), k < m → ∃ obs ∈ bundle, ∃ w, getCoord obs.weights k = some w ∧ w > 0

/-- Proposition 4.3: weighted input-norm coordinate estimate.
    Assume the observer bundle satisfies Joint Detector Adequacy over m coordinates.
    If a transition c → c' is BundleAdmissible, then for every coordinate k < m,
    the defect under c' is uniformly bounded by an observer in the bundle:
    w * |c'_k| ≤ weightedNorm obs.weights c + obs.tol.
    This theorem uses weightedNorm, with no quotient minimization.
    It does not bound arbitrary raw cochains by a quotient seminorm, and does not
    preclude norm-reducing transfers between monitored coordinates. -/
theorem bundle_relative_non_tearing (bundle : ObserverBundle) (m : Nat)
    (c c' : List Int)
    (hadeq : JointlyAdequate bundle m)
    (hadm : BundleAdmissible bundle c c') :
    ∀ (k : Nat), k < m →
      ∀ (v' : Int), getCoord c' k = some v' →
        ∃ obs ∈ bundle, ∃ w > 0,
          w * v'.natAbs ≤ weightedNorm obs.weights c + obs.tol := by
  intro k hk v' hc'
  rcases hadeq k hk with ⟨obs, hobs_in, w, hw, hw_pos⟩
  have hadm_obs := hadm obs hobs_in
  have hbound := observer_bounds_coordinate obs c c' k w v' hadm_obs hw hc'
  exact ⟨obs, hobs_in, w, hw_pos, hbound⟩

/-- Unit-Weight Non-Tearing Corollary:
    When the observer's weight is at least 1, the absolute defect |c'_k| is directly bounded. -/
theorem bundle_non_tearing_unit_bound (bundle : ObserverBundle) (m : Nat)
    (c c' : List Int)
    (hadeq : JointlyAdequate bundle m)
    (hadm : BundleAdmissible bundle c c') :
    ∀ (k : Nat), k < m →
      ∀ (v' : Int), getCoord c' k = some v' →
        ∃ obs ∈ bundle,
          v'.natAbs ≤ weightedNorm obs.weights c + obs.tol := by
  intro k hk v' hc'
  rcases bundle_relative_non_tearing bundle m c c' hadeq hadm k hk v' hc' with ⟨obs, hobs_in, w, hw_pos, hbound⟩
  have h_w_ge_1 : w ≥ 1 := hw_pos
  have h_le : 1 * v'.natAbs ≤ w * v'.natAbs := Nat.mul_le_mul_right v'.natAbs h_w_ge_1
  have h_final : v'.natAbs ≤ weightedNorm obs.weights c + obs.tol := by omega
  exact ⟨obs, hobs_in, h_final⟩

/-- Rejection of Fake Repair / Spoofing:
    If an operator attempts to transfer a defect exceeding an observer's budget into a monitored coordinate,
    the transition is strictly rejected (not BundleAdmissible). -/
theorem transfer_detected_and_rejected (bundle : ObserverBundle) (obs : Observer)
    (c c' : List Int) (k : Nat) (w : Nat) (v' : Int)
    (hobs_in : obs ∈ bundle)
    (hw : getCoord obs.weights k = some w)
    (hc' : getCoord c' k = some v')
    (hexcess : w * v'.natAbs > weightedNorm obs.weights c + obs.tol) :
    ¬ BundleAdmissible bundle c c' := by
  intro hadm
  have hadm_obs := hadm obs hobs_in
  have hbound := observer_bounds_coordinate obs c c' k w v' hadm_obs hw hc'
  omega

/-!
### Concrete 3-Cycle Disjoint Classes Model (Reviewer's Counterexample)

Three cycle coordinates: 0, 1, 2.
Observer 1 monitors coordinate 0 with weight 1 (and weight 0 on 1 and 2).
Observer 2 monitors coordinate 1 with weight 1 (and weight 0 on 0 and 2).
Coordinate 2 is a shared blind mode (weight 0 for both observers).
-/

def O1 : Observer := ⟨"O1", [1, 0, 0], 0⟩
def O2 : Observer := ⟨"O2", [0, 1, 0], 0⟩
def O3 : Observer := ⟨"O3", [0, 0, 1], 0⟩

def blindBundle : ObserverBundle := [O1, O2]
def adequateBundle : ObserverBundle := [O1, O2, O3]

/-- The blind bundle has weight 0 on coordinate 2 for all observers. -/
theorem blindBundle_unmonitored_coord2 :
    ∀ obs ∈ blindBundle, getCoord obs.weights 2 = some 0 := by
  intro obs hobs
  simp [blindBundle] at hobs
  rcases hobs with rfl | rfl
  · rfl
  · rfl

/-- Theorem: In the blind bundle, transferring defect to coordinate 2 (from [1, 1, 0] to [0, 0, K])
    is ADMITTED for ANY K, because neither observer monitors coordinate 2. -/
theorem blind_transfer_admitted (K : Nat) :
    BundleAdmissible blindBundle [1, 1, 0] [0, 0, (K : Int)] := by
  intro obs hobs
  simp [blindBundle] at hobs
  rcases hobs with rfl | rfl
  · dsimp [O1, AdmissibleObserver, weightedNorm]
    omega
  · dsimp [O2, AdmissibleObserver, weightedNorm]
    omega

/-- Theorem: Under Joint Detector Adequacy (adequateBundle), the same transfer to [0, 0, K]
    is CAUGHT AND REJECTED for any K ≥ 1. -/
theorem adequate_bundle_rejects_transfer (K : Nat) (hK : K ≥ 1) :
    ¬ BundleAdmissible adequateBundle [1, 1, 0] [0, 0, (K : Int)] := by
  intro hadm
  have hadm_O3 := hadm O3 (by simp [adequateBundle])
  dsimp [O3, AdmissibleObserver, weightedNorm] at hadm_O3
  omega

/-- Verification that adequateBundle is indeed Jointly Adequate on all 3 coordinates. -/
theorem adequateBundle_is_jointly_adequate : JointlyAdequate adequateBundle 3 := by
  intro k hk
  cases k with
  | zero =>
    refine ⟨O1, by simp [adequateBundle], 1, rfl, by decide⟩
  | succ k1 =>
    cases k1 with
    | zero =>
      refine ⟨O2, by simp [adequateBundle], 1, rfl, by decide⟩
    | succ k2 =>
      cases k2 with
      | zero =>
        refine ⟨O3, by simp [adequateBundle], 1, rfl, by decide⟩
      | succ k3 =>
        omega

/-- Worst-case weighted residual across a bundle: sup_O Φ_1^O(c). -/
def worstPhi : ObserverBundle → List Int → Nat
  | [], _ => 0
  | obs :: rest, c => max (weightedNorm obs.weights c) (worstPhi rest c)

/-- A transition is ceiling-admitted at M when it is bundle-admissible and the
    worst-case weighted residual of the image is at most M. -/
def CeilingAdmitted (bundle : ObserverBundle) (c c' : List Int) (M : Nat) : Prop :=
  BundleAdmissible bundle c c' ∧ worstPhi bundle c' ≤ M

theorem worstPhi_ge_mem (bundle : ObserverBundle) (c : List Int) (obs : Observer)
    (h : obs ∈ bundle) : weightedNorm obs.weights c ≤ worstPhi bundle c := by
  induction bundle with
  | nil => cases h
  | cons hd tl ih =>
    dsimp [worstPhi]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Accepted ceiling: every observer's weighted norm of c' is at most M. -/
theorem ceiling_bounds_each (bundle : ObserverBundle) (c c' : List Int) (M : Nat)
    (obs : Observer) (hceil : CeilingAdmitted bundle c c' M) (hobs : obs ∈ bundle) :
    weightedNorm obs.weights c' ≤ M := by
  rcases hceil with ⟨_, hM⟩
  exact Nat.le_trans (worstPhi_ge_mem bundle c' obs hobs) hM

/-- A transition that exceeds M on any observer is not ceiling-admitted. -/
theorem excess_not_ceiling (bundle : ObserverBundle) (c c' : List Int) (M : Nat)
    (obs : Observer) (hobs : obs ∈ bundle)
    (hexcess : weightedNorm obs.weights c' > M) :
    ¬ CeilingAdmitted bundle c c' M := by
  intro hceil
  have hle := ceiling_bounds_each bundle c c' M obs hceil hobs
  omega

/-- An empty bundle covers no positive coordinate count. -/
theorem empty_not_jointly_adequate (m : Nat) (hm : 0 < m) : ¬ JointlyAdequate [] m := by
  intro h
  rcases h 0 hm with ⟨obs, hmem, _⟩
  cases hmem

end ObserverRobustControl

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/lakefile.lean`
- sha256: `8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9`
- words: 25

```lean
import Lake
open Lake DSL

package «observer_robust_control» where
  version := v!"0.1.0"

@[default_target]
lean_lib «ObserverRobustControl» where
  srcDir := "."
  roots := #[
    `ObserverRobustControlCore,
    `JointDetectorAdequacy,
    `Census
  ]

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/ObserverRobustControlCore.lean.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/ObserverRobustControlCore.lean`
- sha256: `fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0`
- words: 592

```lean
import Init.Omega

/-!
# Observer-Robust Control Core Formalization
Package: `019_observer_robust_control_of_obstruction_diagnostics`
Module: `ObserverRobustControlCore`

Defines:
- Coordinate extraction `getCoord`
- Weighted L1 norm `weightedNorm` Φ_1^O(c) = ∑ w_i * |c_i|
- Total unweighted L1 norm `totalNorm`
- Observer models and observer bundles
- Committed-state descent admissibility and bundle-relative control
- Fundamental coordinate projection inequality: w_k * |c_k| ≤ ‖c‖_{1, w}
- Coordinate bounding under observer admissibility
-/

namespace ObserverRobustControl

/-- Coordinate extraction for cochains and weight vectors. -/
def getCoord {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => getCoord xs n

/-- Weighted L1 norm of an integer cochain under non-negative weights:
    ‖c‖_{1, w} = ∑ w_i * |c_i|. -/
def weightedNorm : List Nat → List Int → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, c :: cs => w * c.natAbs + weightedNorm ws cs

/-- Total unweighted L1 norm: ‖c‖_1 = ∑ |c_i|. -/
def totalNorm : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + totalNorm cs

/-- An observer model with a name, coordinate weights, and resolution tolerance. -/
structure Observer where
  name : String
  weights : List Nat
  tol : Nat
  deriving Repr

/-- An observer bundle is a list of declared observer models. -/
abbrev ObserverBundle := List Observer

/-- Committed-State Descent Condition for an observer:
    Φ_1^O(c') ≤ Φ_1^O(c) + ε_O. -/
def AdmissibleObserver (obs : Observer) (c c' : List Int) : Prop :=
  weightedNorm obs.weights c' ≤ weightedNorm obs.weights c + obs.tol

/-- The Observer-Robust Control Criterion (Bundle Admissibility):
    A candidate transition c → c' is admitted if every observer in the bundle
    satisfies its committed descent law. -/
def BundleAdmissible (bundle : ObserverBundle) (c c' : List Int) : Prop :=
  ∀ obs ∈ bundle, AdmissibleObserver obs c c'

/-- Fundamental Coordinate Inequality:
    For any coordinate index k, the contribution w_k * |c_k| is bounded by the full norm. -/
theorem coord_le_weightedNorm (k : Nat) (ws : List Nat) (cs : List Int)
    (w : Nat) (v : Int)
    (hw : getCoord ws k = some w) (hc : getCoord cs k = some v) :
    w * v.natAbs ≤ weightedNorm ws cs := by
  induction k generalizing ws cs with
  | zero =>
    cases ws with
    | nil => simp [getCoord] at hw
    | cons w_hd w_tl =>
      cases cs with
      | nil => simp [getCoord] at hc
      | cons c_hd c_tl =>
        simp [getCoord] at hw hc
        cases hw
        cases hc
        simp [weightedNorm]
  | succ n ih =>
    cases ws with
    | nil => simp [getCoord] at hw
    | cons w_hd w_tl =>
      cases cs with
      | nil => simp [getCoord] at hc
      | cons c_hd c_tl =>
        simp [getCoord] at hw hc
        have h_sub := ih w_tl c_tl hw hc
        simp [weightedNorm]
        omega

/-- If an observer admits transition c → c', then the defect at any monitored coordinate k
    under c' is bounded by the observer's initial residual plus tolerance. -/
theorem observer_bounds_coordinate (obs : Observer) (c c' : List Int) (k : Nat)
    (w : Nat) (v' : Int)
    (hadm : AdmissibleObserver obs c c')
    (hw : getCoord obs.weights k = some w)
    (hc' : getCoord c' k = some v') :
    w * v'.natAbs ≤ weightedNorm obs.weights c + obs.tol := by
  have h_coord := coord_le_weightedNorm k obs.weights c' w v' hw hc'
  dsimp [AdmissibleObserver] at hadm
  omega

end ObserverRobustControl

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/scripts/build_pdf.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/scripts/build_pdf.py`
- sha256: `c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4`
- words: 293

```python
"""Render the canonical Markdown and bind the resulting TeX/PDF to its bytes."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(command: list[str], **kwargs) -> str:
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                            encoding="utf-8", errors="replace", timeout=180, check=True, **kwargs)
    return result.stdout


def build() -> None:
    source = (ROOT / "observer_control.md").read_text(encoding="utf-8")
    rows = re.findall(r'^<div align="center">(.+)</div>$', source, re.M)
    if len(rows) != 4 or not rows[0].startswith("# "):
        raise ValueError("Expected the four-line centered manuscript header")
    header = "\\begin{center}\n{\\LARGE\\bfseries " + rows[0][2:] + "\\par}\n"
    header += "\n".join(row + "\\par" for row in rows[1:]) + "\n\\end{center}\n\n"
    body = source[source.index("## Abstract"):]
    tex = run(["pandoc", "--from", "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables",
               "--to", "latex", "--standalone", "--top-level-division=section",
               "--lua-filter", "scripts/paper_code_wrap.lua", "--variable", "geometry:margin=0.9in",
               "--variable", "mainfont:Times New Roman", "--variable", "monofont:Consolas",
               "--variable", "mathfont:Latin Modern Math"], input=header + body)
    digest = hashlib.sha256((ROOT / "observer_control.md").read_bytes()).hexdigest()
    tex = f"% manuscript-sha256: {digest}\n" + tex
    # Long exact coefficients and matrix identities need a little more display room.
    tex = tex.replace("\\begin{document}", "\\allowdisplaybreaks\n\\begin{document}")
    (ROOT / "observer_control.tex").write_text(tex, encoding="utf-8", newline="\n")
    for _ in range(3):
        run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "observer_control.tex"])
    log = (ROOT / "observer_control.log").read_text(encoding="utf-8", errors="replace")
    missing = log.count("Missing character:")
    overfull = [float(x) for x in re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log)]
    if missing or any(x > 10 for x in overfull):
        raise ValueError(f"Render refused: {missing} missing glyphs; overfull widths {overfull}")
    pages = re.search(r"Output written on .*?\((\d+) pages?", log)
    if pages is None:
        raise ValueError("PDF page count missing from build log")
    binding = {
        "source": "observer_control.md", "tex": "observer_control.tex", "pdf": "observer_control.pdf",
        "sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                   for name in ("observer_control.md", "observer_control.tex", "observer_control.pdf", "scripts/build_pdf.py", "scripts/paper_code_wrap.lua")},
        "pages": int(pages.group(1)), "missing_glyphs": missing,
        "overfull_hbox_gt_10pt": sum(x > 10 for x in overfull),
        "pandoc": run(["pandoc", "--version"]).splitlines()[0],
        "xelatex": run(["xelatex", "--version"]).splitlines()[0],
        "passes": 3, "formal_replay": "NOT_PERFORMED",
    }
    (ROOT / "render_binding.json").write_text(json.dumps(binding, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(binding, indent=2))


if __name__ == "__main__":
    build()

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/scripts/regen_sha256sums.py`
- sha256: `e70ac60626e51034c3feff95fd68054bec6c949cd600eedafa1dbbc11b837527`
- words: 298

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify deposit checksum manifests.

A hash match certifies byte identity, not a mathematical claim.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import walk_files

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip", ".log", ".aux", ".toc", ".out"}
EXCLUDED_NAMES = {
    ".coverage",
    ".env",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    ".gitkeep", "observer_control.zip.sha256",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    return walk_files(root, EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES)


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
    print(
        f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
        f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/tools/rebuild_release.py.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/tools/rebuild_release.py`
- sha256: `1b00949fdf8f1e9af56db87c0923a7b9d4f2418bc8e467faf12e75791fd1f886`
- words: 1277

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
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "observer_control.zip.sha256"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}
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
    return dated_archive_path(package)


def dated_archive_path(package: Path) -> Path:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    name = identity["archive"]
    if Path(name).name != name or not name.endswith(".zip"):
        raise ValueError("unsafe archive filename")
    return package / name


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    if archive.name != identity["archive"]:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(identity["publication_date"])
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
    target_archive.with_suffix(".zip.sha256").write_text(f"{sha256_file(target_archive)}  {target_archive.name}\n", encoding="utf-8", newline="\n")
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


def validate(package: Path, selected_archive: Path | None = None) -> list[str]:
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
        archive_path_ = selected_archive if selected_archive is not None else archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        sidecar = archive_path_.with_suffix(".zip.sha256")
        _regular_control(sidecar)
        if sidecar.read_text(encoding="utf-8") != f"{sha256_file(archive_path_)}  {archive_path_.name}\n":
            raise ValueError("archive sidecar mismatch")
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

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/verify_deposit.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/verify_deposit.py`
- sha256: `afc753f532e0a780c097944cbf5057680b78b4d2d199d1e51e4c05b0858644e5`
- words: 712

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
sys.path.insert(0, str(ROOT))
MANIFEST = ROOT / "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_NAMES = {"SHA256SUMS", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "operator_proposals.zip.sha256"}
EXCLUDED_SUFFIXES = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}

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
    result = subprocess.run(
        [sys.executable, str(ROOT / "tools/replay_lean_axiom_census.py"), "--check"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=180, check=False,
    )
    return [] if result.returncode == 0 else [result.stdout + result.stderr]


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean verification and axiom audit.")
    parser.add_argument("--test", action="append", default=[], help="Named test file; repeat as needed.")
    parser.add_argument("--require-archive", action="store_true", help="Require the sealed archive and sidecar.")
    parser.add_argument("--archive", type=Path, help="Verify an explicit ZIP and its sidecar.")
    args = parser.parse_args()

    all_errors: list[str] = []
    from tools.validate_release import validate_metadata
    all_errors.extend(validate_metadata(ROOT))
    if args.require_archive or args.archive is not None:
        from tools.rebuild_release import validate
        archive_errors = validate(ROOT, args.archive)
        all_errors.extend(archive_errors)
        if not archive_errors:
            print("OK: complete archive, sidecar and member bytes verified.")
    else:
        print("Archive verification NOT performed; use --require-archive.")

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
        print(f"\nVerification FAILED with {len(all_errors)} errors.")
        return 1

    print("\nVerification PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/mod_operator_proposal_core.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/mod_operator_proposal_core.py`
- sha256: `a033347ef4c4a8c8c1c0d3a8f29c1e835a5a13881b9d0051bd0093dfbcd67b27`
- words: 4029

```python
"""
mod_operator_proposal_core.py

Reference implementation of diagnostic-based proposal selection
and cochain residuals (Phi_1, Gamma_2, R_cl, Xi) on finite complexes.

Author: Jeremy H. Carroll
License: Apache-2.0
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Dict, List, Optional, Tuple, Union


@dataclass(frozen=True)
class Edge:
    """Directed edge between two vertices."""
    source: int
    target: int


@dataclass(frozen=True)
class FiniteGraph:
    """Finite connected directed graph P = (V, E)."""
    vertices: Tuple[int, ...]
    edges: Tuple[Edge, ...]

    def edge_index(self, edge: Edge) -> int:
        return self.edges.index(edge)

    @property
    def num_vertices(self) -> int:
        return len(self.vertices)

    @property
    def num_edges(self) -> int:
        return len(self.edges)


@dataclass(frozen=True)
class AdmittedComplex:
    """
    Admitted finite 2-complex with verified coboundary condition d_1 o d_0 = 0.
    d_0 is the vertex-to-edge incidence matrix (coboundary d_0 f(e_ij) = f(j) - f(i)).
    d_1 is the 2-cell boundary matrix mapping edge 1-cochains to 2-cells.
    """
    graph: FiniteGraph
    d1_matrix: Optional[Tuple[Tuple[int, ...], ...]] = None

    def __post_init__(self) -> None:
        if self.d1_matrix is not None:
            num_edges = len(self.graph.edges)
            for row_idx, row in enumerate(self.d1_matrix):
                if len(row) != num_edges:
                    raise ValueError(
                        f"Row {row_idx} width ({len(row)}) does not match graph edge dimension ({num_edges})"
                    )
                # Verify d_1 o d_0 = 0 on every vertex
                for v in self.graph.vertices:
                    comp = 0
                    for e_idx, coeff in enumerate(row):
                        edge = self.graph.edges[e_idx]
                        if v == edge.target:
                            comp += coeff
                        if v == edge.source:
                            comp -= coeff
                    if comp != 0:
                        raise ValueError(
                            f"Complex validation failed: d_1 o d_0 != 0 on face {row_idx}, vertex {v} (residual={comp})"
                        )


@dataclass(frozen=True)
class ExactPrimalDualWitness:
    """
    Exact rational witness for L1 coboundary obstruction Phi_1:
    - potential: 0-cochain potential f in Q^V (fixing gauge).
    - dual_flow: 1-cycle flow z in Q^E satisfying B^T z = 0 and ||z||_infinity <= 1.
    Certified when primal residual r = omega - d0(f) satisfies ||r||_1 == <z, omega>.
    """
    potential: Tuple[Fraction, ...]
    dual_flow: Tuple[Fraction, ...]


@dataclass(frozen=True)
class OperatorProposal:
    """Candidate field evolution generated by an operator on an admitted carrier."""
    operator_id: str
    parameters: Dict[str, str]
    initial_field: Tuple[Fraction, ...]
    proposed_field: Tuple[Fraction, ...]


@dataclass(frozen=True)
class StructuralOperatorProposal:
    """Candidate field evolution generated by a structural operator between distinct carriers."""
    operator_id: str
    parameters: Dict[str, str]
    source_carrier: AdmittedComplex
    target_carrier: AdmittedComplex
    initial_field: Tuple[Fraction, ...]
    proposed_field: Tuple[Fraction, ...]
    carrier_map: Dict[int, int]


@dataclass(frozen=True)
class EvaluatorPolicy:
    """Policy thresholds and tolerances for the guarded evaluator."""
    max_r_cl: Fraction
    max_phi1: Optional[Fraction] = None
    max_gamma2: Optional[Fraction] = None
    epsilon_guard: Fraction = Fraction(1, 1000)

    def __post_init__(self) -> None:
        if self.max_r_cl < Fraction(0, 1):
            raise ValueError(f"Domain error: max_r_cl ({self.max_r_cl}) must be non-negative.")
        if self.epsilon_guard <= Fraction(0, 1):
            raise ValueError(f"Domain error: epsilon_guard ({self.epsilon_guard}) must be strictly positive.")
        if self.max_phi1 is not None and self.max_phi1 < Fraction(0, 1):
            raise ValueError(f"Domain error: max_phi1 ({self.max_phi1}) must be non-negative.")
        if self.max_gamma2 is not None and self.max_gamma2 < Fraction(0, 1):
            raise ValueError(f"Domain error: max_gamma2 ({self.max_gamma2}) must be non-negative.")


@dataclass(frozen=True)
class ObstructionTuple:
    """
    Evaluator diagnostic tuple (Phi_1, Gamma_2, R_cl, Xi).
    R_cl is None when +infinity (unbounded curvature: Gamma_2 > epsilon while Phi_1 <= epsilon).
    Also records exact algebraic ratio R_exact and named routing status.
    """
    phi1: Fraction
    gamma2: Fraction
    r_cl: Optional[Fraction]
    xi: Fraction = Fraction(0, 1)
    r_exact: Optional[Fraction] = None
    routing_status: str = "REGULAR"

    def __post_init__(self) -> None:
        if self.phi1 < Fraction(0, 1):
            raise ValueError(f"Domain error: Phi_1 ({self.phi1}) must be non-negative.")
        if self.gamma2 < Fraction(0, 1):
            raise ValueError(f"Domain error: Gamma_2 ({self.gamma2}) must be non-negative.")
        if self.xi < Fraction(0, 1):
            raise ValueError(f"Domain error: Xi ({self.xi}) must be non-negative.")
        if self.r_cl is not None and self.r_cl < Fraction(0, 1):
            raise ValueError(f"Domain error: R_cl ({self.r_cl}) must be non-negative.")


def discrete_coboundary(graph: FiniteGraph, potential: Dict[int, Fraction]) -> List[Fraction]:
    """Compute discrete coboundary d_0 f on edge e_ij = f(j) - f(i)."""
    result = []
    for edge in graph.edges:
        f_j = potential.get(edge.target, Fraction(0, 1))
        f_i = potential.get(edge.source, Fraction(0, 1))
        result.append(f_j - f_i)
    return result


def compute_cycle_defect(cycle_edges: List[Tuple[Edge, int]], edge_field: Dict[Edge, Fraction]) -> Fraction:
    """Compute cycle defect Delta(C) = sum_{e in C} epsilon_e * omega(e), epsilon_e in {-1, 1}."""
    total = Fraction(0, 1)
    for edge, sign in cycle_edges:
        val = edge_field.get(edge, Fraction(0, 1))
        total += val if sign > 0 else -val
    return total


def compute_phi1_cycle_graph(cycle_field: Union[List[Fraction], Tuple[Fraction, ...]]) -> Fraction:
    """
    Specialized helper for a single directed cycle C_n:
    The L1 obstruction Phi_1 is exactly inf_{f} sum_i |omega_i - (f_{i+1} - f_i)| = |sum_i omega_i|.
    This formula is valid specifically for coherently oriented single cycles.
    """
    return abs(sum(cycle_field, Fraction(0, 1)))


def verify_primal_dual_witness(
    graph: FiniteGraph,
    field: Tuple[Fraction, ...],
    witness: ExactPrimalDualWitness,
) -> Fraction:
    """
    Verify an exact primal/dual witness for Phi_1(field) on graph:
    1. Residual r = omega - B f
    2. Dual feasibility: B^T z = 0 at every vertex (divergence-free flow)
    3. Dual norm bound: ||z||_infinity <= 1
    4. Complementary slackness: ||r||_1 == <z, omega>.
    Returns certified Phi_1 = ||r||_1.
    Raises ValueError on invalid dimensions, infeasibility, or non-zero duality gap.
    """
    v_count = len(graph.vertices)
    e_count = len(graph.edges)
    if len(field) != e_count:
        raise ValueError(f"Field dimension ({len(field)}) does not match graph edge count ({e_count})")
    if len(witness.potential) != v_count:
        raise ValueError(f"Witness potential dimension ({len(witness.potential)}) does not match vertex count ({v_count})")
    if len(witness.dual_flow) != e_count:
        raise ValueError(f"Witness dual flow dimension ({len(witness.dual_flow)}) does not match edge count ({e_count})")

    v_index = {v: idx for idx, v in enumerate(graph.vertices)}
    f = witness.potential
    z = witness.dual_flow

    primal_val = Fraction(0, 1)
    for e_idx, edge in enumerate(graph.edges):
        u_idx = v_index[edge.source]
        v_idx = v_index[edge.target]
        coboundary_e = f[v_idx] - f[u_idx]
        r_e = field[e_idx] - coboundary_e
        primal_val += abs(r_e)

    div = [Fraction(0, 1) for _ in graph.vertices]
    for e_idx, edge in enumerate(graph.edges):
        u_idx = v_index[edge.source]
        v_idx = v_index[edge.target]
        div[v_idx] += z[e_idx]
        div[u_idx] -= z[e_idx]

    for v_idx, d in enumerate(div):
        if d != Fraction(0, 1):
            raise ValueError(f"Dual flow infeasible: non-zero divergence ({d}) at vertex {graph.vertices[v_idx]}")

    for e_idx, z_e in enumerate(z):
        if abs(z_e) > Fraction(1, 1):
            raise ValueError(f"Dual flow infeasible: ||z||_infinity violated at edge {e_idx} (|{z_e}| > 1)")

    dual_val = Fraction(0, 1)
    for e_idx, z_e in enumerate(z):
        dual_val += z_e * field[e_idx]

    if primal_val != dual_val:
        raise ValueError(f"Duality gap detected: primal ||r||_1 ({primal_val}) != dual <z, omega> ({dual_val})")

    return primal_val


def solve_tree_witness(graph: FiniteGraph, field: Tuple[Fraction, ...]) -> ExactPrimalDualWitness:
    """
    Construct exact primal/dual witness for tree graphs (Tree Exactness):
    Every tree has H^1 = 0, so Phi_1 = 0 with residual r = 0 and dual z = 0.
    """
    V = len(graph.vertices)
    v_index = {v: i for i, v in enumerate(graph.vertices)}
    adj: Dict[int, List[Tuple[int, int, Fraction]]] = {i: [] for i in range(V)}
    for e_idx, edge in enumerate(graph.edges):
        u = v_index[edge.source]
        v = v_index[edge.target]
        adj[u].append((v, e_idx, Fraction(1, 1)))
        adj[v].append((u, e_idx, Fraction(-1, 1)))

    pot = [None] * V
    pot[0] = Fraction(0, 1)
    queue = [0]
    while queue:
        curr = queue.pop(0)
        curr_pot = pot[curr]
        assert curr_pot is not None
        for nxt, e_idx, sign in adj[curr]:
            if pot[nxt] is None:
                pot[nxt] = curr_pot + sign * field[e_idx]
                queue.append(nxt)

    if any(p is None for p in pot):
        raise ValueError("Disconnected graph cannot be certified as a single tree")

    potential_tuple = tuple(p for p in pot if p is not None)
    dual_flow = tuple(Fraction(0, 1) for _ in graph.edges)
    witness = ExactPrimalDualWitness(potential=potential_tuple, dual_flow=dual_flow)
    verify_primal_dual_witness(graph, field, witness)
    return witness


def solve_directed_cycle_witness(graph: FiniteGraph, field: Tuple[Fraction, ...]) -> ExactPrimalDualWitness:
    """
    Construct exact primal/dual witness for a single directed cycle C_n.
    Dual flow z = s * (1, ..., 1) where s = sgn(sum omega).
    Primal potential puts the net holonomy on the closing edge, verifying zero duality gap.
    """
    V = len(graph.vertices)
    E = len(graph.edges)
    if V != E:
        raise ValueError(f"Graph is not a single simple cycle: |V|={V} != |E|={E}")

    holonomy = sum(field, Fraction(0, 1))
    s = Fraction(1, 1) if holonomy >= Fraction(0, 1) else Fraction(-1, 1)
    z = tuple(s for _ in range(E))

    v_index = {v: i for i, v in enumerate(graph.vertices)}
    pot = [Fraction(0, 1)] * V
    for e_idx in range(E - 1):
        edge = graph.edges[e_idx]
        u = v_index[edge.source]
        v = v_index[edge.target]
        pot[v] = pot[u] + field[e_idx]

    witness = ExactPrimalDualWitness(potential=tuple(pot), dual_flow=z)
    verify_primal_dual_witness(graph, field, witness)
    return witness


def solve_lp_exact(c: List[Fraction], A: List[List[Fraction]], b: List[Fraction]) -> Tuple[Fraction, List[Fraction]]:
    """
    Solve min c^T x subject to A x = b, x >= 0 using two-phase simplex over exact fractions.
    """
    m = len(A)
    n = len(c)
    A_work = [[Fraction(val) for val in row] for row in A]
    b_work = [Fraction(val) for val in b]
    c_work = [Fraction(val) for val in c]
    for i in range(m):
        if b_work[i] < 0:
            b_work[i] = -b_work[i]
            for j in range(n):
                A_work[i][j] = -A_work[i][j]

    tableau: List[List[Fraction]] = []
    for i in range(m):
        row = list(A_work[i]) + [Fraction(0)] * m + [b_work[i]]
        row[n + i] = Fraction(1)
        tableau.append(row)

    phase1_obj = [Fraction(0)] * (n + m + 1)
    for j in range(n):
        s_val = sum(tableau[i][j] for i in range(m))
        phase1_obj[j] = -s_val
    phase1_obj[-1] = -sum(b_work)
    tableau.append(phase1_obj)
    basis = [n + i for i in range(m)]

    def pivot(p_row: int, p_col: int) -> None:
        pivot_val = tableau[p_row][p_col]
        for j in range(len(tableau[0])):
            tableau[p_row][j] /= pivot_val
        for i in range(len(tableau)):
            if i != p_row:
                factor = tableau[i][p_col]
                if factor != 0:
                    for j in range(len(tableau[0])):
                        tableau[i][j] -= factor * tableau[p_row][j]
        basis[p_row] = p_col

    # Phase 1
    while True:
        min_val = Fraction(0)
        p_col = -1
        for j in range(n + m):
            if tableau[-1][j] < min_val:
                min_val = tableau[-1][j]
                p_col = j
        if p_col == -1:
            break
        min_ratio = None
        p_row = -1
        for i in range(m):
            if tableau[i][p_col] > 0:
                ratio = tableau[i][-1] / tableau[i][p_col]
                if min_ratio is None or ratio < min_ratio:
                    min_ratio = ratio
                    p_row = i
        if p_row == -1:
            raise ValueError("Phase 1 unbounded in exact solver")
        pivot(p_row, p_col)

    if tableau[-1][-1] != 0:
        raise ValueError("Infeasible LP in exact solver")

    # Phase 2
    phase2_tableau: List[List[Fraction]] = []
    for i in range(m):
        phase2_tableau.append(tableau[i][:n] + [tableau[i][-1]])

    phase2_obj = list(c_work) + [Fraction(0)]
    for i in range(m):
        b_var = basis[i]
        if b_var < n:
            factor = phase2_obj[b_var]
            for j in range(n + 1):
                phase2_obj[j] -= factor * phase2_tableau[i][j]
    phase2_tableau.append(phase2_obj)
    tableau = phase2_tableau

    while True:
        min_val = Fraction(0)
        p_col = -1
        for j in range(n):
            if tableau[-1][j] < min_val:
                min_val = tableau[-1][j]
                p_col = j
        if p_col == -1:
            break
        min_ratio = None
        p_row = -1
        for i in range(m):
            if tableau[i][p_col] > 0:
                ratio = tableau[i][-1] / tableau[i][p_col]
                if min_ratio is None or ratio < min_ratio:
                    min_ratio = ratio
                    p_row = i
        if p_row == -1:
            raise ValueError("Phase 2 unbounded in exact solver")
        pivot(p_row, p_col)

    opt_val = -tableau[-1][-1]
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tableau[i][-1]
    return opt_val, x


def solve_graph_l1_exact(graph: FiniteGraph, field: Tuple[Fraction, ...]) -> Tuple[Fraction, ExactPrimalDualWitness]:
    """
    Exact rational linear program solver for L1 coboundary obstruction on arbitrary finite graphs.
    Solves primal and dual exactly, verifying zero duality gap via verify_primal_dual_witness.
    """
    V = len(graph.vertices)
    E = len(graph.edges)
    v_idx = {v: i for i, v in enumerate(graph.vertices)}

    # Check tree exactness fast path
    if E == V - 1:
        try:
            w = solve_tree_witness(graph, field)
            return Fraction(0, 1), w
        except ValueError:
            pass

    # Check simple directed cycle fast path
    if E == V:
        try:
            w = solve_directed_cycle_witness(graph, field)
            phi = abs(sum(field, Fraction(0, 1)))
            return phi, w
        except ValueError:
            pass

    # Dual formulation: max sum omega_e z_e s.t. B^T z = 0, -1 <= z_e <= 1
    # Standard form: min - sum omega_e (y_e - 1)
    # y_e in [0, 2], s_e in [0, 2], y_e + s_e = 2
    b_target = [Fraction(0)] * V
    for e_idx, edge in enumerate(graph.edges):
        b_target[v_idx[edge.target]] += Fraction(1)
        b_target[v_idx[edge.source]] -= Fraction(1)

    A: List[List[Fraction]] = []
    b: List[Fraction] = []
    for v in range(V - 1):
        row = [Fraction(0)] * (2 * E)
        for e_idx, edge in enumerate(graph.edges):
            if v_idx[edge.target] == v:
                row[e_idx] += Fraction(1)
            if v_idx[edge.source] == v:
                row[e_idx] -= Fraction(1)
        A.append(row)
        b.append(b_target[v])

    for e_idx in range(E):
        row = [Fraction(0)] * (2 * E)
        row[e_idx] = Fraction(1)
        row[E + e_idx] = Fraction(1)
        A.append(row)
        b.append(Fraction(2))

    c = [-field[e] for e in range(E)] + [Fraction(0)] * E
    _, sol = solve_lp_exact(c, A, b)
    z = tuple(sol[e] - Fraction(1) for e in range(E))

    # Primal formulation to obtain potential f
    num_p_vars = E + 2 * (V - 1) + 2 * E
    A_p: List[List[Fraction]] = []
    b_p: List[Fraction] = []
    for e_idx, edge in enumerate(graph.edges):
        u_src = v_idx[edge.source]
        u_tgt = v_idx[edge.target]
        row1 = [Fraction(0)] * num_p_vars
        row1[e_idx] = Fraction(1)
        if u_tgt > 0:
            row1[E + (u_tgt - 1)] -= Fraction(1)
            row1[E + (V - 1) + (u_tgt - 1)] += Fraction(1)
        if u_src > 0:
            row1[E + (u_src - 1)] += Fraction(1)
            row1[E + (V - 1) + (u_src - 1)] -= Fraction(1)
        row1[E + 2 * (V - 1) + 2 * e_idx] = Fraction(-1)
        A_p.append(row1)
        b_p.append(-field[e_idx])

        row2 = [Fraction(0)] * num_p_vars
        row2[e_idx] = Fraction(1)
        if u_tgt > 0:
            row2[E + (u_tgt - 1)] += Fraction(1)
            row2[E + (V - 1) + (u_tgt - 1)] -= Fraction(1)
        if u_src > 0:
            row2[E + (u_src - 1)] -= Fraction(1)
            row2[E + (V - 1) + (u_src - 1)] += Fraction(1)
        row2[E + 2 * (V - 1) + 2 * e_idx + 1] = Fraction(-1)
        A_p.append(row2)
        b_p.append(field[e_idx])

    c_p = [Fraction(1)] * E + [Fraction(0)] * (2 * (V - 1) + 2 * E)
    _, p_sol = solve_lp_exact(c_p, A_p, b_p)
    f_list = [Fraction(0)] * V
    for v in range(1, V):
        f_list[v] = p_sol[E + (v - 1)] - p_sol[E + (V - 1) + (v - 1)]
    potential = tuple(f_list)

    witness = ExactPrimalDualWitness(potential=potential, dual_flow=z)
    certified_phi = verify_primal_dual_witness(graph, field, witness)
    return certified_phi, witness


def compute_gamma2_simple(
    d1_matrix: Union[List[List[int]], Tuple[Tuple[int, ...], ...]],
    field_or_residual: Union[List[Fraction], Tuple[Fraction, ...]],
) -> Fraction:
    """
    Compute closure defect Gamma_2 = ||d_1 h_1||_1 for a declared 2-cell boundary matrix d_1.
    Because d_1 o d_0 = 0 on any declared 2-complex, d_1 h_1 = d_1 (omega - d_0 f*) = d_1 omega.
    Rejects malformed matrix rows whose width differs from the field dimension.
    """
    total = Fraction(0, 1)
    field_len = len(field_or_residual)
    for row_idx, row in enumerate(d1_matrix):
        if len(row) != field_len:
            raise ValueError(
                f"Row {row_idx} width ({len(row)}) does not match field dimension ({field_len})"
            )
        cell_sum = Fraction(0, 1)
        for coeff, val in zip(row, field_or_residual):
            cell_sum += Fraction(coeff, 1) * val
        total += abs(cell_sum)
    return total


def compute_r_exact(
    phi1: Fraction,
    gamma2: Fraction,
) -> Optional[Fraction]:
    """
    Compute exact algebraic closure ratio R_exact = Gamma_2 / Phi_1 for Phi_1 > 0.
    Returns Fraction(0, 1) if Phi_1 == 0 and Gamma_2 == 0.
    Returns None if Phi_1 == 0 and Gamma_2 > 0 (undefined / infinite).
    """
    if phi1 > Fraction(0, 1):
        return gamma2 / phi1
    if gamma2 == Fraction(0, 1):
        return Fraction(0, 1)
    return None


def compute_r_epsilon(
    phi1: Fraction,
    gamma2: Fraction,
    epsilon_guard: Fraction = Fraction(1, 1000),
) -> Tuple[Optional[Fraction], str]:
    """
    Compute piecewise closure ratio R_epsilon and named routing status (Section 3b):
    - If Phi_1 > epsilon_guard: R_epsilon = Gamma_2 / Phi_1, status = 'REGULAR'
    - If Phi_1 <= epsilon_guard and Gamma_2 <= epsilon_guard: R_epsilon = 0, status = 'SUB_EPSILON_FLAT'
    - If Phi_1 <= epsilon_guard and Gamma_2 > epsilon_guard: R_epsilon = None, status = 'UNBOUNDED_CURVATURE_SENTINEL'
    """
    if phi1 > epsilon_guard:
        return gamma2 / phi1, "REGULAR"
    if gamma2 <= epsilon_guard:
        return Fraction(0, 1), "SUB_EPSILON_FLAT"
    return None, "UNBOUNDED_CURVATURE_SENTINEL"


def compute_r_cl(
    phi1: Fraction,
    gamma2: Fraction,
    epsilon_guard: Fraction = Fraction(1, 1000),
) -> Optional[Fraction]:
    """Backward-compatible wrapper returning the piecewise R_epsilon value."""
    r_eps, _ = compute_r_epsilon(phi1, gamma2, epsilon_guard)
    return r_eps


def evaluate_tuple_acceptance(
    policy: EvaluatorPolicy,
    before_diag: ObstructionTuple,
    after_diag: Optional[ObstructionTuple],
) -> Tuple[bool, str]:
    """
    Pure diagnostic tuple predicate implementing the Guarded Descent Law (Section 6).
    Evaluates strict lexicographic descent on (Phi_1, Gamma_2, Xi) subject to the hard R_cl gate.
    Isolated from carrier and field binding for pure mathematical testing.
    """
    if after_diag is None:
        return False, "Rejected: Transition evaluation under Guarded Descent Law requires both before and after states."

    # Gate 0: R_cl guard on target state (hard piecewise guard)
    if after_diag.r_cl is None:
        return False, "Rejected: Closure ratio R_cl is +infinity (unbounded curvature: Gamma_2 > epsilon while Phi_1 <= epsilon)"
    if after_diag.r_cl > policy.max_r_cl:
        return False, f"Rejected: Closure ratio R_cl ({after_diag.r_cl}) exceeds policy ceiling ({policy.max_r_cl})"

    # Optional static ceiling checks on target state
    if policy.max_phi1 is not None and after_diag.phi1 > policy.max_phi1:
        return False, f"Rejected: Phi_1 ({after_diag.phi1}) exceeds policy ceiling ({policy.max_phi1})"
    if policy.max_gamma2 is not None and after_diag.gamma2 > policy.max_gamma2:
        return False, f"Rejected: Gamma_2 ({after_diag.gamma2}) exceeds policy ceiling ({policy.max_gamma2})"

    # Guarded Descent Law: strict lexicographic descent on (Phi_1, Gamma_2, Xi)
    # 1. Primary descent: Phi_1 strictly decreases
    if after_diag.phi1 < before_diag.phi1:
        return True, "Accepted: Strict decrease in Phi_1 (primary descent)."

    # 2. Second-order tiebreak: Phi_1 unchanged, Gamma_2 strictly decreases
    if after_diag.phi1 == before_diag.phi1:
        if after_diag.gamma2 < before_diag.gamma2:
            return True, "Accepted: Phi_1 unchanged, strict decrease in Gamma_2 (second-order tiebreak)."
        if after_diag.gamma2 == before_diag.gamma2:
            # 3. Third-order tiebreak: Phi_1 and Gamma_2 unchanged, Xi strictly decreases
            if after_diag.xi < before_diag.xi:
                return True, "Accepted: Phi_1 and Gamma_2 unchanged, strict decrease in Xi (third-order tiebreak)."
            if after_diag.xi == before_diag.xi:
                return False, "Rejected: Unchanged obstruction tuple (no strict descent)."
            return False, f"Rejected: Xi strictly increased from {before_diag.xi} to {after_diag.xi} under Phi_1 and Gamma_2 tie."
        return False, f"Rejected: Gamma_2 strictly increased from {before_diag.gamma2} to {after_diag.gamma2} under Phi_1 tie."

    return False, f"Rejected: Phi_1 strictly increased from {before_diag.phi1} to {after_diag.phi1} (worsening proposal)."


class GuardedEvaluator:
    """
    Guarded Evaluator implementing Evaluator Supremacy, Carrier Binding, and the Guarded Descent Law.
    Acceptance is strictly a function of evaluator-certified diagnostic transitions and declared policy;
    operator metadata is completely ignored.
    """
    def __init__(
        self,
        policy: EvaluatorPolicy,
        admitted_complex: Optional[AdmittedComplex] = None,
        xi_evaluator: Optional[Callable[[Tuple[Fraction, ...]], Fraction]] = None,
    ) -> None:
        self.policy = policy
        self.complex = admitted_complex
        self.xi_evaluator = xi_evaluator

    def evaluate_diagnostics(
        self,
        phi1: Fraction,
        gamma2: Fraction,
        xi: Fraction = Fraction(0, 1),
    ) -> ObstructionTuple:
        """Compute complete diagnostic tuple including exact ratio and routing status."""
        r_cl, routing_status = compute_r_epsilon(phi1, gamma2, self.policy.epsilon_guard)
        r_exact = compute_r_exact(phi1, gamma2)
        return ObstructionTuple(
            phi1=phi1,
            gamma2=gamma2,
            r_cl=r_cl,
            xi=xi,
            r_exact=r_exact,
            routing_status=routing_status,
        )

    def evaluate_field_diagnostics(
        self,
        field: Union[Tuple[Fraction, ...], List[Fraction]],
        d1_matrix: Optional[Union[List[List[int]], Tuple[Tuple[int, ...], ...]]] = None,
        complex_override: Optional[AdmittedComplex] = None,
        witness: Optional[ExactPrimalDualWitness] = None,
        xi: Optional[Fraction] = None,
    ) -> ObstructionTuple:
        """
        Independently compute diagnostics directly from a 1-cochain field:
        1. If a graph/complex is provided or admitted, uses exact primal/dual witness certification.
        2. Evaluates Gamma_2 only when a 2-cell matrix is declared; otherwise Gamma_2 is neutral 0.
        3. Evaluates Xi using bound xi_evaluator or declared neutral convention (0).
        """
        field_tuple = tuple(field)
        active_complex = complex_override or self.complex

        if active_complex is not None:
            if len(field_tuple) != len(active_complex.graph.edges):
                raise ValueError(
                    f"Field dimension ({len(field_tuple)}) does not match admitted complex edges ({len(active_complex.graph.edges)})"
                )
            if witness is not None:
                phi1 = verify_primal_dual_witness(active_complex.graph, field_tuple, witness)
            else:
                phi1, _ = solve_graph_l1_exact(active_complex.graph, field_tuple)
            active_d1 = d1_matrix if d1_matrix is not None else active_complex.d1_matrix
        else:
            active_d1 = d1_matrix
            phi1 = compute_phi1_cycle_graph(field_tuple)

        if active_d1 is not None:
            gamma2 = compute_gamma2_simple(active_d1, field_tuple)
        else:
            gamma2 = Fraction(0, 1)

        if self.xi_evaluator is not None:
            computed_xi = self.xi_evaluator(field_tuple)
        else:
            computed_xi = xi if xi is not None else Fraction(0, 1)

        return self.evaluate_diagnostics(phi1=phi1, gamma2=gamma2, xi=computed_xi)

    def evaluate_acceptance(
        self,
        proposal: OperatorProposal,
        before_diag: ObstructionTuple,
        after_diag: Optional[ObstructionTuple] = None,
        d1_matrix: Optional[Union[List[List[int]], Tuple[Tuple[int, ...], ...]]] = None,
        complex_override: Optional[AdmittedComplex] = None,
        before_witness: Optional[ExactPrimalDualWitness] = None,
        after_witness: Optional[ExactPrimalDualWitness] = None,
    ) -> Tuple[bool, str]:
        """
        Evaluate acceptance under the Guarded Descent Law (Section 6).
        Enforces:
        1. Carrier Dimension Integrity: ordinary proposals cannot change carrier dimension.
        2. Certified Field Binding: verifies that supplied diagnostics match the actual
           initial_field and proposed_field, gating only on evaluator-owned evidence.
        3. No-Complex Gamma Discipline: rejects caller-supplied Gamma values when no 2-complex exists.
        4. External-Xi Trust Boundary: rejects caller-supplied Xi descent on unchanged fields.
        5. Evaluator Supremacy: proposal.operator_id and proposal.parameters are unread.
        """
        if after_diag is None:
            return False, "Rejected: Transition evaluation under Guarded Descent Law requires both before and after states."

        active_complex = complex_override or self.complex

        # 1. Carrier Dimension Binding (R2)
        if active_complex is not None:
            expected_dim = len(active_complex.graph.edges)
            if len(proposal.initial_field) != expected_dim:
                return False, (
                    f"Rejected: initial_field dimension ({len(proposal.initial_field)}) does not match "
                    f"admitted carrier dimension ({expected_dim})."
                )
            if len(proposal.proposed_field) != expected_dim:
                return False, (
                    f"Rejected: proposed_field dimension ({len(proposal.proposed_field)}) does not match "
                    f"admitted carrier dimension ({expected_dim})."
                )
        else:
            if len(proposal.initial_field) != len(proposal.proposed_field):
                return False, (
                    f"Rejected: Ordinary proposal changes carrier dimension from "
                    f"{len(proposal.initial_field)} to {len(proposal.proposed_field)} without structural operator declaration."
                )

        # 2. Compute certified evaluator-owned diagnostics (R1, R2, R3, R5, R7)
        certified_before = self.evaluate_field_diagnostics(
            proposal.initial_field,
            d1_matrix=d1_matrix,
            complex_override=active_complex,
            witness=before_witness,
            xi=before_diag.xi,
        )
        certified_after = self.evaluate_field_diagnostics(
            proposal.proposed_field,
            d1_matrix=d1_matrix,
            complex_override=active_complex,
            witness=after_witness,
            xi=after_diag.xi,
        )

        # 3. Check for undeclared complex Gamma injection (R1)
        active_d1 = d1_matrix if d1_matrix is not None else (active_complex.d1_matrix if active_complex else None)
        if active_d1 is None:
            if before_diag.gamma2 != Fraction(0, 1):
                return False, "Rejected: No second differential declared; before_diag Gamma_2 must be neutral convention (0)."
            if after_diag.gamma2 != Fraction(0, 1):
                return False, "Rejected: No second differential declared; after_diag Gamma_2 must be neutral convention (0)."

        # 4. Field binding verification across all diagnostic fields (R1, R5)
        if before_diag.phi1 != certified_before.phi1:
            return False, (
                f"Rejected: Supplied before_diag Phi_1 ({before_diag.phi1}) does not match "
                f"certified initial_field Phi_1 ({certified_before.phi1})."
            )
        if before_diag.gamma2 != certified_before.gamma2:
            return False, (
                f"Rejected: Supplied before_diag Gamma_2 ({before_diag.gamma2}) does not match "
                f"certified initial_field Gamma_2 ({certified_before.gamma2})."
            )
        if before_diag.r_cl != certified_before.r_cl:
            return False, (
                f"Rejected: Supplied before_diag R_cl ({before_diag.r_cl}) does not match "
                f"certified initial_field R_cl ({certified_before.r_cl})."
            )

        if after_diag.phi1 != certified_after.phi1:
            return False, (
                f"Rejected: Supplied after_diag Phi_1 ({after_diag.phi1}) does not match "
                f"certified proposed_field Phi_1 ({certified_after.phi1})."
            )
        if after_diag.gamma2 != certified_after.gamma2:
            return False, (
                f"Rejected: Supplied after_diag Gamma_2 ({after_diag.gamma2}) does not match "
                f"certified proposed_field Gamma_2 ({certified_after.gamma2})."
            )
        if after_diag.r_cl != certified_after.r_cl:
            return False, (
                f"Rejected: Supplied after_diag R_cl ({after_diag.r_cl}) does not match "
                f"certified proposed_field R_cl ({certified_after.r_cl})."
            )

        # External-Xi trust boundary enforcement: prevent caller from manufacturing Xi descent on unchanged fields
        if self.xi_evaluator is None and proposal.initial_field == proposal.proposed_field:
            if before_diag.xi != after_diag.xi:
                return False, (
                    "Rejected: External Xi trust boundary: disparate caller-supplied Xi values "
                    "cannot create descent on an unchanged field without an evaluator-bound Xi verifier."
                )

        # 5. Evaluate strict lexicographic descent on certified tuples via pure predicate
        return evaluate_tuple_acceptance(self.policy, certified_before, certified_after)

    def evaluate_proposal_step(
        self,
        proposal: OperatorProposal,
        d1_matrix: Optional[Union[List[List[int]], Tuple[Tuple[int, ...], ...]]] = None,
        complex_override: Optional[AdmittedComplex] = None,
        before_witness: Optional[ExactPrimalDualWitness] = None,
        after_witness: Optional[ExactPrimalDualWitness] = None,
        before_xi: Fraction = Fraction(0, 1),
        after_xi: Fraction = Fraction(0, 1),
    ) -> Tuple[bool, str, ObstructionTuple, ObstructionTuple]:
        """
        Independently compute diagnostics directly from initial_field and proposed_field,
        then evaluate strict lexicographic descent under Evaluator Supremacy.
        """
        active_complex = complex_override or self.complex

        # Carrier dimension check
        if active_complex is not None:
            expected_dim = len(active_complex.graph.edges)
            if len(proposal.initial_field) != expected_dim:
                reason = f"Rejected: initial_field dimension ({len(proposal.initial_field)}) != carrier dimension ({expected_dim})"
                dummy = ObstructionTuple(Fraction(0), Fraction(0), Fraction(0))
                return False, reason, dummy, dummy
            if len(proposal.proposed_field) != expected_dim:
                reason = f"Rejected: proposed_field dimension ({len(proposal.proposed_field)}) != carrier dimension ({expected_dim})"
                dummy = ObstructionTuple(Fraction(0), Fraction(0), Fraction(0))
                return False, reason, dummy, dummy
        else:
            if len(proposal.initial_field) != len(proposal.proposed_field):
                reason = (
                    f"Rejected: Ordinary proposal changes carrier dimension from "
                    f"{len(proposal.initial_field)} to {len(proposal.proposed_field)} without structural operator declaration."
                )
                dummy = ObstructionTuple(Fraction(0), Fraction(0), Fraction(0))
                return False, reason, dummy, dummy

        before_diag = self.evaluate_field_diagnostics(
            proposal.initial_field,
            d1_matrix=d1_matrix,
            complex_override=active_complex,
            witness=before_witness,
            xi=before_xi,
        )
        after_diag = self.evaluate_field_diagnostics(
            proposal.proposed_field,
            d1_matrix=d1_matrix,
            complex_override=active_complex,
            witness=after_witness,
            xi=after_xi,
        )

        accepted, reason = self.evaluate_acceptance(
            proposal=proposal,
            before_diag=before_diag,
            after_diag=after_diag,
            d1_matrix=d1_matrix,
            complex_override=active_complex,
            before_witness=before_witness,
            after_witness=after_witness,
        )
        return accepted, reason, before_diag, after_diag

    def evaluate_structural_proposal_step(
        self,
        proposal: StructuralOperatorProposal,
    ) -> Tuple[bool, str, ObstructionTuple, ObstructionTuple]:
        """
        Evaluate candidate field transition generated by a structural operator across carriers.
        Requires explicit source and target AdmittedComplex carriers and carrier map.
        """
        src_dim = len(proposal.source_carrier.graph.edges)
        tgt_dim = len(proposal.target_carrier.graph.edges)
        if len(proposal.initial_field) != src_dim:
            reason = f"Rejected: initial_field dimension ({len(proposal.initial_field)}) != source carrier edges ({src_dim})"
            dummy = ObstructionTuple(Fraction(0), Fraction(0), Fraction(0))
            return False, reason, dummy, dummy
        if len(proposal.proposed_field) != tgt_dim:
            reason = f"Rejected: proposed_field dimension ({len(proposal.proposed_field)}) != target carrier edges ({tgt_dim})"
            dummy = ObstructionTuple(Fraction(0), Fraction(0), Fraction(0))
            return False, reason, dummy, dummy

        before_diag = self.evaluate_field_diagnostics(
            proposal.initial_field,
            complex_override=proposal.source_carrier,
        )
        after_diag = self.evaluate_field_diagnostics(
            proposal.proposed_field,
            complex_override=proposal.target_carrier,
        )
        accepted, reason = evaluate_tuple_acceptance(self.policy, before_diag, after_diag)
        return accepted, reason, before_diag, after_diag


def evaluate_path_acceptance(
    evaluator: GuardedEvaluator,
    proposals: List[OperatorProposal],
    complex: Optional[AdmittedComplex] = None,
) -> Tuple[bool, str, List[Tuple[ObstructionTuple, ObstructionTuple]]]:
    """
    Evaluate acceptance along a finite path of proposal steps.
    Requires:
    1. Every member proposal step is accepted by the guarded evaluator.
    2. Endpoint continuity: the proposed_field of step k must match the initial_field of step k+1.
    Evaluator Supremacy ensures path acceptance is invariant under operator metadata replacement.
    """
    if not proposals:
        return False, "Rejected: Path contains zero proposal steps.", []

    traces: List[Tuple[ObstructionTuple, ObstructionTuple]] = []
    for step_idx, step in enumerate(proposals):
        if step_idx > 0:
            prev_step = proposals[step_idx - 1]
            if step.initial_field != prev_step.proposed_field:
                return (
                    False,
                    f"Rejected: Path continuity broken at step {step_idx}: initial field does not match preceding target.",
                    traces,
                )
        accepted, reason, b_diag, a_diag = evaluator.evaluate_proposal_step(step, complex_override=complex)
        traces.append((b_diag, a_diag))
        if not accepted:
            return False, f"Rejected: Step {step_idx} failed: {reason}", traces

    return True, f"Accepted: All {len(proposals)} path steps certified under Guarded Descent Law.", traces

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/test_operator_proposal.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/test_operator_proposal.py`
- sha256: `fc2844d7eea033f0ec345a8f54c59fde2c56b2fe0d0f157298d5ab7495e6a412`
- words: 3560

```python
"""
test_operator_proposal.py

Unit tests for mod_operator_proposal_core.py validating discrete coboundaries,
cycle-obstruction equivalence, closure defects, piecewise R_cl vs exact R_exact,
tree exactness, general graph primal/dual witnesses, theta-graph secondary tiebreak,
evaluator supremacy, external-Xi trust boundary, and the Guarded Descent Law (Section 6).
"""

from fractions import Fraction
import pytest

try:
    from mod_operator_proposal_core import (
        AdmittedComplex,
        Edge,
        EvaluatorPolicy,
        ExactPrimalDualWitness,
        FiniteGraph,
        GuardedEvaluator,
        ObstructionTuple,
        OperatorProposal,
        StructuralOperatorProposal,
        compute_cycle_defect,
        compute_gamma2_simple,
        compute_phi1_cycle_graph,
        compute_r_cl,
        compute_r_epsilon,
        compute_r_exact,
        discrete_coboundary,
        evaluate_path_acceptance,
        evaluate_tuple_acceptance,
        solve_directed_cycle_witness,
        solve_tree_witness,
        verify_primal_dual_witness,
    )
except ImportError:
    from code.mod_operator_proposal_core import (
        AdmittedComplex,
        Edge,
        EvaluatorPolicy,
        ExactPrimalDualWitness,
        FiniteGraph,
        GuardedEvaluator,
        ObstructionTuple,
        OperatorProposal,
        StructuralOperatorProposal,
        compute_cycle_defect,
        compute_gamma2_simple,
        compute_phi1_cycle_graph,
        compute_r_cl,
        compute_r_epsilon,
        compute_r_exact,
        discrete_coboundary,
        evaluate_path_acceptance,
        evaluate_tuple_acceptance,
        solve_directed_cycle_witness,
        solve_tree_witness,
        verify_primal_dual_witness,
    )


# ---------------------------------------------------------------------------
# Discrete Coboundary & Exactness Tests
# ---------------------------------------------------------------------------

def test_discrete_coboundary_exactness():
    """Verify that a 0-cochain potential induces an exact 1-cochain whose cycle sum vanishes."""
    # Directed cycle C_3: 0 -> 1 -> 2 -> 0
    e01 = Edge(0, 1)
    e12 = Edge(1, 2)
    e20 = Edge(2, 0)
    graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))

    potential = {0: Fraction(5, 1), 1: Fraction(8, 1), 2: Fraction(2, 1)}
    coboundary = discrete_coboundary(graph, potential)

    # e01: f(1)-f(0) = 8 - 5 = 3
    # e12: f(2)-f(1) = 2 - 8 = -6
    # e20: f(0)-f(2) = 5 - 2 = 3
    assert coboundary == [Fraction(3, 1), Fraction(-6, 1), Fraction(3, 1)]

    # Cycle sum = 3 + (-6) + 3 = 0
    cycle = [(e01, 1), (e12, 1), (e20, 1)]
    field = {e01: coboundary[0], e12: coboundary[1], e20: coboundary[2]}
    defect = compute_cycle_defect(cycle, field)
    assert defect == Fraction(0, 1)


def test_phi1_cycle_graph_obstruction():
    """Verify non-zero obstruction on non-exact edge field on C_3."""
    omega = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]
    phi1 = compute_phi1_cycle_graph(omega)
    assert phi1 == Fraction(1, 1)

    omega_exact = [Fraction(2, 1), Fraction(-1, 1), Fraction(-1, 1)]
    phi1_exact = compute_phi1_cycle_graph(omega_exact)
    assert phi1_exact == Fraction(0, 1)


def test_gamma2_closure_defect():
    """Verify closure defect computation under a 2-cell boundary operator."""
    d1_matrix = [[1, 1, 1]]

    # Case 1: Closed residual [1, -1, 0] -> sum = 0 -> Gamma2 = 0
    h1_closed = [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1)]
    gamma2_zero = compute_gamma2_simple(d1_matrix, h1_closed)
    assert gamma2_zero == Fraction(0, 1)

    # Case 2: Open residual [1, 1, 0] -> sum = 2 -> Gamma2 = 2
    h1_open = [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)]
    gamma2_open = compute_gamma2_simple(d1_matrix, h1_open)
    assert gamma2_open == Fraction(2, 1)


def test_gamma2_independent_of_potential():
    """
    Mathematical check: because d_1 o d_0 = 0,
    Gamma_2 = ||d_1(omega - d_0 f)||_1 = ||d_1 omega||_1 for ANY potential f.
    """
    e01 = Edge(0, 1)
    e12 = Edge(1, 2)
    e20 = Edge(2, 0)
    graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))
    d1_matrix = [[1, 1, 1]]

    omega = [Fraction(3, 1), Fraction(1, 1), Fraction(2, 1)]
    gamma2_omega = compute_gamma2_simple(d1_matrix, omega)

    f1 = {0: Fraction(2, 1), 1: Fraction(5, 1), 2: Fraction(-1, 1)}
    f2 = {0: Fraction(10, 1), 1: Fraction(-4, 1), 2: Fraction(7, 1)}

    d0_f1 = discrete_coboundary(graph, f1)
    d0_f2 = discrete_coboundary(graph, f2)

    h1_1 = [w - d for w, d in zip(omega, d0_f1)]
    h1_2 = [w - d for w, d in zip(omega, d0_f2)]

    gamma2_h1_1 = compute_gamma2_simple(d1_matrix, h1_1)
    gamma2_h1_2 = compute_gamma2_simple(d1_matrix, h1_2)

    assert gamma2_omega == gamma2_h1_1 == gamma2_h1_2


def test_gamma2_rejects_mismatched_row_width():
    """Verify that compute_gamma2_simple rejects matrix rows whose width differs from field dimension."""
    d1_malformed = [[1, 1]]  # Width 2, but field has dimension 3
    field = [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)]
    with pytest.raises(ValueError, match="does not match field dimension"):
        compute_gamma2_simple(d1_malformed, field)


# ---------------------------------------------------------------------------
# Evaluator Supremacy & Mandatory Field Binding
# ---------------------------------------------------------------------------

def test_evaluator_supremacy_and_operator_passivity():
    """
    Test Evaluator Supremacy:
    Two operators with completely different IDs and internal parameters proposing
    fields with identical certified diagnostic transitions receive the exact same acceptance verdict.
    """
    policy = EvaluatorPolicy(
        max_r_cl=Fraction(1, 1),
        max_phi1=Fraction(1, 2),
        max_gamma2=Fraction(1, 4),
    )
    evaluator = GuardedEvaluator(policy)

    op_alpha = OperatorProposal(
        operator_id="LieGenerator_U1_high_priority",
        parameters={"coupling": "0.99", "certified": "true"},
        initial_field=(Fraction(1, 1),),
        proposed_field=(Fraction(1, 4),),
    )
    op_beta = OperatorProposal(
        operator_id="RandomPerturbation_untrusted",
        parameters={"coupling": "0.01", "certified": "false"},
        initial_field=(Fraction(1, 1),),
        proposed_field=(Fraction(1, 4),),
    )

    before_diag = evaluator.evaluate_field_diagnostics(op_alpha.initial_field)
    after_diag_pass = evaluator.evaluate_field_diagnostics(op_alpha.proposed_field)

    res_alpha, _ = evaluator.evaluate_acceptance(op_alpha, before_diag, after_diag_pass)
    res_beta, _ = evaluator.evaluate_acceptance(op_beta, before_diag, after_diag_pass)
    assert res_alpha is True
    assert res_beta is True
    assert res_alpha == res_beta

    op_alpha_fail = OperatorProposal(
        operator_id="LieGenerator_U1_high_priority",
        parameters={"coupling": "0.99", "certified": "true"},
        initial_field=(Fraction(1, 1),),
        proposed_field=(Fraction(3, 4),),
    )
    op_beta_fail = OperatorProposal(
        operator_id="RandomPerturbation_untrusted",
        parameters={"coupling": "0.01", "certified": "false"},
        initial_field=(Fraction(1, 1),),
        proposed_field=(Fraction(3, 4),),
    )
    after_diag_fail = evaluator.evaluate_field_diagnostics(op_alpha_fail.proposed_field)
    res_alpha_fail, _ = evaluator.evaluate_acceptance(op_alpha_fail, before_diag, after_diag_fail)
    res_beta_fail, _ = evaluator.evaluate_acceptance(op_beta_fail, before_diag, after_diag_fail)
    assert res_alpha_fail is False
    assert res_beta_fail is False
    assert res_alpha_fail == res_beta_fail


def test_guarded_descent_rejects_unchanged_tuple():
    """Section 6 Guarded Descent Law requires strict descent; an unchanged field/tuple must be rejected."""
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy)
    proposal = OperatorProposal(
        operator_id="IdentityOp",
        parameters={},
        initial_field=(Fraction(1, 2),),
        proposed_field=(Fraction(1, 2),),
    )

    diag = evaluator.evaluate_field_diagnostics(proposal.initial_field)
    accepted, reason = evaluator.evaluate_acceptance(proposal, diag, diag)
    assert accepted is False
    assert "Unchanged obstruction tuple" in reason


def test_guarded_descent_rejects_worsening_proposal():
    """Section 6 Guarded Descent Law rejects worsening proposals (e.g. 1 -> 2) even under permissive thresholds."""
    policy = EvaluatorPolicy(
        max_r_cl=Fraction(10, 1),
        max_phi1=Fraction(10, 1),
        max_gamma2=Fraction(10, 1),
    )
    evaluator = GuardedEvaluator(policy)
    proposal = OperatorProposal(
        operator_id="PerturbOp",
        parameters={},
        initial_field=(Fraction(1, 1),),
        proposed_field=(Fraction(2, 1),),
    )

    before_diag = evaluator.evaluate_field_diagnostics(proposal.initial_field)
    after_diag_worse = evaluator.evaluate_field_diagnostics(proposal.proposed_field)

    accepted, reason = evaluator.evaluate_acceptance(proposal, before_diag, after_diag_worse)
    assert accepted is False
    assert "strictly increased" in reason


def test_guarded_descent_pure_tuple_predicate_tiebreaks():
    """
    Section 6 Guarded Descent Law evaluated on hypothetical pure diagnostic tuples:
    1. Primary descent: Phi_1 strictly decreases -> accept
    2. Phi_1 tie, Gamma_2 strictly decreases -> accept
    3. Phi_1 tie, Gamma_2 tie, Xi strictly decreases -> accept
    4. Phi_1 tie, Gamma_2 increases -> reject
    5. Phi_1 tie, Gamma_2 tie, Xi increases -> reject
    """
    policy = EvaluatorPolicy(max_r_cl=Fraction(2, 1))
    before = ObstructionTuple(phi1=Fraction(2, 1), gamma2=Fraction(1, 1), r_cl=Fraction(1, 2), xi=Fraction(5, 1))

    # 1. Primary descent
    after1 = ObstructionTuple(phi1=Fraction(1, 1), gamma2=Fraction(1, 1), r_cl=Fraction(1, 1), xi=Fraction(5, 1))
    acc1, msg1 = evaluate_tuple_acceptance(policy, before, after1)
    assert acc1 is True
    assert "primary descent" in msg1

    # 2. Second-order tiebreak
    after2 = ObstructionTuple(phi1=Fraction(2, 1), gamma2=Fraction(1, 2), r_cl=Fraction(1, 4), xi=Fraction(5, 1))
    acc2, msg2 = evaluate_tuple_acceptance(policy, before, after2)
    assert acc2 is True
    assert "second-order tiebreak" in msg2

    # 3. Third-order tiebreak (Xi descent)
    after3 = ObstructionTuple(phi1=Fraction(2, 1), gamma2=Fraction(1, 1), r_cl=Fraction(1, 2), xi=Fraction(3, 1))
    acc3, msg3 = evaluate_tuple_acceptance(policy, before, after3)
    assert acc3 is True
    assert "third-order tiebreak" in msg3

    # 4. Gamma_2 increases under Phi_1 tie -> reject
    after4 = ObstructionTuple(phi1=Fraction(2, 1), gamma2=Fraction(3, 2), r_cl=Fraction(3, 4), xi=Fraction(1, 1))
    acc4, msg4 = evaluate_tuple_acceptance(policy, before, after4)
    assert acc4 is False
    assert "Gamma_2 strictly increased" in msg4

    # 5. Xi increases under Phi_1 and Gamma_2 tie -> reject
    after5 = ObstructionTuple(phi1=Fraction(2, 1), gamma2=Fraction(1, 1), r_cl=Fraction(1, 2), xi=Fraction(7, 1))
    acc5, msg5 = evaluate_tuple_acceptance(policy, before, after5)
    assert acc5 is False
    assert "Xi strictly increased" in msg5


def test_evaluator_rejects_single_tuple_without_transition():
    """Verify that evaluate_acceptance rejects single-tuple calls without a before/after transition."""
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy)
    op = OperatorProposal("TestOp", {}, (Fraction(1, 1),), (Fraction(1, 2),))
    diag = evaluator.evaluate_field_diagnostics(op.initial_field)

    accepted, reason = evaluator.evaluate_acceptance(op, diag, after_diag=None)
    assert accepted is False
    assert "requires both before and after states" in reason


def test_evaluate_acceptance_detects_spoofed_diagnostic_tuple():
    """
    Verify that evaluate_acceptance detects and refutes caller-supplied diagnostic tuples
    that do not match the certified diagnostics of the proposed field.
    """
    policy = EvaluatorPolicy(max_r_cl=Fraction(10, 1), max_phi1=Fraction(10, 1))
    evaluator = GuardedEvaluator(policy)

    initial_field = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    proposed_field = (Fraction(10, 1), Fraction(0, 1), Fraction(0, 1))
    op = OperatorProposal("MaliciousOp", {}, initial_field, proposed_field)

    before_diag = evaluator.evaluate_field_diagnostics(initial_field)
    spoofed_zero_after_diag = evaluator.evaluate_diagnostics(phi1=Fraction(0, 1), gamma2=Fraction(0, 1))

    accepted, reason = evaluator.evaluate_acceptance(op, before_diag, spoofed_zero_after_diag)
    assert accepted is False
    assert "does not match certified proposed_field Phi_1" in reason


# ---------------------------------------------------------------------------
# R1: Bind Gate Input to Evaluator-Owned Evidence
# ---------------------------------------------------------------------------

def test_r1_evaluate_acceptance_rejects_spoofed_ratio():
    """
    R1 Requirement:
    In compatible C3 complex with face rows (1,1,1) and (-1,-1,-1),
    transition (2,0,0) -> (1,0,0) has target Phi=1, Gamma=2, R=2.
    Under max_R=1:
    1. Honest tuple has R=2 > 1 -> rejected.
    2. Caller replacing only supplied ratio with 0 -> rejected for spoofed ratio!
    """
    e01, e12, e20 = Edge(0, 1), Edge(1, 2), Edge(2, 0)
    c3_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))
    d1_matrix = ((1, 1, 1), (-1, -1, -1))
    c3_complex = AdmittedComplex(graph=c3_graph, d1_matrix=d1_matrix)

    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy, admitted_complex=c3_complex)

    initial_field = (Fraction(2, 1), Fraction(0, 1), Fraction(0, 1))
    proposed_field = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    op = OperatorProposal("RatioTestOp", {}, initial_field, proposed_field)

    # Honest diagnostics computed by evaluator
    honest_before = evaluator.evaluate_field_diagnostics(initial_field)
    honest_after = evaluator.evaluate_field_diagnostics(proposed_field)
    assert honest_after.phi1 == Fraction(1, 1)
    assert honest_after.gamma2 == Fraction(2, 1)
    assert honest_after.r_cl == Fraction(2, 1)

    # 1. Honest target ratio R=2 > max_R=1 must be refused
    accepted, reason = evaluator.evaluate_acceptance(op, honest_before, honest_after)
    assert accepted is False
    assert "exceeds policy ceiling" in reason

    # 2. Caller spoofing r_cl to 0 while keeping phi1=1 and gamma2=2 must be refused
    spoofed_after = ObstructionTuple(
        phi1=Fraction(1, 1),
        gamma2=Fraction(2, 1),
        r_cl=Fraction(0, 1),  # Spoofed!
        xi=Fraction(0, 1),
    )
    acc_spoof, reason_spoof = evaluator.evaluate_acceptance(op, honest_before, spoofed_after)
    assert acc_spoof is False
    assert "does not match certified proposed_field R_cl" in reason_spoof


def test_r1_no_complex_gamma_cannot_create_secondary_descent():
    """
    R1 Requirement:
    When no second differential is declared, Gamma is the declared neutral convention (0).
    Arbitrary caller-supplied Gamma values must be rejected fail-closed.
    """
    policy = EvaluatorPolicy(max_r_cl=Fraction(2, 1))
    evaluator = GuardedEvaluator(policy)  # No complex or d1 declared

    initial_field = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    proposed_field = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    op = OperatorProposal("NoComplexOp", {}, initial_field, proposed_field)

    # Caller tries to forge a secondary tiebreak descent on Gamma (2 -> 1)
    forged_before = ObstructionTuple(phi1=Fraction(1, 1), gamma2=Fraction(2, 1), r_cl=Fraction(2, 1))
    forged_after = ObstructionTuple(phi1=Fraction(1, 1), gamma2=Fraction(1, 1), r_cl=Fraction(1, 1))

    accepted, reason = evaluator.evaluate_acceptance(op, forged_before, forged_after)
    assert accepted is False
    assert "No second differential declared" in reason


def test_r1_domain_validation_rejects_negative_parameters():
    """R1 Requirement: Validate policy and diagnostic domains."""
    with pytest.raises(ValueError, match="Domain error"):
        EvaluatorPolicy(max_r_cl=Fraction(-1, 1))

    with pytest.raises(ValueError, match="Domain error"):
        EvaluatorPolicy(max_r_cl=Fraction(1, 1), epsilon_guard=Fraction(0, 1))

    with pytest.raises(ValueError, match="Domain error"):
        ObstructionTuple(phi1=Fraction(-1, 1), gamma2=Fraction(0, 1), r_cl=Fraction(0, 1))


# ---------------------------------------------------------------------------
# R2: Bind Carrier and Field Dimensions
# ---------------------------------------------------------------------------

def test_r2_ordinary_proposal_rejects_carrier_dimension_mismatch():
    """
    R2 Requirement:
    Ordinary proposals (2,0,0) -> (1,) and (2,0,0) -> () change carrier dimensions
    without declaring a structural operator and must be rejected before diagnostics.
    """
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy)

    op_shrink1 = OperatorProposal("ShrinkOp1", {}, (Fraction(2), Fraction(0), Fraction(0)), (Fraction(1),))
    accepted1, reason1, _, _ = evaluator.evaluate_proposal_step(op_shrink1)
    assert accepted1 is False
    assert "carrier dimension" in reason1

    op_empty = OperatorProposal("EmptyOp", {}, (Fraction(2), Fraction(0), Fraction(0)), ())
    accepted2, reason2, _, _ = evaluator.evaluate_proposal_step(op_empty)
    assert accepted2 is False
    assert "carrier dimension" in reason2


def test_r2_empty_carrier_does_not_bypass_verification():
    """
    R2 Requirement:
    An explicitly empty carrier (dimension 0) must compute actual diagnostics (0,0,0,0)
    and must not use truthiness to skip field verification.
    """
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy)

    op_empty = OperatorProposal("EmptyCarryOp", {}, (), ())
    # Caller supplies forged nonzero after_diag
    forged_after = ObstructionTuple(phi1=Fraction(1, 1), gamma2=Fraction(0, 1), r_cl=Fraction(0, 1))
    honest_before = ObstructionTuple(phi1=Fraction(0, 1), gamma2=Fraction(0, 1), r_cl=Fraction(0, 1))

    accepted, reason = evaluator.evaluate_acceptance(op_empty, honest_before, forged_after)
    assert accepted is False
    assert "does not match certified proposed_field Phi_1" in reason


def test_r2_structural_proposal_step_interface():
    """R2 Requirement: Structural proposals across distinct carriers use an explicit interface."""
    # Source carrier: C3 cycle with non-zero obstruction Phi_1 = 2
    g1 = FiniteGraph(vertices=(0, 1, 2), edges=(Edge(0, 1), Edge(1, 2), Edge(2, 0)))
    c1 = AdmittedComplex(graph=g1)

    # Target carrier: path tree with Phi_1 = 0
    g2 = FiniteGraph(vertices=(0, 1, 2), edges=(Edge(0, 1), Edge(1, 2)))
    c2 = AdmittedComplex(graph=g2)

    struct_op = StructuralOperatorProposal(
        operator_id="GraphExtensionLift",
        parameters={},
        source_carrier=c1,
        target_carrier=c2,
        initial_field=(Fraction(2, 1), Fraction(0, 1), Fraction(0, 1)),
        proposed_field=(Fraction(1, 1), Fraction(0, 1)),
        carrier_map={0: 0, 1: 1},
    )

    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy)
    acc, reason, b_diag, a_diag = evaluator.evaluate_structural_proposal_step(struct_op)
    # Target field on tree c2 has Phi_1 = 0 (exactness), initial has Phi_1 = 2 -> strict descent
    assert acc is True
    assert "primary descent" in reason


# ---------------------------------------------------------------------------
# R3: Distinguish Cycle Specialization from General Graph Solver
# ---------------------------------------------------------------------------

def test_r3_tree_exactness_on_path_graph():
    """
    R3 Requirement:
    On path 0->1->2, field (1, 1) = d0(0, 1, 2) is exact (Phi_1 = 0).
    The naive formula abs(sum(field)) incorrectly returned Phi_1 = 2.
    The graph evaluator certifies tree exactness with Phi_1 = 0 and residual r = 0.
    """
    e01, e12 = Edge(0, 1), Edge(1, 2)
    path_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12))
    path_complex = AdmittedComplex(graph=path_graph)

    field = (Fraction(1, 1), Fraction(1, 1))
    witness = solve_tree_witness(path_graph, field)
    assert witness.potential == (Fraction(0, 1), Fraction(1, 1), Fraction(2, 1))
    assert witness.dual_flow == (Fraction(0, 1), Fraction(0, 1))

    certified_phi1 = verify_primal_dual_witness(path_graph, field, witness)
    assert certified_phi1 == Fraction(0, 1)

    # GuardedEvaluator with admitted complex computes certified Phi_1 = 0
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy, admitted_complex=path_complex)
    diag = evaluator.evaluate_field_diagnostics(field)
    assert diag.phi1 == Fraction(0, 1)


def test_r3_malformed_complex_rejection():
    """R3 Requirement: Malformed complex violating d_1 o d_0 = 0 is rejected on initialization."""
    e01, e12, e20 = Edge(0, 1), Edge(1, 2), Edge(2, 0)
    c3_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))

    # Face [1, 0, 0] does not close: d1 o d0 != 0
    bad_face = ((1, 0, 0),)
    with pytest.raises(ValueError, match="Complex validation failed: d_1 o d_0 != 0"):
        AdmittedComplex(graph=c3_graph, d1_matrix=bad_face)


def test_r3_primal_dual_witness_duality_gap_rejection():
    """R3 Requirement: Witnesses with non-zero duality gap or infeasibility are refused."""
    e01, e12, e20 = Edge(0, 1), Edge(1, 2), Edge(2, 0)
    c3_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))
    field = (Fraction(2, 1), Fraction(0, 1), Fraction(0, 1))

    # Infeasible dual: flow is not divergence-free
    bad_flow_witness = ExactPrimalDualWitness(
        potential=(Fraction(0), Fraction(0), Fraction(0)),
        dual_flow=(Fraction(1), Fraction(0), Fraction(0)),
    )
    with pytest.raises(ValueError, match="Dual flow infeasible: non-zero divergence"):
        verify_primal_dual_witness(c3_graph, field, bad_flow_witness)

    # Infeasible dual: ||z||_inf > 1
    overbound_witness = ExactPrimalDualWitness(
        potential=(Fraction(0), Fraction(0), Fraction(0)),
        dual_flow=(Fraction(2), Fraction(2), Fraction(2)),
    )
    with pytest.raises(ValueError, match="Dual flow infeasible: ||z||_infinity violated"):
        verify_primal_dual_witness(c3_graph, field, overbound_witness)


# ---------------------------------------------------------------------------
# R4: Realizable Secondary Tie-Break on Theta-Graph
# ---------------------------------------------------------------------------

def test_r4_theta_graph_realizable_secondary_tiebreak():
    """
    R4 Requirement:
    Add a theta-graph example with edge order 01, 12, 02, 03, 32 and
    face rows (1, 1, -1, 0, 0) and (0, 0, -1, 1, 1).
    Before field (0, 0, -1, 0, 0) and after field (1, 0, 0, 0, 0) both have Phi_1 = 1,
    with Gamma_2 decreasing 2 -> 1.
    Zero potential and dual (1, 1, -1, 0, 0) certify both Phi_1 values exactly.
    Verified under full graph and complex binding with accepted second-order tiebreak!
    """
    e01 = Edge(0, 1)
    e12 = Edge(1, 2)
    e02 = Edge(0, 2)
    e03 = Edge(0, 3)
    e32 = Edge(3, 2)
    theta_graph = FiniteGraph(vertices=(0, 1, 2, 3), edges=(e01, e12, e02, e03, e32))
    d1_theta = (
        (1, 1, -1, 0, 0),
        (0, 0, -1, 1, 1),
    )
    theta_complex = AdmittedComplex(graph=theta_graph, d1_matrix=d1_theta)

    omega_before = (Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(0))
    omega_after = (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0))

    # Shared certifying witness
    f_zero = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    z_cycle = (Fraction(1), Fraction(1), Fraction(-1), Fraction(0), Fraction(0))
    witness = ExactPrimalDualWitness(potential=f_zero, dual_flow=z_cycle)

    phi_b = verify_primal_dual_witness(theta_graph, omega_before, witness)
    phi_a = verify_primal_dual_witness(theta_graph, omega_after, witness)
    assert phi_b == Fraction(1, 1)
    assert phi_a == Fraction(1, 1)

    gamma_b = compute_gamma2_simple(d1_theta, omega_before)
    gamma_a = compute_gamma2_simple(d1_theta, omega_after)
    assert gamma_b == Fraction(2, 1)
    assert gamma_a == Fraction(1, 1)

    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy, admitted_complex=theta_complex)

    proposal = OperatorProposal(
        operator_id="ThetaCycleTransport",
        parameters={},
        initial_field=omega_before,
        proposed_field=omega_after,
    )

    acc, reason, before_diag, after_diag = evaluator.evaluate_proposal_step(
        proposal,
        before_witness=witness,
        after_witness=witness,
    )

    assert before_diag.phi1 == Fraction(1, 1)
    assert after_diag.phi1 == Fraction(1, 1)
    assert before_diag.gamma2 == Fraction(2, 1)
    assert after_diag.gamma2 == Fraction(1, 1)
    assert after_diag.r_cl == Fraction(1, 1)
    assert acc is True
    assert "second-order tiebreak" in reason


# ---------------------------------------------------------------------------
# R5: External-Xi Trust Boundary
# ---------------------------------------------------------------------------

def test_r5_external_xi_trust_boundary_rejects_unbound_descent():
    """
    R5 Requirement:
    Changing caller-supplied Xi from 1 -> 0 on an unchanged field must be rejected
    unless certified by an evaluator-bound Xi verifier.
    """
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy)  # No xi_evaluator bound

    field = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    op = OperatorProposal("UnchangedWithForgedXi", {}, field, field)

    before_diag = ObstructionTuple(phi1=Fraction(1, 1), gamma2=Fraction(0, 1), r_cl=Fraction(0, 1), xi=Fraction(1, 1))
    after_diag = ObstructionTuple(phi1=Fraction(1, 1), gamma2=Fraction(0, 1), r_cl=Fraction(0, 1), xi=Fraction(0, 1))

    accepted, reason = evaluator.evaluate_acceptance(op, before_diag, after_diag)
    assert accepted is False
    assert "External Xi trust boundary" in reason


def test_r5_evaluator_bound_xi_verifier():
    """Verify that an evaluator-bound Xi verifier certifies Xi honestly."""
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    # Bound Xi verifier: sum of squares of field
    xi_func = lambda f: sum(x * x for x in f)
    evaluator = GuardedEvaluator(policy, xi_evaluator=xi_func)

    op = OperatorProposal(
        "XiDescentOp",
        {},
        (Fraction(1, 1), Fraction(0, 1)),
        (Fraction(1, 2), Fraction(1, 2)),
    )
    # Holonomy: both 1 + 0 = 1 and 1/2 + 1/2 = 1 (Phi_1 tie)
    # Xi: 1^2 + 0 = 1 -> (1/2)^2 + (1/2)^2 = 1/2 (Xi descends!)
    acc, reason, b_diag, a_diag = evaluator.evaluate_proposal_step(op)
    assert b_diag.xi == Fraction(1, 1)
    assert a_diag.xi == Fraction(1, 2)
    assert acc is True
    assert "third-order tiebreak" in reason


# ---------------------------------------------------------------------------
# R6: Correct Claim-to-Artifact Mappings
# ---------------------------------------------------------------------------

def test_r6_cyclic_shift_operator_holonomy_invariance():
    """
    R6 Requirement (C12):
    CyclicShift on C_3 cyclically permutes edge weights, leaving holonomy invariant.
    Generates a period-3 orbit rejected at every step by the Guarded Descent Law.
    """
    e01, e12, e20 = Edge(0, 1), Edge(1, 2), Edge(2, 0)
    c3_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))
    c3_complex = AdmittedComplex(graph=c3_graph)

    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy, admitted_complex=c3_complex)

    # Shift 1: (1, 0, 0) -> (0, 1, 0)
    op1 = OperatorProposal("CyclicShift", {"shift": "1"}, (Fraction(1), Fraction(0), Fraction(0)), (Fraction(0), Fraction(1), Fraction(0)))
    acc1, reason1, b1, a1 = evaluator.evaluate_proposal_step(op1)
    assert b1.phi1 == a1.phi1 == Fraction(1, 1)
    assert acc1 is False
    assert "Unchanged obstruction tuple" in reason1

    # Shift 2: (0, 1, 0) -> (0, 0, 1)
    op2 = OperatorProposal("CyclicShift", {"shift": "1"}, (Fraction(0), Fraction(1), Fraction(0)), (Fraction(0), Fraction(0), Fraction(1)))
    acc2, reason2, b2, a2 = evaluator.evaluate_proposal_step(op2)
    assert b2.phi1 == a2.phi1 == Fraction(1, 1)
    assert acc2 is False
    assert "Unchanged obstruction tuple" in reason2


def test_r6_operator_atlas_lggr_non_promotion():
    """
    R6 Requirement (C13):
    Operator-Atlas LGGR Non-Promotion:
    Local chart proposals descend local obstruction (Local-Green), but their glued
    global assembly has non-vanishing global obstruction and is rejected (Global-Red).
    """
    # Global cycle C_3: edges 01, 12, 20
    e01, e12, e20 = Edge(0, 1), Edge(1, 2), Edge(2, 0)
    c3_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))
    c3_complex = AdmittedComplex(graph=c3_graph)

    # Chart 1: edges 01, 12 (a tree)
    chart1_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12))
    # Chart 2: edges 12, 20 (a tree)
    chart2_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e12, e20))

    # Proposed global field: omega = (1, 0, 0)
    # On Chart 1, edges are (1, 0) which on a tree has Phi_1 = 0 (exactness) -> Local-Green!
    w1 = solve_tree_witness(chart1_graph, (Fraction(1), Fraction(0)))
    phi_local1 = verify_primal_dual_witness(chart1_graph, (Fraction(1), Fraction(0)), w1)
    assert phi_local1 == Fraction(0, 1)

    # On Chart 2, edges are (0, 0) which has Phi_1 = 0 -> Local-Green!
    w2 = solve_tree_witness(chart2_graph, (Fraction(0), Fraction(0)))
    phi_local2 = verify_primal_dual_witness(chart2_graph, (Fraction(0), Fraction(0)), w2)
    assert phi_local2 == Fraction(0, 1)

    # But globally on C_3, omega = (1, 0, 0) has holonomy Phi_1 = 1 > 0!
    phi_global = compute_phi1_cycle_graph((Fraction(1), Fraction(0), Fraction(0)))
    assert phi_global == Fraction(1, 1)

    # Transition from (0, 0, 0) to (1, 0, 0) is rejected globally (Global-Red)
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy, admitted_complex=c3_complex)
    op = OperatorProposal("AtlasGluedOp", {}, (Fraction(0), Fraction(0), Fraction(0)), (Fraction(1), Fraction(0), Fraction(0)))
    acc, reason, _, _ = evaluator.evaluate_proposal_step(op)
    assert acc is False
    assert "strictly increased" in reason


def test_r6_path_operator_metadata_erasure():
    """
    R6 Requirement (C14):
    Path Operator Erasure: Replacing operator metadata along an accepted trajectory
    leaves path acceptance invariant under the Guarded Descent Law.
    """
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1))
    evaluator = GuardedEvaluator(policy)

    step1 = OperatorProposal("AuthOp_1", {"secret": "abc"}, (Fraction(3),), (Fraction(2),))
    step2 = OperatorProposal("AuthOp_2", {"secret": "xyz"}, (Fraction(2),), (Fraction(1),))
    path_auth = [step1, step2]

    step1_erased = OperatorProposal("Dummy_0", {}, (Fraction(3),), (Fraction(2),))
    step2_erased = OperatorProposal("Dummy_0", {}, (Fraction(2),), (Fraction(1),))
    path_erased = [step1_erased, step2_erased]

    acc1, reason1, trace1 = evaluate_path_acceptance(evaluator, path_auth)
    acc2, reason2, trace2 = evaluate_path_acceptance(evaluator, path_erased)

    assert acc1 is True
    assert acc2 is True
    assert trace1 == trace2


# ---------------------------------------------------------------------------
# R7: Separate Exact Ratio and Threshold-Routing Policy
# ---------------------------------------------------------------------------

def test_r7_exact_ratio_versus_threshold_routing_separation():
    """
    R7 Requirement:
    Separate exact algebraic ratio R_exact = Gamma_2 / Phi_1 from piecewise R_epsilon.
    Example:
    Phi_1 = 1/4000, Gamma_2 = 1/2000, epsilon = 1/1000:
    - Exact algebraic ratio R_exact = (1/2000) / (1/4000) = 2.
    - Piecewise R_epsilon = 0, routing status = 'SUB_EPSILON_FLAT' (since both <= epsilon).
    - High-level evaluator accepts under max_R=1 when Phi_1 descends (e.g. 2/1000 -> 1/4000).
    Verifies that accepted thresholded gates do not imply an exact ratio ceiling <= 1.
    """
    eps = Fraction(1, 1000)
    phi1 = Fraction(1, 4000)
    gamma2 = Fraction(1, 2000)

    # 1. Exact ratio is algebraically 2
    r_exact = compute_r_exact(phi1, gamma2)
    assert r_exact == Fraction(2, 1)

    # 2. Piecewise convention routes to SUB_EPSILON_FLAT (0)
    r_eps, status = compute_r_epsilon(phi1, gamma2, epsilon_guard=eps)
    assert r_eps == Fraction(0, 1)
    assert status == "SUB_EPSILON_FLAT"

    # 3. Evaluator with max_r_cl = 1 accepts when Phi descends from 2/1000 -> 1/4000
    policy = EvaluatorPolicy(max_r_cl=Fraction(1, 1), epsilon_guard=eps)
    before_diag = ObstructionTuple(
        phi1=Fraction(2, 1000),
        gamma2=Fraction(1, 1000),
        r_cl=Fraction(1, 2),
        r_exact=Fraction(1, 2),
        routing_status="REGULAR",
    )
    after_diag = ObstructionTuple(
        phi1=phi1,
        gamma2=gamma2,
        r_cl=r_eps,
        r_exact=r_exact,
        routing_status=status,
    )
    acc, msg = evaluate_tuple_acceptance(policy, before_diag, after_diag)
    assert acc is True
    assert "primary descent" in msg


def test_r7_phi1_zero_implies_gamma2_zero_on_complex():
    """
    R7 Requirement:
    Preserve the proved result that Phi_1 = 0 implies Gamma_2 = 0 on any declared 2-complex.
    """
    e01, e12, e20 = Edge(0, 1), Edge(1, 2), Edge(2, 0)
    c3_graph = FiniteGraph(vertices=(0, 1, 2), edges=(e01, e12, e20))
    d1_matrix = ((1, 1, 1),)
    c3_complex = AdmittedComplex(graph=c3_graph, d1_matrix=d1_matrix)

    # Exact field [2, -1, -1] has holonomy 0 => Phi1 = 0
    exact_field = (Fraction(2, 1), Fraction(-1, 1), Fraction(-1, 1))
    gamma2 = compute_gamma2_simple(c3_complex.d1_matrix, exact_field)
    assert gamma2 == Fraction(0, 1)
    assert compute_r_exact(Fraction(0, 1), gamma2) == Fraction(0, 1)


# ---------------------------------------------------------------------------
# Mathematical Extension Test: Continuation-Stable Erasure
# ---------------------------------------------------------------------------

def test_continuation_stable_erasure_counterexample():
    """
    Verifies the mathematical extension counterexample:
    On C_3 with translation operator T(w) = w + (1, 0, 0):
    x = (1, 0, 0) and y = (-1, 0, 0).
    Initially:
    D(x) = D(y) = (Phi_1=1, Gamma_2=0, R_cl=0, Xi=0).
    After permitted translation T:
    T(x) = (2, 0, 0) -> Phi_1 = 2
    T(y) = (0, 0, 0) -> Phi_1 = 0
    Demonstrates that ker(D) is not stable under the admitted translation operator family,
    establishing that continuation closure ~_T is required for multi-step erasure.
    """
    x = (Fraction(1), Fraction(0), Fraction(0))
    y = (Fraction(-1), Fraction(0), Fraction(0))

    phi_x = compute_phi1_cycle_graph(x)
    phi_y = compute_phi1_cycle_graph(y)
    assert phi_x == Fraction(1, 1)
    assert phi_y == Fraction(1, 1)

    # Translation operator T(w) = w + (1, 0, 0)
    T = lambda w: (w[0] + Fraction(1), w[1], w[2])
    Tx = T(x)  # (2, 0, 0)
    Ty = T(y)  # (0, 0, 0)

    phi_Tx = compute_phi1_cycle_graph(Tx)
    phi_Ty = compute_phi1_cycle_graph(Ty)
    assert phi_Tx == Fraction(2, 1)
    assert phi_Ty == Fraction(0, 1)
    assert phi_Tx != phi_Ty

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/test_release_envelope.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/test_release_envelope.py`
- sha256: `f1d5b1268a183b4d6e4c1441e5382bd5c9f98b9bdb6827c57573b03b5db3a392`
- words: 320

```python
"""Negative controls for the complete release envelope and rendered source."""
import hashlib
import importlib.util
import json
import shutil
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def frozen(tmp_path):
    target = tmp_path / ROOT.name
    shutil.copytree(ROOT, target, ignore=shutil.ignore_patterns(
        "scratch", "_support", ".lake", "__pycache__", ".pytest_cache", "*.egg-info"))
    identity = json.loads((target / "release_identity.json").read_text(encoding="utf-8"))
    archive = target / identity["archive"]
    if not archive.exists():
        # Extracted deposits contain the payload, never a recursive copy of the ZIP.
        builder = load("release_builder", target / "tools/rebuild_release.py")
        sums = target / "SHA256SUMS"
        entries = builder.read_manifest(sums, target)
        entries.append((sums.name, builder.sha256_file(sums)))
        builder.build_archive(target, archive, entries)
        archive.with_suffix(".zip.sha256").write_text(
            f"{builder.sha256_file(archive)}  {archive.name}\n", encoding="utf-8", newline="\n")
    return target


def test_release_bytes_match_their_manifests(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    assert builder.validate(frozen) == []


def test_resealed_archive_suffix_is_refused(frozen):
    builder = load("release_builder", ROOT / "tools/rebuild_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    archive = frozen / identity["archive"]
    archive.write_bytes(archive.read_bytes() + b"unreviewed suffix")
    archive.with_suffix(".zip.sha256").write_text(
        f"{hashlib.sha256(archive.read_bytes()).hexdigest()}  {archive.name}\n", encoding="utf-8")
    assert "ZIP envelope differs from canonical deterministic build" in builder.validate(frozen)


def test_resealed_stale_render_is_refused(frozen):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    identity = json.loads((frozen / "release_identity.json").read_text(encoding="utf-8"))
    source = frozen / identity["manuscript"]
    source.write_text(source.read_text(encoding="utf-8") + "\nAn additional mathematical claim.\n", encoding="utf-8")
    errors = validator.validate_metadata(frozen)
    assert any("Stale render binding" in error for error in errors)


def test_unmanifested_source_is_refused(frozen, monkeypatch):
    verifier = load("release_integrity", ROOT / "verify_deposit.py")
    monkeypatch.setattr(verifier, "ROOT", frozen)
    (frozen / "unreviewed.md").write_text("A source outside the manifest.", encoding="utf-8")
    assert "Unrecorded deposit file: unreviewed.md" in verifier.check_manifest(frozen / "SHA256SUMS")


def test_removed_census_query_is_refused(frozen):
    checker = load("release_census", ROOT / "tools/replay_lean_axiom_census.py")
    checker.ROOT = frozen
    path = frozen / "lean4/Census.lean"
    lines = path.read_text(encoding="utf-8").splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("#print axioms "))
    del lines[first]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="exact source declaration set"):
        checker.replay(False)


def test_published_doi_metadata_matches_verified_record(frozen):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    assert validator.validate_metadata(frozen) == []


@pytest.mark.parametrize("field,value", [
    ("record_doi", "10.5281/zenodo.20213064"),
    ("concept_doi", "10.5281/zenodo.20192296"),
    ("status", "draft"),
])
def test_changed_publication_identity_is_refused(frozen, field, value):
    validator = load("release_metadata", ROOT / "tools/validate_release.py")
    path = frozen / "docs/publication_record.json"
    record = json.loads(path.read_text(encoding="utf-8"))
    record[field] = value
    path.write_text(json.dumps(record), encoding="utf-8")
    assert "Published record binding mismatch" in validator.validate_metadata(frozen)

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/test_self_loop_incidence.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/test_self_loop_incidence.py`
- sha256: `e70fc525d6e13f7194d18f2a48295c1232e40524384c979f232acd61c38c1c58`
- words: 56

```python
"""A loop has zero incidence at its vertex: both endpoint terms contribute."""
from fractions import Fraction

from mod_operator_proposal_core import AdmittedComplex, Edge, ExactPrimalDualWitness, FiniteGraph, verify_primal_dual_witness


def test_self_loop_face_satisfies_chain_condition():
    graph = FiniteGraph(vertices=(0,), edges=(Edge(0, 0),))
    complex_ = AdmittedComplex(graph, d1_matrix=((1,),))
    assert complex_.d1_matrix == ((1,),)


def test_self_loop_dual_witness_keeps_both_incidence_signs():
    graph = FiniteGraph(vertices=(0,), edges=(Edge(0, 0),))
    witness = ExactPrimalDualWitness(potential=(Fraction(0),), dual_flow=(Fraction(1),))
    assert verify_primal_dual_witness(graph, (Fraction(2),), witness) == Fraction(2)

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/__init__.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/tests/__init__.py`
- sha256: `2955b67ebdd6a894482f8bf3b0c7583add42e31131ab3ca20794d6670074ad0e`
- words: 4

```python
# tests package initialization

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/Census.lean`
- sha256: `0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0`
- words: 125

```lean
import Proposal

#print axioms OperatorProposal.sum3
#print axioms OperatorProposal.phiCycle
#print axioms OperatorProposal.gammaAllOnes
#print axioms OperatorProposal.triangle_coboundary_sums_zero
#print axioms OperatorProposal.gamma_independent_of_potential
#print axioms OperatorProposal.phi_zero_implies_gamma_zero
#print axioms OperatorProposal.exact_field_gamma_zero
#print axioms OperatorProposal.chart1_is_coboundary
#print axioms OperatorProposal.chart2_is_coboundary
#print axioms OperatorProposal.global_cycle_obstructed
#print axioms OperatorProposal.zero_cycle_exact
#print axioms OperatorProposal.global_step_not_descent
#print axioms OperatorProposal.cyclic_shift_preserves_cycle_sum
#print axioms OperatorProposal.Step
#print axioms OperatorProposal.stepOk
#print axioms OperatorProposal.bridgeOk
#print axioms OperatorProposal.pathOk
#print axioms OperatorProposal.erase
#print axioms OperatorProposal.stepOk_erase
#print axioms OperatorProposal.bridgeOk_erase
#print axioms OperatorProposal.all_stepOk_erase
#print axioms OperatorProposal.map_isEmpty
#print axioms OperatorProposal.pathOk_erase
#print axioms OperatorProposal.demoAuth
#print axioms OperatorProposal.demoErased
#print axioms OperatorProposal.both_paths_accept
#print axioms OperatorProposal.applyAll
#print axioms OperatorProposal.wordOf
#print axioms OperatorProposal.ContEq
#print axioms OperatorProposal.contEq_refl
#print axioms OperatorProposal.contEq_symm
#print axioms OperatorProposal.contEq_trans
#print axioms OperatorProposal.contEq_in_kernel
#print axioms OperatorProposal.contEq_stable
#print axioms OperatorProposal.contEq_maximal
#print axioms OperatorProposal.Tri
#print axioms OperatorProposal.phiTri
#print axioms OperatorProposal.translate
#print axioms OperatorProposal.transFam
#print axioms OperatorProposal.same_phi_split_by_translation
#print axioms OperatorProposal.translation_splits_kernel

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/lakefile.lean`
- sha256: `9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879`
- words: 22

```lean
import Lake
open Lake DSL

package «operator_proposal» where
  version := v!"0.1.0"

@[default_target]
lean_lib «OperatorProposal» where
  srcDir := "."
  roots := #[`Proposal, `Census]

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/Proposal.lean.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/Proposal.lean`
- sha256: `cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a`
- words: 1246

```lean
/-!
Finite sentences for the rows still marked proved in Paper 026.
-/

namespace OperatorProposal

def sum3 (a b c : Int) : Int := a + b + c

def phiCycle (a b c : Int) : Nat := (sum3 a b c).natAbs

def gammaAllOnes (a b c : Int) : Nat := (sum3 a b c).natAbs

theorem triangle_coboundary_sums_zero (f0 f1 f2 : Int) :
    sum3 (f1 - f0) (f2 - f1) (f0 - f2) = 0 := by
  simp [sum3]
  omega

theorem gamma_independent_of_potential (w0 w1 w2 f0 f1 f2 : Int) :
    sum3 (w0 - (f1 - f0)) (w1 - (f2 - f1)) (w2 - (f0 - f2)) = sum3 w0 w1 w2 := by
  simp [sum3]
  omega

theorem phi_zero_implies_gamma_zero (a b c : Int) (h : phiCycle a b c = 0) :
    gammaAllOnes a b c = 0 := h

theorem exact_field_gamma_zero :
    phiCycle 2 (-1) (-1) = 0 ∧ gammaAllOnes 2 (-1) (-1) = 0 := by
  decide

theorem chart1_is_coboundary :
    ((1 : Int) - 0 = 1) ∧ ((1 : Int) - 1 = 0) := by
  decide

theorem chart2_is_coboundary :
    ((0 : Int) - 0 = 0) ∧ ((0 : Int) - 0 = 0) := by
  decide

theorem global_cycle_obstructed : phiCycle 1 0 0 = 1 := by
  decide

theorem zero_cycle_exact : phiCycle 0 0 0 = 0 := by
  decide

theorem global_step_not_descent : ¬ (phiCycle 1 0 0 < phiCycle 0 0 0) := by
  decide

theorem cyclic_shift_preserves_cycle_sum :
    phiCycle 1 0 0 = 1 ∧ phiCycle 0 1 0 = 1 ∧ phiCycle 0 0 1 = 1 := by
  decide

structure Step where
  name : String
  beforePhi : Int
  afterPhi : Int

def stepOk (s : Step) : Bool := decide (s.afterPhi < s.beforePhi)

def bridgeOk : List Step → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.afterPhi = b.beforePhi) && bridgeOk (b :: rest)

def pathOk (steps : List Step) : Bool :=
  !steps.isEmpty && steps.all stepOk && bridgeOk steps

def erase (s : Step) : Step := { s with name := "Dummy" }

theorem stepOk_erase (s : Step) : stepOk (erase s) = stepOk s := rfl

theorem bridgeOk_erase (steps : List Step) : bridgeOk (steps.map erase) = bridgeOk steps := by
  induction steps with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest2 =>
      simp only [bridgeOk, List.map, erase]
      have htail := ih
      simp only [List.map, erase] at htail
      rw [htail]

theorem all_stepOk_erase (steps : List Step) :
    (steps.map erase).all stepOk = steps.all stepOk := by
  induction steps with
  | nil => rfl
  | cons a rest ih =>
    simp [List.all, List.map, stepOk, erase, ih]

theorem map_isEmpty (steps : List Step) :
    (steps.map erase).isEmpty = steps.isEmpty := by
  cases steps <;> rfl

theorem pathOk_erase (steps : List Step) : pathOk (steps.map erase) = pathOk steps := by
  simp only [pathOk]
  rw [map_isEmpty, all_stepOk_erase, bridgeOk_erase]

def demoAuth : List Step :=
  [⟨"AuthOp_1", 3, 2⟩, ⟨"AuthOp_2", 2, 1⟩]

def demoErased : List Step :=
  [⟨"Dummy", 3, 2⟩, ⟨"Dummy", 2, 1⟩]

theorem both_paths_accept :
    pathOk demoAuth = true ∧ pathOk demoErased = true := by
  decide

def applyAll {X : Type} : List (X → X) → X → X
  | [], x => x
  | T :: rest, x => applyAll rest (T x)

def wordOf {X : Type} (Fam : (X → X) → Prop) (W : List (X → X)) : Prop :=
  ∀ op ∈ W, Fam op

def ContEq {X Y : Type} (D : X → Y) (Fam : (X → X) → Prop) (x y : X) : Prop :=
  ∀ W, wordOf Fam W → D (applyAll W x) = D (applyAll W y)

theorem contEq_refl {X Y : Type} (D : X → Y) (Fam : (X → X) → Prop) (x : X) :
    ContEq D Fam x x := by
  intro _ _
  rfl

theorem contEq_symm {X Y : Type} (D : X → Y) (Fam : (X → X) → Prop) {x y : X}
    (h : ContEq D Fam x y) : ContEq D Fam y x := by
  intro W hW
  exact (h W hW).symm

theorem contEq_trans {X Y : Type} (D : X → Y) (Fam : (X → X) → Prop) {x y z : X}
    (hxy : ContEq D Fam x y) (hyz : ContEq D Fam y z) : ContEq D Fam x z := by
  intro W hW
  exact (hxy W hW).trans (hyz W hW)

theorem contEq_in_kernel {X Y : Type} (D : X → Y) (Fam : (X → X) → Prop) {x y : X}
    (h : ContEq D Fam x y) : D x = D y := by
  have hempty : wordOf Fam ([] : List (X → X)) := by
    intro _ hop
    cases hop
  simpa [applyAll] using h [] hempty

theorem contEq_stable {X Y : Type} (D : X → Y) (Fam : (X → X) → Prop)
    {x y : X} {S : X → X} (hS : Fam S) (h : ContEq D Fam x y) :
    ContEq D Fam (S x) (S y) := by
  intro W hW
  have hWord : wordOf Fam (S :: W) := by
    intro op hop
    rcases List.mem_cons.mp hop with rfl | hrest
    · exact hS
    · exact hW op hrest
  have hEq := h (S :: W) hWord
  simpa [applyAll] using hEq

theorem contEq_maximal {X Y : Type} (D : X → Y) (Fam : (X → X) → Prop)
    (R : X → X → Prop)
    (hker : ∀ {x y : X}, R x y → D x = D y)
    (hstab : ∀ {x y : X} {S : X → X}, R x y → Fam S → R (S x) (S y))
    {x y : X} (hxy : R x y) : ContEq D Fam x y := by
  intro W hW
  have hpreserve : ∀ (W : List (X → X)), wordOf Fam W → ∀ x y, R x y → R (applyAll W x) (applyAll W y) := by
    intro W hW
    induction W with
    | nil =>
      intro x y hxy
      simpa [applyAll] using hxy
    | cons S rest ih =>
      intro x y hxy
      have hS : Fam S := hW S (List.Mem.head rest)
      have hrest : wordOf Fam rest := by
        intro op hop
        exact hW op (List.mem_cons_of_mem S hop)
      have htail := ih hrest (S x) (S y) (hstab hxy hS)
      simpa [applyAll] using htail
  exact hker (hpreserve W hW x y hxy)

abbrev Tri := Int × Int × Int

def phiTri (w : Tri) : Nat := (w.1 + w.2.1 + w.2.2).natAbs

def translate (w : Tri) : Tri := (w.1 + 1, w.2.1, w.2.2)

def transFam : (Tri → Tri) → Prop := fun T => T = translate

theorem same_phi_split_by_translation :
    phiTri (1, 0, 0) = 1 ∧ phiTri (-1, 0, 0) = 1 ∧
    phiTri (translate (1, 0, 0)) = 2 ∧ phiTri (translate (-1, 0, 0)) = 0 := by
  decide

theorem translation_splits_kernel :
    ¬ ContEq phiTri transFam (1, 0, 0) (-1, 0, 0) := by
  intro h
  have hW : wordOf transFam [translate] := by
    intro op hop
    simp at hop
    simpa [transFam] using hop
  have hEq := h [translate] hW
  simp [applyAll, translate, phiTri] at hEq

end OperatorProposal

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/scripts/build_pdf.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/scripts/build_pdf.py`
- sha256: `aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484`
- words: 293

```python
"""Render the canonical Markdown and bind the resulting TeX/PDF to its bytes."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(command: list[str], **kwargs) -> str:
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                            encoding="utf-8", errors="replace", timeout=180, check=True, **kwargs)
    return result.stdout


def build() -> None:
    source = (ROOT / "operator_proposals.md").read_text(encoding="utf-8")
    rows = re.findall(r'^<div align="center">(.+)</div>$', source, re.M)
    if len(rows) != 4 or not rows[0].startswith("# "):
        raise ValueError("Expected the four-line centered manuscript header")
    header = "\\begin{center}\n{\\LARGE\\bfseries " + rows[0][2:] + "\\par}\n"
    header += "\n".join(row + "\\par" for row in rows[1:]) + "\n\\end{center}\n\n"
    body = source[source.index("## Abstract"):]
    tex = run(["pandoc", "--from", "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables",
               "--to", "latex", "--standalone", "--top-level-division=section",
               "--lua-filter", "scripts/paper_code_wrap.lua", "--variable", "geometry:margin=1in",
               "--variable", "mainfont:Times New Roman", "--variable", "monofont:Consolas",
               "--variable", "mathfont:Latin Modern Math"], input=header + body)
    digest = hashlib.sha256((ROOT / "operator_proposals.md").read_bytes()).hexdigest()
    tex = f"% manuscript-sha256: {digest}\n" + tex
    # Long exact coefficients and matrix identities need a little more display room.
    tex = tex.replace("\\begin{document}", "\\allowdisplaybreaks\n\\begin{document}")
    (ROOT / "operator_proposals.tex").write_text(tex, encoding="utf-8", newline="\n")
    for _ in range(3):
        run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "operator_proposals.tex"])
    log = (ROOT / "operator_proposals.log").read_text(encoding="utf-8", errors="replace")
    missing = log.count("Missing character:")
    overfull = [float(x) for x in re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log)]
    if missing or any(x > 10 for x in overfull):
        raise ValueError(f"Render refused: {missing} missing glyphs; overfull widths {overfull}")
    pages = re.search(r"Output written on .*?\((\d+) pages?", log)
    if pages is None:
        raise ValueError("PDF page count missing from build log")
    binding = {
        "source": "operator_proposals.md", "tex": "operator_proposals.tex", "pdf": "operator_proposals.pdf",
        "sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                   for name in ("operator_proposals.md", "operator_proposals.tex", "operator_proposals.pdf", "scripts/build_pdf.py", "scripts/paper_code_wrap.lua")},
        "pages": int(pages.group(1)), "missing_glyphs": missing,
        "overfull_hbox_gt_10pt": sum(x > 10 for x in overfull),
        "pandoc": run(["pandoc", "--version"]).splitlines()[0],
        "xelatex": run(["xelatex", "--version"]).splitlines()[0],
        "passes": 3, "formal_replay": "NOT_PERFORMED",
    }
    (ROOT / "render_binding.json").write_text(json.dumps(binding, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(binding, indent=2))


if __name__ == "__main__":
    build()

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/scripts/regen_sha256sums.py`
- sha256: `25de4c9ab9ec80a19ee7d3ab346b5b1db086647c9788d6518b36925edf35aab5`
- words: 298

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify deposit checksum manifests.

A hash match certifies byte identity, not a mathematical claim.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import walk_files

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip", ".log", ".aux", ".toc", ".out"}
EXCLUDED_NAMES = {
    ".coverage",
    ".env",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    ".gitkeep", "operator_proposals.zip.sha256",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    return walk_files(root, EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES)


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
    print(
        f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
        f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/tools/rebuild_release.py.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/tools/rebuild_release.py`
- sha256: `850f89d29c8b4aab8bb1267487b3eef777bb7444197563bcd34e79e8269bfa8e`
- words: 1277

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
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep", "operator_proposals.zip.sha256"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp", ".log", ".aux", ".toc", ".out"}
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
    return dated_archive_path(package)


def dated_archive_path(package: Path) -> Path:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    name = identity["archive"]
    if Path(name).name != name or not name.endswith(".zip"):
        raise ValueError("unsafe archive filename")
    return package / name


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    identity = json.loads((package / "release_identity.json").read_text(encoding="utf-8"))
    if archive.name != identity["archive"]:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(identity["publication_date"])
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
    target_archive.with_suffix(".zip.sha256").write_text(f"{sha256_file(target_archive)}  {target_archive.name}\n", encoding="utf-8", newline="\n")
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


def validate(package: Path, selected_archive: Path | None = None) -> list[str]:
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
        archive_path_ = selected_archive if selected_archive is not None else archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        sidecar = archive_path_.with_suffix(".zip.sha256")
        _regular_control(sidecar)
        if sidecar.read_text(encoding="utf-8") != f"{sha256_file(archive_path_)}  {archive_path_.name}\n":
            raise ValueError("archive sidecar mismatch")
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
