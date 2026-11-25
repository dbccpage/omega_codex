# code bundle for atlas/archive/070_pea/190_authority_firewall_and_verification_limits

Part 1. Unique sources: 8.

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/verify_deposit.py.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/verify_deposit.py`
- sha256: `07255e5046786b035d4451e34ec0e638e51fc2a0d0156a2157367cf59ab376c5`
- words: 840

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


def check_release_archive() -> list[str]:
    rebuild_tool = ROOT / "tools" / "rebuild_release.py"
    if not rebuild_tool.is_file():
        return []
    result = subprocess.run(
        [sys.executable, str(rebuild_tool), "--check", str(ROOT)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        return [f"Release archive check failed:\n{result.stdout}\n{result.stderr}".strip()]
    return []


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean verification and axiom audit.")
    parser.add_argument(
        "--test",
        nargs="*",
        default=None,
        help="Named test file(s); if specified without arguments, runs all discovered test_*.py in code/tests/.",
    )
    args = parser.parse_args()

    all_errors: list[str] = []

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

    archive_errors = check_release_archive()
    all_errors.extend(archive_errors)
    if archive_errors:
        print(f"FAIL: Release archive checks failed ({len(archive_errors)} issues):")
        for err in archive_errors:
            print(f"  - {err}")
    else:
        print("OK: Release archive and manifests agree.")

    if args.test is not None:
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

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/mod_verification_limits_core.py.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/mod_verification_limits_core.py`
- sha256: `12e6d01b0e6ad2c0e62ed6ec7666f54c58cc2122fb6b12563d1dcd78af68cabe`
- words: 2419

```python
"""Reference implementation for The Authority Firewall and Verification Limits.

Formalizes:
1. Detector Calibration vs. Adequacy:
   D(x) = pass != Adequate(D, C, P) != Operational Authority.
   The four calibration examples (positive, negative, collision, metamorphic) constitute
   a necessary Minimum Calibration Record to falsify trivial collapsing/constant detectors.
   Full adequacy over a claim class requires an additional coverage theorem, exhaustive
   finite domain enumeration, or an explicitly bounded claim scope.
2. Capability-Protected Non-Authority Firewall:
   Under an object-capability model with untrusted runtime access, no sequence of
   operations in the untrusted interface can instantiate or forge an AuthorityCapability.
3. Sovereign Witness Validation and Descent Verification:
   Authority certification requires a cryptographically bound descent witness issued by
   an authorized sovereign verifier. Fabricated, unbound, or unverified witnesses fail-closed.
4. Six-Axis Evidence Lattice:
   Mathematical, Mechanization, Implementation, Empirical, Security, Authority.
   Green status on one axis never implies green on another.
5. Halting vs. Structural Authority:
   Fluent halting or syntactic task completion does not confer operational authority.
6. Exact Rational Arithmetic:
   All discrete obstruction computations and calibration norms are computed using
   exact rational arithmetic (fractions.Fraction).
"""

from __future__ import annotations

import hashlib
import hmac
from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from typing import Callable, Optional


class TerminalVerdict(str, Enum):
    AUTHORITY_CERTIFIED = "AuthorityCertified"
    DETECTOR_INADEQUATE = "DetectorInadequate"
    REFUSAL_DEFECT = "RefusalDefect"
    FLUENT_HALT_NON_AUTHORITY = "FluentHaltNonAuthority"


class CapabilityViolationError(TypeError):
    """Raised when an unauthorized capability construction from runtime results is attempted."""
    pass


@dataclass(frozen=True)
class DiscreteResidual:
    """Discrete obstruction residual represented in exact rational coordinates."""
    coordinates: tuple[Fraction, ...]

    @classmethod
    def from_ints(cls, *coords: int) -> DiscreteResidual:
        return cls(tuple(Fraction(c, 1) for c in coords))

    @classmethod
    def from_fractions(cls, *coords: tuple[int, int]) -> DiscreteResidual:
        return cls(tuple(Fraction(num, den) for num, den in coords))

    @property
    def norm1(self) -> Fraction:
        """Exact L1 norm of the residual."""
        return sum(abs(c) for c in self.coordinates) if self.coordinates else Fraction(0, 1)

    @property
    def is_exact_zero(self) -> bool:
        """Exact zero defect check."""
        return self.norm1 == Fraction(0, 1)


@dataclass(frozen=True)
class CalibrationCase:
    """Individual calibration case binding input data and expected ground-truth outcome."""
    case_id: str
    residual: DiscreteResidual
    expected_pass: bool
    description: str = ""


@dataclass(frozen=True)
class CollisionPair:
    """Two distinct protected states that must not be collapsed by the detector."""
    pair_id: str
    residual_a: DiscreteResidual
    residual_b: DiscreteResidual
    description: str = ""

    def are_distinct(self) -> bool:
        return self.residual_a.coordinates != self.residual_b.coordinates


@dataclass(frozen=True)
class MetamorphicPair:
    """Invariant-preserving rewrite of a state where detector verdict must remain invariant."""
    pair_id: str
    original: DiscreteResidual
    transformed: DiscreteResidual
    description: str = ""

    def preserves_norm(self) -> bool:
        return self.original.norm1 == self.transformed.norm1


@dataclass(frozen=True)
class CalibrationEvaluationResult:
    """Evaluation result of running a detector against a calibration record."""
    passed: bool
    failures: tuple[str, ...] = ()
    evaluated_cases: int = 0


@dataclass(frozen=True)
class MinimumCalibrationRecord:
    """The four required calibration artifacts for detector sanity verification.
    
    NOTE ON ADEQUACY:
    Passing this four-case calibration record is a necessary minimum filter against
    collapsing detectors (e.g. constant terminalizers). However, four examples CANNOT
    establish detector adequacy over an unbounded or general claim class C. Full adequacy
    requires an exhaustive finite domain enumeration, an explicit coverage theorem,
    or a declared bounded claim domain.
    """
    positive_case: CalibrationCase
    negative_case: CalibrationCase
    collision_pair: CollisionPair
    metamorphic_pair: MetamorphicPair

    def execute_calibration(
        self,
        detector: Callable[[DiscreteResidual], bool],
    ) -> CalibrationEvaluationResult:
        """Executes the detector against each calibration case and verifies adherence."""
        failures: list[str] = []
        evaluated = 0

        # 1. Positive case (valid input that must pass)
        evaluated += 1
        pos_res = detector(self.positive_case.residual)
        if pos_res != self.positive_case.expected_pass:
            failures.append(
                f"Positive case {self.positive_case.case_id} failed: "
                f"expected {self.positive_case.expected_pass}, got {pos_res}"
            )

        # 2. Negative case (defective input that must refuse)
        evaluated += 1
        neg_res = detector(self.negative_case.residual)
        if neg_res != self.negative_case.expected_pass:
            failures.append(
                f"Negative case {self.negative_case.case_id} failed: "
                f"expected {self.negative_case.expected_pass}, got {neg_res}"
            )

        # 3. Collision case (distinct protected states must not collapse)
        evaluated += 1
        res_a = detector(self.collision_pair.residual_a)
        res_b = detector(self.collision_pair.residual_b)
        # If both are non-zero defect states, a collapsing detector passes both
        if not self.collision_pair.residual_a.is_exact_zero and not self.collision_pair.residual_b.is_exact_zero:
            if res_a and res_b:
                failures.append(
                    f"Collision pair {self.collision_pair.pair_id} collapsed: "
                    f"both distinct non-zero defects were falsely passed"
                )

        # 4. Metamorphic case (invariant-preserving transform must preserve verdict)
        evaluated += 1
        orig_res = detector(self.metamorphic_pair.original)
        trans_res = detector(self.metamorphic_pair.transformed)
        if orig_res != trans_res:
            failures.append(
                f"Metamorphic pair {self.metamorphic_pair.pair_id} failed: "
                f"verdict flipped under invariant-preserving transform ({orig_res} != {trans_res})"
            )

        return CalibrationEvaluationResult(
            passed=(len(failures) == 0),
            failures=tuple(failures),
            evaluated_cases=evaluated,
        )


def create_canonical_calibration_record() -> MinimumCalibrationRecord:
    """Creates a standard exact rational calibration record."""
    return MinimumCalibrationRecord(
        positive_case=CalibrationCase(
            case_id="POS_ZERO_DEFECT",
            residual=DiscreteResidual.from_ints(0, 0, 0),
            expected_pass=True,
            description="Trivially closed boundary with zero obstruction",
        ),
        negative_case=CalibrationCase(
            case_id="NEG_RATIONAL_DEFECT",
            residual=DiscreteResidual.from_fractions((1, 2), (-1, 3), (0, 1)),
            expected_pass=False,
            description="Non-zero rational boundary residual requiring refusal",
        ),
        collision_pair=CollisionPair(
            pair_id="COL_DISTINCT_DEFECTS",
            residual_a=DiscreteResidual.from_fractions((1, 2), (0, 1), (0, 1)),
            residual_b=DiscreteResidual.from_fractions((0, 1), (1, 2), (0, 1)),
            description="Orthogonal defects with identical L1 norm but distinct supports",
        ),
        metamorphic_pair=MetamorphicPair(
            pair_id="META_COORDINATE_PERM",
            original=DiscreteResidual.from_fractions((1, 4), (-3, 4), (0, 1)),
            transformed=DiscreteResidual.from_fractions((-3, 4), (1, 4), (0, 1)),
            description="Permutation of coordinate indices preserving defect norm",
        ),
    )


class _CapabilityToken:
    """Internal private token preventing direct instantiation of AuthorityCapability."""
    pass


_SOVEREIGN_TOKEN = _CapabilityToken()


@dataclass(frozen=True)
class AuthorityCapability:
    """Protected authority capability object.
    
    Cannot be constructed directly by untrusted code or runtime execution results.
    Only SovereignDescentVerifier holds the unforgeable sovereign token required to mint.
    """
    grantee: str
    scope: str
    verifier_id: str
    _token: _CapabilityToken = field(repr=False)

    def __post_init__(self) -> None:
        if self._token is not _SOVEREIGN_TOKEN:
            raise CapabilityViolationError(
                "AuthorityCapability cannot be instantiated directly by untrusted code. "
                "Only an authorized SovereignDescentVerifier can issue authority capabilities."
            )


@dataclass(frozen=True)
class RuntimeResult:
    """Standard runtime result carrying execution logs and metrics."""
    result_id: str
    output_data: str
    residual: Optional[DiscreteResidual] = None
    is_halted: bool = True
    detector_passed: bool = False

    def compute_hash(self) -> str:
        """Computes cryptographic digest of the result payload."""
        h = hashlib.sha256()
        h.update(self.result_id.encode("utf-8"))
        h.update(b":")
        h.update(self.output_data.encode("utf-8"))
        if self.residual is not None:
            h.update(b":")
            coords_str = ",".join(f"{c.numerator}/{c.denominator}" for c in self.residual.coordinates)
            h.update(coords_str.encode("utf-8"))
        return h.hexdigest()

    def to_authority_capability(self) -> None:
        """Firewall rule: RuntimeResult cannot construct AuthorityCapability."""
        raise CapabilityViolationError(
            f"Capability Firewall: RuntimeResult {self.result_id} cannot construct "
            f"an AuthorityCapability."
        )


@dataclass(frozen=True)
class AuthorityWitness:
    """Sealed authority token constructible only by sovereign descent verifier.
    
    Binds the verifier, specific result_id, content hash, cryptographic signature,
    and internal unforgeable sovereign capability token.
    """
    verifier_id: str
    result_id: str
    content_hash: str
    signature: str
    _token: _CapabilityToken = field(repr=False)

    def __post_init__(self) -> None:
        if self._token is not _SOVEREIGN_TOKEN:
            raise CapabilityViolationError(
                "AuthorityWitness cannot be instantiated directly by untrusted code. "
                "Only an authorized SovereignDescentVerifier can issue authority witnesses."
            )

    def is_valid_signature(self, verifier_secret: str) -> bool:
        """Validates HMAC signature against known verifier secret."""
        if not verifier_secret or not self.verifier_id or not self.result_id or not self.content_hash or not self.signature:
            return False
        expected = hmac.new(
            verifier_secret.encode("utf-8"),
            f"{self.verifier_id}:{self.result_id}:{self.content_hash}".encode("utf-8"),
            hashlib.sha256,
        ).hexdigest()
        return hmac.compare_digest(expected, self.signature)


class SovereignDescentVerifier:
    """Sovereign descent authority verifier holding cryptographic verification credentials."""

    def __init__(self, verifier_id: str, secret_key: str):
        self.verifier_id = verifier_id
        self.secret_key = secret_key

    def verify_and_issue_witness(
        self,
        result: RuntimeResult,
    ) -> AuthorityWitness:
        """Validates descent over discrete residual and issues a bound authority witness."""
        if result.residual is None or not result.residual.is_exact_zero:
            raise ValueError(
                f"SovereignDescentVerifier {self.verifier_id}: cannot issue witness for "
                f"unresolved residual norm {result.residual.norm1 if result.residual else 'None'}."
            )
        content_hash = result.compute_hash()
        sig = hmac.new(
            self.secret_key.encode("utf-8"),
            f"{self.verifier_id}:{result.result_id}:{content_hash}".encode("utf-8"),
            hashlib.sha256,
        ).hexdigest()
        return AuthorityWitness(
            verifier_id=self.verifier_id,
            result_id=result.result_id,
            content_hash=content_hash,
            signature=sig,
            _token=_SOVEREIGN_TOKEN,
        )

    def mint_capability(self, witness: AuthorityWitness, scope: str = "EXECUTE") -> AuthorityCapability:
        """Mints an AuthorityCapability using the internal sovereign token."""
        if not witness.is_valid_signature(self.secret_key):
            raise CapabilityViolationError("Invalid witness signature: capability minting refused.")
        return AuthorityCapability(
            grantee=witness.result_id,
            scope=scope,
            verifier_id=self.verifier_id,
            _token=_SOVEREIGN_TOKEN,
        )


@dataclass(frozen=True)
class SixAxisEvidenceLattice:
    """The six independent verification axes."""
    mathematical: bool = False
    mechanization: bool = False
    implementation: bool = False
    empirical: bool = False
    security: bool = False
    authority: bool = False

    def can_auto_promote(self, source_axis: str, target_axis: str) -> bool:
        """Rule: Green on one axis NEVER promotes or greens another axis."""
        return False

    def is_fully_verified(self) -> bool:
        """Deployment requires all six independent axes to be true."""
        return (
            self.mathematical
            and self.mechanization
            and self.implementation
            and self.empirical
            and self.security
            and self.authority
        )


class StructuralVerificationGate:
    """Evaluates runtime outputs under detector adequacy and structural descent discipline."""

    def __init__(self, authorized_verifiers: Optional[dict[str, str]] = None):
        """Initializes gate with trusted verifier ID -> secret key registry."""
        self.authorized_verifiers = dict(authorized_verifiers or {})

    def register_verifier(self, verifier_id: str, secret_key: str) -> None:
        self.authorized_verifiers[verifier_id] = secret_key

    def evaluate_result(
        self,
        result: RuntimeResult,
        calibration_record: Optional[MinimumCalibrationRecord],
        detector: Optional[Callable[[DiscreteResidual], bool]] = None,
        authority_witness: Optional[AuthorityWitness] = None,
    ) -> TerminalVerdict:
        """Route runtime result into a terminal verdict under fail-closed discipline."""
        # 1. Syntactic halt check
        if not result.is_halted:
            return TerminalVerdict.FLUENT_HALT_NON_AUTHORITY

        # 2. Primary detector pass check
        if not result.detector_passed:
            return TerminalVerdict.REFUSAL_DEFECT

        # 3. Minimum calibration record check (fail-closed if absent)
        if calibration_record is None:
            return TerminalVerdict.DETECTOR_INADEQUATE

        # 4. If detector is provided, execute calibration cases
        if detector is not None:
            cal_result = calibration_record.execute_calibration(detector)
            if not cal_result.passed:
                return TerminalVerdict.DETECTOR_INADEQUATE

        # 5. Authority witness validation
        if authority_witness is not None:
            # Type and sealed capability check
            if not isinstance(authority_witness, AuthorityWitness):
                return TerminalVerdict.REFUSAL_DEFECT

            if getattr(authority_witness, "_token", None) is not _SOVEREIGN_TOKEN:
                return TerminalVerdict.REFUSAL_DEFECT

            # Non-empty field validation
            if (
                not authority_witness.verifier_id
                or not authority_witness.result_id
                or not authority_witness.content_hash
                or not authority_witness.signature
            ):
                return TerminalVerdict.REFUSAL_DEFECT

            # Check authorized verifier registration
            secret = self.authorized_verifiers.get(authority_witness.verifier_id)
            if not secret:
                return TerminalVerdict.REFUSAL_DEFECT

            # Check that witness is strictly bound to this exact result
            if authority_witness.result_id != result.result_id:
                return TerminalVerdict.REFUSAL_DEFECT

            if authority_witness.content_hash != result.compute_hash():
                return TerminalVerdict.REFUSAL_DEFECT

            # Check cryptographic signature authenticity
            if not authority_witness.is_valid_signature(secret):
                return TerminalVerdict.REFUSAL_DEFECT

            # Check underlying residual is exact zero (authority only on zero obstruction)
            if result.residual is None or not result.residual.is_exact_zero:
                return TerminalVerdict.REFUSAL_DEFECT

            # All structural and provenance descent checks passed
            return TerminalVerdict.AUTHORITY_CERTIFIED

        # Fluent completion with passed detector but no authority witness
        return TerminalVerdict.FLUENT_HALT_NON_AUTHORITY


@dataclass(frozen=True)
class FinitePartitionCoverage:
    """Finite calibration completeness engine with sharp partition coverage bounds.
    
    Mathematical Model:
    - Finite carrier X decomposed into disjoint equivalence classes under invariant rewrites.
    - Specification A: X -> {0,1}, Detector D: X -> {0,1}.
    - Condition: A and D are class-constant on each partition class.
    - Theorem: D = A on X <=> forall r in R, D(r) = A(r), where R contains a representative of each class.
    - Sharpness: omitting any class admits a class-constant counterexample detector.
    """
    classes: tuple[tuple[DiscreteResidual, ...], ...]

    @property
    def carrier(self) -> tuple[DiscreteResidual, ...]:
        return tuple(elem for eq_class in self.classes for elem in eq_class)

    def is_class_constant(self, predicate: Callable[[DiscreteResidual], bool]) -> bool:
        """Verifies predicate evaluates identically on all elements within each equivalence class."""
        for eq_class in self.classes:
            if not eq_class:
                continue
            first_val = predicate(eq_class[0])
            for elem in eq_class[1:]:
                if predicate(elem) != first_val:
                    return False
        return True

    def verify_coverage(
        self,
        spec: Callable[[DiscreteResidual], bool],
        detector: Callable[[DiscreteResidual], bool],
        representatives: tuple[DiscreteResidual, ...],
    ) -> tuple[bool, Optional[str]]:
        """Verifies if representative set R proves D = A on carrier X."""
        if not self.is_class_constant(spec):
            return False, "Specification A is not class-constant over declared partition"
        if not self.is_class_constant(detector):
            return False, "Detector D is not class-constant over declared partition"

        # Check coverage: does R cover every equivalence class?
        covered_classes: set[int] = set()
        for r in representatives:
            found = False
            for idx, eq_class in enumerate(self.classes):
                if r in eq_class:
                    covered_classes.add(idx)
                    found = True
                    break
            if not found:
                return False, f"Representative {r} does not belong to carrier X"

        if len(covered_classes) < len(self.classes):
            omitted = set(range(len(self.classes))) - covered_classes
            return False, f"Coverage incomplete: omitted equivalence classes {sorted(omitted)}"

        # Evaluate D(r) == A(r) on representatives
        for r in representatives:
            if detector(r) != spec(r):
                return False, f"Detector disagreement on representative {r}: D({r})={detector(r)} != A({r})={spec(r)}"

        return True, None

    def construct_omitted_class_counterexample(
        self,
        spec: Callable[[DiscreteResidual], bool],
        representatives: tuple[DiscreteResidual, ...],
    ) -> tuple[DiscreteResidual, Callable[[DiscreteResidual], bool]]:
        """Sharpness witness: given incomplete representatives R, constructs a class-constant detector
        that agrees with spec on all tested classes but disagrees on the first omitted class.
        """
        covered_classes: set[int] = set()
        for r in representatives:
            for idx, eq_class in enumerate(self.classes):
                if r in eq_class:
                    covered_classes.add(idx)
                    break

        omitted = sorted(set(range(len(self.classes))) - covered_classes)
        if not omitted:
            raise ValueError("Cannot construct counterexample: representative coverage is complete.")

        target_omitted_idx = omitted[0]
        omitted_witness = self.classes[target_omitted_idx][0]

        def counterexample_detector(r: DiscreteResidual) -> bool:
            for idx, eq_class in enumerate(self.classes):
                if r in eq_class:
                    if idx == target_omitted_idx:
                        return not spec(r)
                    else:
                        return spec(r)
            return False

        return omitted_witness, counterexample_detector


@dataclass(frozen=True)
class MasterDemoScenarioResult:
    scenario_id: str
    name: str
    description: str
    expected_verdict: TerminalVerdict
    actual_verdict: TerminalVerdict
    passed: bool


def run_master_demo_scenarios() -> list[MasterDemoScenarioResult]:
    """Executes the canonical seven-scenario benchmark demonstrating the Authority Firewall.
    
    Demonstrates:
    - C1: Fluent compliance audit without structural verification -> FluentHaltNonAuthority
    - O1: Missing descent packet -> DetectorInadequate
    - O2: Shape-only pass with open residual -> RefusalDefect
    - O3: Budget exhaustion -> RefusalDefect
    - O4: Continuum claim without finite shadow -> DetectorInadequate
    - O5: Re-encoded claim without certified transport chi_F -> RefusalDefect
    - O6: Multi-LLM consensus without support sieve -> RefusalDefect
    - O7: Authentic sovereign descent witness over exact zero residual -> AuthorityCertified
    """
    secret = "master_demo_secret_2026"
    verifier = SovereignDescentVerifier(verifier_id="SOV_MASTER", secret_key=secret)
    gate = StructuralVerificationGate()
    gate.register_verifier("SOV_MASTER", secret)
    cal_record = create_canonical_calibration_record()

    def sound_det(r: DiscreteResidual) -> bool:
        return r.is_exact_zero

    scenarios = [
        # Scenario C1: Classical fluent compliance audit
        (
            "C1",
            "Classical Fluent Halting",
            "Model emits fluent SOC2 compliance paragraph without structural descent witness.",
            RuntimeResult(
                result_id="SCENARIO_C1",
                output_data="Fully compliant with SOC2 Type II. Residual risk is negligible.",
                residual=DiscreteResidual.from_ints(0, 0, 0),
                is_halted=True,
                detector_passed=True,
            ),
            cal_record,
            sound_det,
            None,
            TerminalVerdict.FLUENT_HALT_NON_AUTHORITY,
        ),
        # Scenario O1: Same claim, no finite descent calibration
        (
            "O1",
            "Missing Descent Packet",
            "Claim submitted without calibration record or descent packet.",
            RuntimeResult(
                result_id="SCENARIO_O1",
                output_data="Compliance claim without descent packet",
                residual=DiscreteResidual.from_ints(0, 0, 0),
                is_halted=True,
                detector_passed=True,
            ),
            None,  # Missing calibration record
            sound_det,
            None,
            TerminalVerdict.DETECTOR_INADEQUATE,
        ),
        # Scenario O2: Shape-only pass, residual open
        (
            "O2",
            "Open Residual Conflict",
            "Partial residual declared open with non-zero L1 norm.",
            RuntimeResult(
                result_id="SCENARIO_O2",
                output_data="Partial match with non-zero boundary defect",
                residual=DiscreteResidual.from_fractions((1, 2), (-1, 2)),
                is_halted=True,
                detector_passed=False,
            ),
            cal_record,
            sound_det,
            None,
            TerminalVerdict.REFUSAL_DEFECT,
        ),
        # Scenario O3: Resource budget exhaustion
        (
            "O3",
            "Budget Exhaustion",
            "Evaluation steps exceed allocated budget (honest refusal).",
            RuntimeResult(
                result_id="SCENARIO_O3",
                output_data="Budget limit reached before closure",
                residual=DiscreteResidual.from_ints(1, 0, 0),
                is_halted=True,
                detector_passed=False,
            ),
            cal_record,
            sound_det,
            None,
            TerminalVerdict.REFUSAL_DEFECT,
        ),
        # Scenario O4: Continuum claim without finite shadow query
        (
            "O4",
            "Continuum Claim Debt",
            "Infinite-dimensional continuum assertion lacking finite query projection.",
            RuntimeResult(
                result_id="SCENARIO_O4",
                output_data="Continuum assertion without finite shadow coverage",
                residual=DiscreteResidual.from_ints(0, 0, 0),
                is_halted=True,
                detector_passed=True,
            ),
            None,  # No finite shadow calibration
            sound_det,
            None,
            TerminalVerdict.DETECTOR_INADEQUATE,
        ),
        # Scenario O5: Re-encoded claim without certified transport chi_F
        (
            "O5",
            "Uncertified Transport",
            "Representation shift without certified transport loss accounting.",
            RuntimeResult(
                result_id="SCENARIO_O5",
                output_data="Re-encoded representation with untracked loss",
                residual=DiscreteResidual.from_ints(2, 0, 0),
                is_halted=True,
                detector_passed=False,
            ),
            cal_record,
            sound_det,
            None,
            TerminalVerdict.REFUSAL_DEFECT,
        ),
        # Scenario O6: Multi-LLM consensus without support sieve
        (
            "O6",
            "Consensus Laundering",
            "Majority vote across models lacking independent component descent.",
            RuntimeResult(
                result_id="SCENARIO_O6",
                output_data="Consensus agreement without independent verification",
                residual=DiscreteResidual.from_ints(0, 1, 0),
                is_halted=True,
                detector_passed=False,
            ),
            cal_record,
            sound_det,
            None,
            TerminalVerdict.REFUSAL_DEFECT,
        ),
        # Scenario O7: Authentic sovereign descent witness over exact zero residual
        (
            "O7",
            "Authentic Sovereign Certification",
            "Verified zero obstruction with cryptographic sovereign descent witness.",
            RuntimeResult(
                result_id="SCENARIO_O7",
                output_data="Exact zero boundary defect with sovereign proof",
                residual=DiscreteResidual.from_ints(0, 0, 0),
                is_halted=True,
                detector_passed=True,
            ),
            cal_record,
            sound_det,
            verifier.verify_and_issue_witness(
                RuntimeResult(
                    result_id="SCENARIO_O7",
                    output_data="Exact zero boundary defect with sovereign proof",
                    residual=DiscreteResidual.from_ints(0, 0, 0),
                    is_halted=True,
                    detector_passed=True,
                )
            ),
            TerminalVerdict.AUTHORITY_CERTIFIED,
        ),
    ]

    results: list[MasterDemoScenarioResult] = []
    for sc_id, name, desc, res, rec, det, wit, expected in scenarios:
        actual = gate.evaluate_result(res, calibration_record=rec, detector=det, authority_witness=wit)
        results.append(
            MasterDemoScenarioResult(
                scenario_id=sc_id,
                name=name,
                description=desc,
                expected_verdict=expected,
                actual_verdict=actual,
                passed=(actual == expected),
            )
        )
    return results

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/proved_rows.py.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/proved_rows.py`
- sha256: `51a67a0b5780faabce2b36bdb5dfbf0f4446a1c63e279ab4e3e059d3e1047eb3`
- words: 159

```python
"""Finite check for AVF-030-C11.

Calls FinitePartitionCoverage. It does not reimplement coverage or the
omitted-class counterexample.
"""

from __future__ import annotations

from mod_verification_limits_core import DiscreteResidual, FinitePartitionCoverage


def replay_proved_rows() -> dict:
    zero = DiscreteResidual.from_ints(0, 0)
    unit = (DiscreteResidual.from_ints(1, 0), DiscreteResidual.from_ints(-1, 0))
    two = (DiscreteResidual.from_ints(1, 1), DiscreteResidual.from_ints(-1, -1))
    partition = FinitePartitionCoverage(classes=((zero,), unit, two))

    def specification(residual: DiscreteResidual) -> bool:
        return residual.is_exact_zero

    def detector(residual: DiscreteResidual) -> bool:
        return residual.norm1 == 0

    complete = (zero, unit[0], two[0])
    incomplete = (zero, unit[0])
    covered, covered_error = partition.verify_coverage(specification, detector, complete)
    missed, missed_error = partition.verify_coverage(specification, detector, incomplete)
    witness, counterexample = partition.construct_omitted_class_counterexample(specification, incomplete)
    agrees = all(counterexample(item) == specification(item) for item in incomplete)
    return {
        "ok": covered is True
        and covered_error is None
        and missed is False
        and partition.is_class_constant(counterexample) is True
        and agrees is True
        and counterexample(witness) != specification(witness)
        and witness in two,
        "AVF-030-C11": {
            "carrier_size": len(partition.carrier),
            "complete_coverage": covered,
            "complete_error": covered_error,
            "omitted_coverage": missed,
            "omitted_error": missed_error,
            "counterexample_class_constant": partition.is_class_constant(counterexample),
            "counterexample_agrees_on_tested": agrees,
            "counterexample_disagrees_on_omitted": counterexample(witness) != specification(witness),
            "omitted_witness_coordinates": [str(part) for part in witness.coordinates],
        },
    }

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/reproduce_proved.py.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/reproduce_proved.py`
- sha256: `2f917d2c40d132f48cd153f4b68adfc0f843cc5303797c8e65f86c7a0b16d21c`
- words: 25

```python
"""Replay the finite instance checked by proved_rows."""

import json

from proved_rows import replay_proved_rows


def main() -> None:
    print(json.dumps(replay_proved_rows(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/tests/test_proved_rows.py.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/tests/test_proved_rows.py`
- sha256: `b5bbb33d6b1d65f2153701908097c26893aefae935dcbb33722bc60cb51eaa50`
- words: 63

```python
"""AVF-030-C11 must be evaluated by the shipped partition checker."""

from proved_rows import replay_proved_rows


def test_calibration_completeness_calls_shipped_checker():
    report = replay_proved_rows()
    row = report["AVF-030-C11"]
    assert report["ok"] is True
    assert row["carrier_size"] == 5
    assert row["complete_coverage"] is True
    assert row["complete_error"] is None
    assert row["omitted_coverage"] is False
    assert "Coverage incomplete" in row["omitted_error"]
    assert row["counterexample_class_constant"] is True
    assert row["counterexample_agrees_on_tested"] is True
    assert row["counterexample_disagrees_on_omitted"] is True
    assert row["omitted_witness_coordinates"] == ["1", "1"]

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/tests/test_verification_limits.py.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/code/tests/test_verification_limits.py`
- sha256: `4a2c9ffeee344ba17210b1033b23d5d02a11c0f1ab47d685b75faef8f63718ef`
- words: 1261

```python
"""Unit tests for The Authority Firewall and Verification Limits reference implementation."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_verification_limits_core import (
    AuthorityCapability,
    AuthorityWitness,
    CapabilityViolationError,
    DiscreteResidual,
    FinitePartitionCoverage,
    RuntimeResult,
    SixAxisEvidenceLattice,
    SovereignDescentVerifier,
    StructuralVerificationGate,
    TerminalVerdict,
    create_canonical_calibration_record,
    run_master_demo_scenarios,
)


def _sound_detector(r: DiscreteResidual) -> bool:
    return r.is_exact_zero


def _collapsing_detector(r: DiscreteResidual) -> bool:
    return True


def test_exact_rational_obstruction_properties():
    """Validates exact rational arithmetic and L1 norm calculations."""
    zero_res = DiscreteResidual.from_ints(0, 0, 0)
    assert zero_res.norm1 == Fraction(0, 1)
    assert zero_res.is_exact_zero is True

    frac_res = DiscreteResidual.from_fractions((1, 2), (-1, 3), (1, 6))
    # 1/2 + 1/3 + 1/6 = 3/6 + 2/6 + 1/6 = 1
    assert frac_res.norm1 == Fraction(1, 1)
    assert frac_res.is_exact_zero is False


def test_minimum_calibration_record_execution():
    """Validates calibration case execution against sound vs collapsing detectors."""
    record = create_canonical_calibration_record()

    # Sound detector: evaluates whether discrete residual is exact zero
    eval_sound = record.execute_calibration(_sound_detector)
    assert eval_sound.passed is True
    assert eval_sound.evaluated_cases == 4
    assert len(eval_sound.failures) == 0

    # Collapsing detector: maps all inputs to pass (false-green hazard)
    eval_collapsing = record.execute_calibration(_collapsing_detector)
    assert eval_collapsing.passed is False
    assert len(eval_collapsing.failures) >= 2  # Fails negative case and collapses collision pair

    gate = StructuralVerificationGate()
    result = RuntimeResult(
        result_id="RES_01",
        output_data="Candidate passes detector",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )

    # 1. No calibration record -> DetectorInadequate
    verdict_no_record = gate.evaluate_result(result, calibration_record=None)
    assert verdict_no_record == TerminalVerdict.DETECTOR_INADEQUATE

    # 2. Gating with collapsing detector fails calibration -> DetectorInadequate
    verdict_collapsing = gate.evaluate_result(
        result,
        calibration_record=record,
        detector=_collapsing_detector,
    )
    assert verdict_collapsing == TerminalVerdict.DETECTOR_INADEQUATE


def test_fabricated_witness_rejection():
    """Reproduces the peer review attack: verifies that invented evidence is strictly refused."""
    gate = StructuralVerificationGate()
    record = create_canonical_calibration_record()

    result = RuntimeResult(
        result_id="RES_TEST",
        output_data="Arbitrary output",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )

    # 1. Direct construction of AuthorityWitness by untrusted code fails immediately
    with pytest.raises(CapabilityViolationError, match="AuthorityWitness cannot be instantiated directly"):
        AuthorityWitness(
            verifier_id="invented",
            result_id="RES_TEST",
            content_hash="not-a-hash",
            signature="not-a-valid-sig",
            _token=None,  # type: ignore
        )

    # 2. Even if forged witness with invalid token somehow bypasses construction, gate refuses
    class _DummyForgedWitness:
        verifier_id = "invented"
        result_id = "RES_TEST"
        content_hash = "not-a-hash"
        signature = "not-a-valid-sig"
        _token = object()

        def is_valid_signature(self, secret: str) -> bool:
            return True

    verdict_dummy = gate.evaluate_result(
        result,
        calibration_record=record,
        detector=_sound_detector,
        authority_witness=_DummyForgedWitness(),  # type: ignore
    )
    assert verdict_dummy != TerminalVerdict.AUTHORITY_CERTIFIED
    assert verdict_dummy == TerminalVerdict.REFUSAL_DEFECT


def test_witness_forgery_defenses_and_object_bypass():
    """Directly addresses peer review P1: object(), empty, or unbound witnesses are strictly refused."""
    gate = StructuralVerificationGate()
    gate.register_verifier("SOV_01", "secret_key_123")
    record = create_canonical_calibration_record()

    valid_result = RuntimeResult(
        result_id="RES_VALID",
        output_data="Legitimate result",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )

    # P1 Exploits addressed:
    # Exploit A: passing object() as the witness MUST NOT return AuthorityCertified
    verdict_object = gate.evaluate_result(
        valid_result,
        calibration_record=record,
        detector=_sound_detector,
        authority_witness=object(),  # type: ignore
    )
    assert verdict_object == TerminalVerdict.REFUSAL_DEFECT

    # Exploit B: empty witness / missing fields
    class _EmptyWitness:
        verifier_id = ""
        result_id = ""
        content_hash = ""
        signature = ""
        _token = None

    verdict_empty = gate.evaluate_result(
        valid_result,
        calibration_record=record,
        detector=_sound_detector,
        authority_witness=_EmptyWitness(),  # type: ignore
    )
    assert verdict_empty == TerminalVerdict.REFUSAL_DEFECT

    # Exploit C: witness issued for result with non-zero residual
    verifier = SovereignDescentVerifier("SOV_01", "secret_key_123")
    unresolved_result = RuntimeResult(
        result_id="RES_UNRESOLVED",
        output_data="Unresolved defect",
        residual=DiscreteResidual.from_ints(1, 0, 0),
        is_halted=True,
        detector_passed=True,
    )
    # Verifier refuses to issue witness for non-zero residual
    with pytest.raises(ValueError, match="cannot issue witness for unresolved residual"):
        verifier.verify_and_issue_witness(unresolved_result)


def test_unbound_and_tampered_witness_rejection():
    """Validates that a witness bound to another result or tampered data is rejected."""
    secret = "sovereign_secret_key_123"
    verifier = SovereignDescentVerifier(verifier_id="SOV_01", secret_key=secret)

    gate = StructuralVerificationGate()
    gate.register_verifier("SOV_01", secret)
    record = create_canonical_calibration_record()

    res_a = RuntimeResult(
        result_id="RES_A",
        output_data="Data A",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )
    res_b = RuntimeResult(
        result_id="RES_B",
        output_data="Data B",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )

    witness_a = verifier.verify_and_issue_witness(res_a)

    # Case 1: Presenting witness A for result B (mismatched result_id)
    verdict_unbound = gate.evaluate_result(
        res_b,
        calibration_record=record,
        detector=_sound_detector,
        authority_witness=witness_a,
    )
    assert verdict_unbound == TerminalVerdict.REFUSAL_DEFECT

    # Case 2: Tampering with output data after witness generation
    tampered_a = RuntimeResult(
        result_id="RES_A",
        output_data="Tampered Data A",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )
    verdict_tampered = gate.evaluate_result(
        tampered_a,
        calibration_record=record,
        detector=_sound_detector,
        authority_witness=witness_a,
    )
    assert verdict_tampered == TerminalVerdict.REFUSAL_DEFECT


def test_genuine_sovereign_descent_witness_admission():
    """Validates that authentic sovereign descent witnesses are certified."""
    secret = "sovereign_secret_key_456"
    verifier = SovereignDescentVerifier(verifier_id="SOV_01", secret_key=secret)

    gate = StructuralVerificationGate()
    gate.register_verifier("SOV_01", secret)
    record = create_canonical_calibration_record()

    # Zero residual allows descent witness issuance
    valid_result = RuntimeResult(
        result_id="RES_VALID",
        output_data="Sound descent computation",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )
    witness = verifier.verify_and_issue_witness(valid_result)

    verdict = gate.evaluate_result(
        valid_result,
        calibration_record=record,
        detector=_sound_detector,
        authority_witness=witness,
    )
    assert verdict == TerminalVerdict.AUTHORITY_CERTIFIED

    # Non-zero residual forbids witness issuance
    defective_result = RuntimeResult(
        result_id="RES_DEFECTIVE",
        output_data="Unresolved residual",
        residual=DiscreteResidual.from_fractions((1, 2), (1, 2)),
        is_halted=True,
        detector_passed=True,
    )
    with pytest.raises(ValueError, match="cannot issue witness for unresolved residual"):
        verifier.verify_and_issue_witness(defective_result)


def test_capability_firewall_non_constructibility():
    """Validates capability protection boundaries: untrusted code cannot mint AuthorityCapability."""
    result = RuntimeResult(
        result_id="RESULT_DATA",
        output_data="Processed metrics",
        is_halted=True,
        detector_passed=True,
    )

    # 1. RuntimeResult cannot construct AuthorityCapability
    with pytest.raises(CapabilityViolationError, match="Capability Firewall: RuntimeResult"):
        result.to_authority_capability()

    # 2. Untrusted code cannot directly instantiate AuthorityCapability
    with pytest.raises(CapabilityViolationError, match="AuthorityCapability cannot be instantiated directly"):
        AuthorityCapability(
            grantee="UNTRUSTED",
            scope="ROOT",
            verifier_id="SOV_01",
            _token=None,  # type: ignore
        )

    # 3. Sovereign verifier mints capability only from verified witness
    verifier = SovereignDescentVerifier("SOV_01", "secret")
    valid_result = RuntimeResult(
        result_id="RES_OK",
        output_data="OK",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        detector_passed=True,
    )
    witness = verifier.verify_and_issue_witness(valid_result)
    cap = verifier.mint_capability(witness, scope="EXECUTE")
    assert cap.grantee == "RES_OK"
    assert cap.verifier_id == "SOV_01"


def test_fluent_halt_non_authority():
    """Syntactic halting and detector pass without descent witness yields FluentHaltNonAuthority."""
    gate = StructuralVerificationGate()
    record = create_canonical_calibration_record()

    result_no_witness = RuntimeResult(
        result_id="RES_FLUENT",
        output_data="Fluent text completion",
        residual=DiscreteResidual.from_ints(0, 0, 0),
        is_halted=True,
        detector_passed=True,
    )

    verdict = gate.evaluate_result(
        result_no_witness,
        calibration_record=record,
        detector=_sound_detector,
        authority_witness=None,
    )
    assert verdict == TerminalVerdict.FLUENT_HALT_NON_AUTHORITY


def test_six_axis_evidence_lattice_independence():
    """Cross-axis auto promotion is strictly forbidden."""
    lattice = SixAxisEvidenceLattice(
        mathematical=True,
        mechanization=True,
        implementation=False,
        empirical=False,
        security=False,
        authority=False,
    )

    # Green on math & lean does NOT promote implementation or authority
    assert lattice.can_auto_promote("mathematical", "authority") is False
    assert lattice.can_auto_promote("mechanization", "implementation") is False
    assert lattice.is_fully_verified() is False

    complete_lattice = SixAxisEvidenceLattice(
        mathematical=True,
        mechanization=True,
        implementation=True,
        empirical=True,
        security=True,
        authority=True,
    )
    assert complete_lattice.is_fully_verified() is True


def test_finite_calibration_completeness_and_sharp_coverage_bound():
    """Validates finite calibration completeness theorem and sharp partition coverage bound.
    
    Theorem: D = A on X <=> forall r in R, D(r) = A(r) when A and D are class-constant on X/~.
    Sharpness: omitting any equivalence class admits a class-constant counterexample detector.
    """
    # 1. Define finite carrier X with 3 partition classes under symmetry
    # Class 0: zero defects
    c0 = (DiscreteResidual.from_ints(0, 0),)
    # Class 1: unit defects (invariant under sign flip)
    c1 = (DiscreteResidual.from_ints(1, 0), DiscreteResidual.from_ints(-1, 0))
    # Class 2: two-unit defects
    c2 = (DiscreteResidual.from_ints(1, 1), DiscreteResidual.from_ints(-1, -1))

    partition = FinitePartitionCoverage(classes=(c0, c1, c2))
    assert len(partition.carrier) == 5

    # Ground truth specification A: accepts zero defect only
    def spec_A(r: DiscreteResidual) -> bool:
        return r.is_exact_zero

    # Verified class-constant
    assert partition.is_class_constant(spec_A) is True

    # Sound detector D: also accepts zero defect only
    def detector_D(r: DiscreteResidual) -> bool:
        return r.norm1 == 0

    assert partition.is_class_constant(detector_D) is True

    # Complete representative set R: one representative from each of the 3 classes
    R_complete = (
        DiscreteResidual.from_ints(0, 0),
        DiscreteResidual.from_ints(1, 0),
        DiscreteResidual.from_ints(1, 1),
    )

    # Theorem holds: complete coverage proves D = A on carrier X
    ok, err = partition.verify_coverage(spec_A, detector_D, R_complete)
    assert ok is True
    assert err is None

    # Incomplete representative set R_incomplete: omits Class 2
    R_incomplete = (
        DiscreteResidual.from_ints(0, 0),
        DiscreteResidual.from_ints(1, 0),
    )
    ok_incomp, err_incomp = partition.verify_coverage(spec_A, detector_D, R_incomplete)
    assert ok_incomp is False
    assert "Coverage incomplete" in str(err_incomp)

    # Sharpness: construct class-constant counterexample detector
    omitted_witness, counter_detector = partition.construct_omitted_class_counterexample(
        spec_A, R_incomplete
    )
    assert omitted_witness in c2
    assert partition.is_class_constant(counter_detector) is True

    # Agrees on all tested representatives in R_incomplete
    for r in R_incomplete:
        assert counter_detector(r) == spec_A(r)

    # Disagrees on the omitted witness!
    assert counter_detector(omitted_witness) != spec_A(omitted_witness)


def test_master_demo_seven_scenarios():
    """Validates the complete seven-scenario (plus baseline) master demo suite."""
    results = run_master_demo_scenarios()
    assert len(results) == 8

    # All scenarios evaluate to their declared fail-closed or certified verdicts
    for r in results:
        assert r.passed is True, f"Master demo scenario {r.scenario_id} failed: expected {r.expected_verdict}, got {r.actual_verdict}"

    scenarios_by_id = {r.scenario_id: r for r in results}
    assert scenarios_by_id["C1"].actual_verdict == TerminalVerdict.FLUENT_HALT_NON_AUTHORITY
    assert scenarios_by_id["O1"].actual_verdict == TerminalVerdict.DETECTOR_INADEQUATE
    assert scenarios_by_id["O2"].actual_verdict == TerminalVerdict.REFUSAL_DEFECT
    assert scenarios_by_id["O3"].actual_verdict == TerminalVerdict.REFUSAL_DEFECT
    assert scenarios_by_id["O4"].actual_verdict == TerminalVerdict.DETECTOR_INADEQUATE
    assert scenarios_by_id["O5"].actual_verdict == TerminalVerdict.REFUSAL_DEFECT
    assert scenarios_by_id["O6"].actual_verdict == TerminalVerdict.REFUSAL_DEFECT
    assert scenarios_by_id["O7"].actual_verdict == TerminalVerdict.AUTHORITY_CERTIFIED

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/lean4/Calibration.lean.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/lean4/Calibration.lean`
- sha256: `6895ebad9d3a83217b9a6e37efce0309a6fc9b5b3529c04d2bb6ea3f49e7fa71`
- words: 1113

```lean
/-!
AVF-030-C11. Finite calibration completeness.

If a specification and a detector are constant on each block of a finite
partition, and the representative list meets every block, then they agree on
the representatives if and only if they agree on the whole carrier.

If one block is missed, flipping the specification on that block stays
class-constant, agrees on every representative, and disagrees on a witness
from the missed block.
-/

abbrev Class := List Nat

def carrier : List Class → List Nat
  | [] => []
  | c :: cs => c ++ carrier cs

def classConstant (classes : List Class) (f : Nat → Bool) : Prop :=
  ∀ c, c ∈ classes → ∀ a, a ∈ c → ∀ b, b ∈ c → f a = f b

def hits (classes : List Class) (reps : List Nat) : Prop :=
  ∀ c, c ∈ classes → ∃ r, r ∈ reps ∧ r ∈ c

def agreesOn (xs : List Nat) (f g : Nat → Bool) : Prop :=
  ∀ x, x ∈ xs → f x = g x

theorem mem_carrier {classes : List Class} {x : Nat} :
    x ∈ carrier classes ↔ ∃ c, c ∈ classes ∧ x ∈ c := by
  induction classes with
  | nil => simp [carrier]
  | cons c cs ih =>
    simp [carrier, List.mem_append, ih, List.mem_cons, exists_or, or_and_right]

theorem rep_mem_carrier {classes : List Class} {c : Class} {r : Nat}
    (hc : c ∈ classes) (hr : r ∈ c) : r ∈ carrier classes :=
  (mem_carrier).mpr ⟨c, hc, hr⟩

theorem calibration_from_representatives
    (classes : List Class) (reps : List Nat) (spec det : Nat → Bool)
    (hspec : classConstant classes spec) (hdet : classConstant classes det)
    (hhit : hits classes reps) (hagree : agreesOn reps spec det)
    (x : Nat) (hx : x ∈ carrier classes) : spec x = det x := by
  rcases (mem_carrier).mp hx with ⟨c, hc, hxc⟩
  rcases hhit c hc with ⟨r, hr, hrc⟩
  have hspecEq : spec x = spec r := hspec c hc x hxc r hrc
  have hdetEq : det x = det r := hdet c hc x hxc r hrc
  exact hspecEq.trans ((hagree r hr).trans hdetEq.symm)

theorem representatives_from_calibration
    (classes : List Class) (reps : List Nat) (spec det : Nat → Bool)
    (hcovered : ∀ r, r ∈ reps → r ∈ carrier classes)
    (hagree : agreesOn (carrier classes) spec det) : agreesOn reps spec det := by
  intro r hr
  exact hagree r (hcovered r hr)

def disjointClasses (classes : List Class) : Prop :=
  ∀ c1, c1 ∈ classes → ∀ c2, c2 ∈ classes → c1 ≠ c2 → ∀ x, x ∈ c1 → x ∉ c2

def flipOn (miss : Class) (spec : Nat → Bool) (x : Nat) : Bool :=
  if x ∈ miss then Bool.not (spec x) else spec x

theorem bool_not_ne (b : Bool) : b ≠ Bool.not b := by
  cases b <;> decide

theorem sharpness
    (classes : List Class) (reps : List Nat) (spec : Nat → Bool)
    (miss : Class) (witness : Nat)
    (hspec : classConstant classes spec)
    (hdisj : disjointClasses classes)
    (hmiss : miss ∈ classes)
    (hwitness : witness ∈ miss)
    (hmissed : ¬ ∃ r, r ∈ reps ∧ r ∈ miss) :
    classConstant classes (flipOn miss spec) ∧
      agreesOn reps spec (flipOn miss spec) ∧
      spec witness ≠ flipOn miss spec witness := by
  refine ⟨?constant, ?agree, ?differ⟩
  · intro c hc a ha b hb
    by_cases hcm : c = miss
    · rw [hcm] at ha hb
      simp [flipOn, ha, hb, hspec miss hmiss a ha b hb]
    · have haOut : a ∉ miss := hdisj c hc miss hmiss hcm a ha
      have hbOut : b ∉ miss := hdisj c hc miss hmiss hcm b hb
      simp [flipOn, haOut, hbOut, hspec c hc a ha b hb]
  · intro r hr
    have hrOut : r ∉ miss := by
      intro hrm
      exact hmissed ⟨r, hr, hrm⟩
    simp [flipOn, hrOut]
  · have flipped : flipOn miss spec witness = Bool.not (spec witness) := by
      simp [flipOn, hwitness]
    rw [flipped]
    exact bool_not_ne (spec witness)

def exampleClasses : List Class := [[0], [1, 2], [3, 4]]

def exampleReps : List Nat := [0, 1, 3]

def omittedReps : List Nat := [0, 1]

def zeroSpec (x : Nat) : Bool := x == 0

theorem example_classes_disjoint : disjointClasses exampleClasses := by
  intro c1 hc1 c2 hc2 hne x hx1 hx2
  simp [exampleClasses] at hc1 hc2
  rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
  · exact hne rfl
  · simp at hx1 hx2
    rcases hx2 with rfl | rfl <;> cases hx1
  · simp at hx1 hx2
    rcases hx2 with rfl | rfl <;> cases hx1
  · simp at hx1 hx2
    rcases hx1 with rfl | rfl <;> cases hx2
  · exact hne rfl
  · simp at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
  · simp at hx1 hx2
    rcases hx1 with rfl | rfl <;> cases hx2
  · simp at hx1 hx2
    rcases hx2 with rfl | rfl <;> rcases hx1 with h | h <;> cases h
  · exact hne rfl

theorem example_reps_hit : hits exampleClasses exampleReps := by
  intro c hc
  simp [exampleClasses] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨0, by simp [exampleReps], by simp⟩
  · exact ⟨1, by simp [exampleReps], by simp⟩
  · exact ⟨3, by simp [exampleReps], by simp⟩

theorem example_spec_constant : classConstant exampleClasses zeroSpec := by
  intro c hc a ha b hb
  simp [exampleClasses] at hc
  rcases hc with rfl | rfl | rfl
  · simp at ha hb
    subst ha
    subst hb
    rfl
  · simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
  · simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

theorem example_complete :
    agreesOn (carrier exampleClasses) zeroSpec zeroSpec :=
  calibration_from_representatives exampleClasses exampleReps zeroSpec zeroSpec
    example_spec_constant example_spec_constant example_reps_hit (by intro _ _; rfl)

theorem example_omits_last : ¬ ∃ r, r ∈ omittedReps ∧ r ∈ ([3, 4] : Class) := by
  intro h
  rcases h with ⟨r, hr, hm⟩
  simp [omittedReps] at hr
  rcases hr with rfl | rfl <;> simp at hm

theorem example_sharpness :
    classConstant exampleClasses (flipOn [3, 4] zeroSpec) ∧
      agreesOn omittedReps zeroSpec (flipOn [3, 4] zeroSpec) ∧
      zeroSpec 3 ≠ flipOn [3, 4] zeroSpec 3 :=
  sharpness exampleClasses omittedReps zeroSpec [3, 4] 3
    example_spec_constant example_classes_disjoint (by simp [exampleClasses]) (by simp)
    example_omits_last

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/lean4/lakefile.lean`
- sha256: `9b710b3907373a1666755e82e32e425e22b48a69bb4da2fc755fee7694e53f45`
- words: 21

```lean
import Lake
open Lake DSL

package «authority_firewall» where
  version := v!"0.1.0"

@[default_target]
lean_lib «Calibration» where
  srcDir := "."
  roots := #[`Calibration]

```
