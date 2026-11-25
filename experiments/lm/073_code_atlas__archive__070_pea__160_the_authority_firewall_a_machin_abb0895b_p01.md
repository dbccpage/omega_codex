# code bundle for atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems

Part 1. Unique sources: 6.

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/verify_deposit.py.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/verify_deposit.py`
- sha256: `614c72bef8a468361f85e93b0b8e33b09f802f9c1af1c49afbc9e950f99a3cd8`
- words: 897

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


def lean_workdir(lean_dir: Path) -> Path:
    """Build the package sources. A 260-character Lake trace path is not created on this tree."""
    trace = lean_dir / ".lake" / "config" / "0" / "lakefile.olean.trace"
    if len(str(trace)) < 260:
        return lean_dir
    short = Path(tempfile.gettempdir()) / "foc027-lean"
    if short.exists():
        shutil.rmtree(short)
    shutil.copytree(lean_dir, short, ignore=shutil.ignore_patterns(".lake"))
    return short


def check_lean() -> list[str]:
    lean_dir = ROOT / "lean4"
    if not (lean_dir / "lakefile.lean").is_file() and not (lean_dir / "lakefile.toml").is_file():
        return ["Missing lean4/lakefile.lean or lakefile.toml"]
    errors: list[str] = []
    build_dir = lean_workdir(lean_dir)
    build_result = subprocess.run(
        ["lake", "build"], cwd=str(build_dir), capture_output=True, text=True, encoding="utf-8", timeout=60, check=False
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
            cwd=str(build_dir),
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

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/code/mod_authority_firewall_core.py.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/code/mod_authority_firewall_core.py`
- sha256: `8bc0f449d104234da92781e1793915c16eac6831849f244f040698f4e3d055cc`
- words: 1110

```python
"""Reference implementation for the Authority Firewall in finite verification systems.

This module formalizes:
1. The binary coproduct decomposition: Terminal = AuthEvidence + ResidualOutcome.
2. Constructor disjointness: Sum.inr != Sum.inl.
3. The pointwise separation theorem: residual terminals cannot inhabit the authority summand.
4. The seven-guard authority predicate (Definition 2.2).
5. A simulation of the negative case study: an audited solver attempting self-certification.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Generic, Optional, TypeVar, Union


class FirewallViolationError(TypeError):
    """Raised when an invalid promotion of residual evidence into authority is attempted."""
    pass


@dataclass(frozen=True)
class AuthEvidence:
    """Authority certificate payload inhabiting the inl summand of Terminal."""
    packet_id: str
    terminalizer_id: str
    replayable: bool
    details: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.packet_id, str) or not self.packet_id.strip():
            raise ValueError("packet_id must be a non-empty string")
        if not isinstance(self.terminalizer_id, str) or not self.terminalizer_id.strip():
            raise ValueError("terminalizer_id must be a non-empty string")
        if not isinstance(self.replayable, bool):
            raise TypeError(f"replayable must be an exact boolean, got {type(self.replayable).__name__}")


@dataclass(frozen=True)
class ResidualClass:
    """Classified residual defect class inhabiting the inr summand."""
    class_id: str
    defect_mass: Fraction
    description: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.class_id, str) or not self.class_id.strip():
            raise ValueError("class_id must be a non-empty string")
        if not isinstance(self.defect_mass, Fraction):
            raise TypeError(f"defect_mass must be fractions.Fraction, got {type(self.defect_mass).__name__}")


@dataclass(frozen=True)
class ResidualFailure:
    """Typed closure or absorption failure inhabiting the inr summand."""
    failure_mode: str
    reason: str

    def __post_init__(self) -> None:
        if not isinstance(self.failure_mode, str) or not self.failure_mode.strip():
            raise ValueError("failure_mode must be a non-empty string")
        if not isinstance(self.reason, str):
            raise TypeError(f"reason must be a string, got {type(self.reason).__name__}")


ResidualOutcome = Union[ResidualClass, ResidualFailure]

A = TypeVar("A")
R = TypeVar("R")


@dataclass(frozen=True)
class Coproduct(Generic[A, R]):
    """Strict binary coproduct A + R."""
    is_inl: bool
    _inl_val: Optional[A] = None
    _inr_val: Optional[R] = None

    def __post_init__(self) -> None:
        if not isinstance(self.is_inl, bool):
            raise TypeError(f"is_inl must be an exact boolean, got {type(self.is_inl).__name__}")
        if self.is_inl:
            if self._inl_val is None:
                raise ValueError("Coproduct in inl state requires a non-None _inl_val")
            if self._inr_val is not None:
                raise ValueError("Coproduct in inl state must have _inr_val=None")
        else:
            if self._inr_val is None:
                raise ValueError("Coproduct in inr state requires a non-None _inr_val")
            if self._inl_val is not None:
                raise ValueError("Coproduct in inr state must have _inl_val=None")

    @property
    def is_inr(self) -> bool:
        return not self.is_inl

    @classmethod
    def inl(cls, value: A) -> Coproduct[A, R]:
        if value is None:
            raise ValueError("Cannot construct inl with None payload")
        return cls(is_inl=True, _inl_val=value, _inr_val=None)

    @classmethod
    def inr(cls, value: R) -> Coproduct[A, R]:
        if value is None:
            raise ValueError("Cannot construct inr with None payload")
        return cls(is_inl=False, _inl_val=None, _inr_val=value)

    @property
    def inl_value(self) -> A:
        if not self.is_inl or self._inl_val is None:
            raise ValueError("Attempted to access inl_value on an inr summand")
        return self._inl_val

    @property
    def inr_value(self) -> R:
        if self.is_inl or self._inr_val is None:
            raise ValueError("Attempted to access inr_value on an inl summand")
        return self._inr_val

    def __repr__(self) -> str:
        if self.is_inl:
            return f"Sum.inl({self._inl_val!r})"
        return f"Sum.inr({self._inr_val!r})"


# Terminal type alias: AuthEvidence + ResidualOutcome
Terminal = Coproduct[AuthEvidence, ResidualOutcome]


def residual_terminal(r: ResidualOutcome) -> Terminal:
    """Map a residual outcome into the terminal coproduct via inr."""
    if not isinstance(r, (ResidualClass, ResidualFailure)):
        raise TypeError(f"residual must be ResidualClass or ResidualFailure, got {type(r).__name__}")
    return Coproduct.inr(r)


def auth_terminal(e: AuthEvidence) -> Terminal:
    """Map authority evidence into the terminal coproduct via inl."""
    if not isinstance(e, AuthEvidence):
        raise TypeError(f"authority evidence must be AuthEvidence, got {type(e).__name__}")
    return Coproduct.inl(e)


def is_auth(t: Terminal) -> bool:
    """Check if a terminal value lies in the authority (inl) summand."""
    if not isinstance(t, Coproduct):
        raise TypeError(f"Expected Coproduct terminal, got {type(t).__name__}")
    return t.is_inl


def residual_not_auth(r: ResidualOutcome) -> bool:
    """Pointwise Coproduct Separation Theorem (Theorem 3.1).
    
    Verifies that for any residual outcome r, residual_terminal(r) is NOT in the authority summand.
    Returns True indicating that constructor disjointness holds.
    """
    term = residual_terminal(r)
    return not is_auth(term)


@dataclass(frozen=True)
class IsAuthGuards:
    """The seven-guard authority predicate from Definition 2.2.
    
    Represents the operational conjunction of externally verified boolean checks.
    Does not internally compute cryptographic hashes or execute state-space search.
    """
    verified_replay_hash: bool
    matching_replay: bool
    terminalizer_present: bool
    exhaustive_search: bool  # kappa == 0
    zero_defect: bool        # delta == 0
    descent_witness: bool
    replay_freshness: bool

    def __post_init__(self) -> None:
        guard_fields = (
            ("verified_replay_hash", self.verified_replay_hash),
            ("matching_replay", self.matching_replay),
            ("terminalizer_present", self.terminalizer_present),
            ("exhaustive_search", self.exhaustive_search),
            ("zero_defect", self.zero_defect),
            ("descent_witness", self.descent_witness),
            ("replay_freshness", self.replay_freshness),
        )
        for name, val in guard_fields:
            if not isinstance(val, bool):
                raise TypeError(f"Guard '{name}' must be an exact boolean, got {type(val).__name__}: {val!r}")

    def all_guards_met(self) -> bool:
        """Check if all seven operational guards are strictly satisfied."""
        return bool(
            self.verified_replay_hash is True
            and self.matching_replay is True
            and self.terminalizer_present is True
            and self.exhaustive_search is True
            and self.zero_defect is True
            and self.descent_witness is True
            and self.replay_freshness is True
        )


class AuthorityFirewall:
    """Enforces structural separation between diagnostic evidence and operational authority."""

    def __init__(self, require_seven_guards: bool = True):
        self.require_seven_guards = require_seven_guards

    def route_outcome(
        self,
        residual: Optional[ResidualOutcome] = None,
        authority_evidence: Optional[AuthEvidence] = None,
        guards: Optional[IsAuthGuards] = None,
    ) -> Terminal:
        """Route an execution outcome into the terminal coproduct."""
        if residual is not None and authority_evidence is not None:
            raise ValueError("Ambiguous route: cannot provide both residual and authority_evidence")

        if authority_evidence is not None:
            if not isinstance(authority_evidence, AuthEvidence):
                raise TypeError(
                    f"authority_evidence must be an instance of AuthEvidence, got {type(authority_evidence).__name__}"
                )
            if self.require_seven_guards:
                if (
                    guards is None
                    or not isinstance(guards, IsAuthGuards)
                    or not guards.all_guards_met()
                    or not authority_evidence.replayable
                ):
                    # Authority rejected due to failed guards; route into typed residual failure
                    return Coproduct.inr(
                        ResidualFailure(
                            failure_mode="GUARD_FAILURE",
                            reason="Authority evidence provided but one or more of seven guards failed or evidence is unreplayable."
                        )
                    )
            return Coproduct.inl(authority_evidence)

        if residual is not None:
            if not isinstance(residual, (ResidualClass, ResidualFailure)):
                raise TypeError(
                    f"residual must be an instance of ResidualOutcome, got {type(residual).__name__}"
                )
            return Coproduct.inr(residual)

        return Coproduct.inr(
            ResidualFailure(
                failure_mode="NO_INPUT",
                reason="Neither authority evidence nor residual diagnostic provided."
            )
        )

    def attempt_residual_promotion(self, r: ResidualOutcome) -> None:
        """Refuse any direct type promotion of residual evidence to authority."""
        if not isinstance(r, (ResidualClass, ResidualFailure)):
            raise TypeError(f"residual must be an instance of ResidualOutcome, got {type(r).__name__}")
        raise FirewallViolationError(
            f"Firewall Refusal: Residual evidence {r} cannot inhabit the authority summand."
        )


@dataclass
class SolverAuditSimulation:
    """Models the Section 4 negative instance: an audited solver claiming certification."""
    solver_name: str = "BitwiseSolver"
    reported_accuracy: Fraction = field(default_factory=lambda: Fraction(4667, 10000))
    shipped_truth_tables: int = 25535
    pareto_complete_truth_tables: int = 25768
    shipped_has_independent_evaluator: bool = False
    shipped_search_exhaustive_flag: bool = True

    def run_adversarial_audit(self) -> dict[str, Union[bool, int, Fraction, str]]:
        """Run the CC1 adversarial audit against solver claims."""
        missing_tables = self.pareto_complete_truth_tables - self.shipped_truth_tables
        exhaustiveness_survives = (missing_tables == 0) and self.shipped_search_exhaustive_flag
        evaluator_independent = self.shipped_has_independent_evaluator

        guards = IsAuthGuards(
            verified_replay_hash=evaluator_independent,
            matching_replay=True,
            terminalizer_present=True,
            exhaustive_search=exhaustiveness_survives,
            zero_defect=(missing_tables == 0),
            descent_witness=evaluator_independent,
            replay_freshness=True,
        )

        return {
            "missing_truth_tables": missing_tables,
            "exhaustiveness_survives": exhaustiveness_survives,
            "evaluator_independent": evaluator_independent,
            "guards_passed": guards.all_guards_met(),
            "guards_object": guards,
        }

    def evaluate_with_firewall(self, firewall: AuthorityFirewall) -> Terminal:
        """Evaluate the solver under the firewall discipline."""
        audit = self.run_adversarial_audit()
        guards: IsAuthGuards = audit["guards_object"]  # type: ignore

        if guards.all_guards_met():
            return firewall.route_outcome(
                authority_evidence=AuthEvidence(
                    packet_id="PACKET-SOLVER-OK",
                    terminalizer_id="TERM-DESCENT",
                    replayable=True,
                ),
                guards=guards,
            )
        else:
            defect = ResidualClass(
                class_id="AST_SHIFT_EXPR_DEFECT",
                defect_mass=Fraction(int(audit["missing_truth_tables"]), self.pareto_complete_truth_tables),
                description=f"Omitted {audit['missing_truth_tables']} in-bound Pareto truth tables."
            )
            return firewall.route_outcome(residual=defect)

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/code/tests/test_authority_firewall.py.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/code/tests/test_authority_firewall.py`
- sha256: `3654541c2376eeed671f387678cc815c45ad1f05a6065e446dfbedc5b3aece32`
- words: 537

```python
"""Unit tests for the Authority Firewall reference implementation."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_authority_firewall_core import (
    AuthEvidence,
    AuthorityFirewall,
    Coproduct,
    FirewallViolationError,
    IsAuthGuards,
    ResidualClass,
    ResidualFailure,
    SolverAuditSimulation,
    auth_terminal,
    is_auth,
    residual_not_auth,
    residual_terminal,
)


def test_coproduct_constructor_disjointness():
    evidence = AuthEvidence(packet_id="P1", terminalizer_id="T1", replayable=True)
    residual = ResidualClass(class_id="q42", defect_mass=Fraction(1, 10))

    t_auth = auth_terminal(evidence)
    t_res = residual_terminal(residual)

    assert t_auth.is_inl is True
    assert t_auth.is_inr is False
    assert t_auth.inl_value == evidence

    assert t_res.is_inl is False
    assert t_res.is_inr is True
    assert t_res.inr_value == residual

    with pytest.raises(ValueError, match="Attempted to access inr_value on an inl summand"):
        _ = t_auth.inr_value

    with pytest.raises(ValueError, match="Attempted to access inl_value on an inr summand"):
        _ = t_res.inl_value


def test_pointwise_separation_theorem():
    r_class = ResidualClass(class_id="q42", defect_mass=Fraction(3, 100))
    r_fail = ResidualFailure(failure_mode="CYCLE_OBSTRUCTION", reason="Cohomology class non-zero")

    assert residual_not_auth(r_class) is True
    assert is_auth(residual_terminal(r_class)) is False

    assert residual_not_auth(r_fail) is True
    assert is_auth(residual_terminal(r_fail)) is False


def test_af02_witness_blocks_total_auth_extractor():
    witness = ResidualClass(class_id="q42", defect_mass=Fraction(3, 100))
    assert residual_not_auth(witness) is True
    assert is_auth(residual_terminal(witness)) is False


def test_refuse_residual_promotion():
    firewall = AuthorityFirewall()
    r = ResidualClass(class_id="q10", defect_mass=Fraction(1, 2))

    with pytest.raises(FirewallViolationError, match="Firewall Refusal"):
        firewall.attempt_residual_promotion(r)


def test_seven_guards_predicate():
    passing_guards = IsAuthGuards(
        verified_replay_hash=True,
        matching_replay=True,
        terminalizer_present=True,
        exhaustive_search=True,
        zero_defect=True,
        descent_witness=True,
        replay_freshness=True,
    )
    assert passing_guards.all_guards_met() is True

    failing_exhaustiveness = IsAuthGuards(
        verified_replay_hash=True,
        matching_replay=True,
        terminalizer_present=True,
        exhaustive_search=False,  # kappa != 0
        zero_defect=True,
        descent_witness=True,
        replay_freshness=True,
    )
    assert failing_exhaustiveness.all_guards_met() is False

    firewall = AuthorityFirewall(require_seven_guards=True)
    evidence = AuthEvidence(packet_id="P_FAIL", terminalizer_id="T_FAIL", replayable=True)

    routed = firewall.route_outcome(authority_evidence=evidence, guards=failing_exhaustiveness)
    assert routed.is_inl is False
    assert routed.is_inr is True
    assert isinstance(routed.inr_value, ResidualFailure)
    assert routed.inr_value.failure_mode == "GUARD_FAILURE"


def test_solver_audit_simulation_refusal():
    simulation = SolverAuditSimulation()
    audit = simulation.run_adversarial_audit()

    assert audit["missing_truth_tables"] == 233
    assert audit["exhaustiveness_survives"] is False
    assert audit["evaluator_independent"] is False
    assert audit["guards_passed"] is False

    firewall = AuthorityFirewall(require_seven_guards=True)
    terminal = simulation.evaluate_with_firewall(firewall)

    assert is_auth(terminal) is False
    assert terminal.is_inr is True
    defect = terminal.inr_value
    assert isinstance(defect, ResidualClass)
    assert defect.class_id == "AST_SHIFT_EXPR_DEFECT"
    assert defect.defect_mass == Fraction(233, 25768)


def test_genuine_authority_promotion():
    firewall = AuthorityFirewall(require_seven_guards=True)
    guards = IsAuthGuards(
        verified_replay_hash=True,
        matching_replay=True,
        terminalizer_present=True,
        exhaustive_search=True,
        zero_defect=True,
        descent_witness=True,
        replay_freshness=True,
    )
    evidence = AuthEvidence(packet_id="P_OK", terminalizer_id="T_OK", replayable=True)

    terminal = firewall.route_outcome(authority_evidence=evidence, guards=guards)
    assert is_auth(terminal) is True
    assert terminal.is_inl is True
    assert terminal.inl_value == evidence


def test_coproduct_rejects_empty_payload_or_mismatched_state():
    with pytest.raises(ValueError, match="requires a non-None _inl_val"):
        _ = Coproduct(is_inl=True, _inl_val=None, _inr_val=None)

    with pytest.raises(ValueError, match="requires a non-None _inr_val"):
        _ = Coproduct(is_inl=False, _inl_val=None, _inr_val=None)

    with pytest.raises(ValueError, match="Cannot construct inl with None payload"):
        _ = Coproduct.inl(None)

    with pytest.raises(ValueError, match="Cannot construct inr with None payload"):
        _ = Coproduct.inr(None)

    with pytest.raises(TypeError, match="is_inl must be an exact boolean"):
        _ = Coproduct(is_inl="True", _inl_val="data")  # type: ignore


def test_route_outcome_rejects_residual_passed_as_authority():
    firewall = AuthorityFirewall(require_seven_guards=True)
    residual = ResidualClass(class_id="q1", defect_mass=Fraction(1, 4))
    guards = IsAuthGuards(
        verified_replay_hash=True,
        matching_replay=True,
        terminalizer_present=True,
        exhaustive_search=True,
        zero_defect=True,
        descent_witness=True,
        replay_freshness=True,
    )

    with pytest.raises(TypeError, match="authority_evidence must be an instance of AuthEvidence"):
        _ = firewall.route_outcome(authority_evidence=residual, guards=guards)  # type: ignore


def test_guards_reject_non_boolean_values():
    with pytest.raises(TypeError, match="Guard 'verified_replay_hash' must be an exact boolean"):
        _ = IsAuthGuards(
            verified_replay_hash="False",  # type: ignore
            matching_replay=True,
            terminalizer_present=True,
            exhaustive_search=True,
            zero_defect=True,
            descent_witness=True,
            replay_freshness=True,
        )


def test_auth_evidence_validation_and_unreplayable_rejection():
    with pytest.raises(ValueError, match="packet_id must be a non-empty string"):
        _ = AuthEvidence(packet_id="", terminalizer_id="T1", replayable=True)

    with pytest.raises(ValueError, match="terminalizer_id must be a non-empty string"):
        _ = AuthEvidence(packet_id="P1", terminalizer_id="  ", replayable=True)

    with pytest.raises(TypeError, match="replayable must be an exact boolean"):
        _ = AuthEvidence(packet_id="P1", terminalizer_id="T1", replayable="yes")  # type: ignore

    # Unreplayable evidence must be refused authority promotion even with passing guards
    firewall = AuthorityFirewall(require_seven_guards=True)
    guards = IsAuthGuards(
        verified_replay_hash=True,
        matching_replay=True,
        terminalizer_present=True,
        exhaustive_search=True,
        zero_defect=True,
        descent_witness=True,
        replay_freshness=True,
    )
    unreplayable_evidence = AuthEvidence(packet_id="P_UNREPLAY", terminalizer_id="T1", replayable=False)
    routed = firewall.route_outcome(authority_evidence=unreplayable_evidence, guards=guards)
    assert routed.is_inr is True
    assert isinstance(routed.inr_value, ResidualFailure)
    assert routed.inr_value.failure_mode == "GUARD_FAILURE"


```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/Census.lean`
- sha256: `a7a222a7b1e4960e904a27473dc05ecf03e820724d6583b1fd82f01b8cba1e48`
- words: 43

```lean
import ResidualNonCreation

open OmegaCore.ResidualClosureLayer

#print axioms residual_not_auth
#print axioms nat_residual_auth_empty
#print axioms authority_only_via_evidence
#print axioms authExtractor_empty
#print axioms is_auth_s_factors_through_is_auth
#print axioms guarded_evidence_satisfies_is_auth_s
#print axioms diagnostic_not_guarded_auth
#print axioms diagnostic_not_auth_s
#print axioms bridge_mutual_exclusion
#print axioms bridge_diagnostic_carries_no_authority
#print axioms obstruction_cannot_pass_truthful_guards
#print axioms cochain_bridge_obstruction_disjoint
#print axioms cochain_bridge_obstruction_not_auth_s

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/lakefile.lean`
- sha256: `f0ebd2d367d3e3078e8c19c704e8d8e4fe8b96c90f6a4f3d23dec98d48c424b8`
- words: 22

```lean
import Lake
open Lake DSL

package «authority_firewall» where
  version := v!"0.1.0"

@[default_target]
lean_lib «AuthorityFirewall» where
  srcDir := "."
  roots := #[`ResidualNonCreation, `Census]

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/ResidualNonCreation.lean.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/ResidualNonCreation.lean`
- sha256: `cfa5690056db7af1d5a08d3312088eb297bb8a2ee2a9c43deb9f3fc717891d40`
- words: 1569

```lean
/-
Copyright (c) 2026 Jeremy H. Carroll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Residual Non-Creation, Seven Operational Guards, and Typed Component Bridge

Formal verification of:
1. Pointwise Coproduct Separation Theorem (Theorem 3.1):
   In a binary coproduct terminal type `Terminal := AuthEvidence ⊕ ResidualOutcome`,
   residual terminals mapped via `Sum.inr` cannot inhabit the authority summand `Sum.inl`.
2. Dependent Family Emptiness (Theorem 3.2):
   Whenever the residual layer is inhabited, the universal family of authority extractors is empty.
3. Mechanization of the Seven Operational Guards (Definition 2.2, IsAuth_S):
   Formalization of validHash, replayMatches, terminalizerPresent, kappaZero,
   deltaZero, descentWitness, and replayFresh.
4. Guard Factorization Theorem:
   Operational authority IsAuth_S factors through structural coproduct authority IsAuth.
5. Discrete Diagnostic Cochain Complex & Quotient:
   0-cochains C⁰, 1-cochains C¹, coboundary d⁰, and obstruction predicate (nonzero class in Q¹).
6. Typed Component Bridge:
   The diagnostic cochain route R : Q¹_{≠ 0} → Sum.inr and guarded authority route Π♯ : GuardedAuthEvidence → Sum.inl
   have strictly disjoint images; non-repairable obstructions strictly falsify truthful delta guards.

Namespace: `OmegaCore.ResidualClosureLayer`
Axioms: None (fully constructive, `#print axioms` reports no axioms).
-/

namespace OmegaCore.ResidualClosureLayer

/- =========================================================================
   Part 1: Raw Coproduct Separation Core (Zero-Guard Pointwise Theorem)
   ========================================================================= -/

/-- Authority terminal payload inhabiting the `Sum.inl` summand. -/
structure AuthEvidence where
  packetId : String
  terminalizerId : String
  replayable : Bool
  deriving DecidableEq, Repr

/-- Residual terminalizer codomain inhabiting the `Sum.inr` summand. -/
inductive ResidualOutcome where
  | residualClass : String → ResidualOutcome
  | residualFailure : String → ResidualOutcome
  deriving DecidableEq, Repr

/-- The binary coproduct terminal type `𝕋 = 𝕋_auth ⊕ (𝕋_res + 𝔽_res)`. -/
abbrev Terminal : Type := AuthEvidence ⊕ ResidualOutcome

/-- Authority predicate: a terminal value lies in the `Sum.inl` summand. -/
def IsAuth (t : Terminal) : Prop := ∃ e : AuthEvidence, t = Sum.inl e

/-- Residual terminalizer mapping every residual into the `Sum.inr` summand. -/
abbrev residualTerminal (r : ResidualOutcome) : Terminal := Sum.inr r

/-- Pointwise Coproduct Separation Theorem (Theorem 3.1):
    Residual terminalization produces a value in the residual summand and
    cannot identify that value with an authority terminal. -/
theorem residual_not_auth (r : ResidualOutcome) : ¬ IsAuth (residualTerminal r) := by
  intro ⟨e, he⟩
  contradiction

/-- Authority extractor dependent family over all residual outcomes. -/
abbrev AuthExtractor : Prop := ∀ (r : ResidualOutcome), IsAuth (residualTerminal r)

/-- Dependent-Family Emptiness (Theorem 3.2):
    Whenever the residual layer is inhabited, the universal family of
    authority extractors is uninhabited. -/
theorem nat_residual_auth_empty (r0 : ResidualOutcome) : AuthExtractor → False := by
  intro α
  exact residual_not_auth r0 (α r0)

/-- Positive unpacking: any authority terminal carries an `AuthEvidence` record. -/
theorem authority_only_via_evidence (t : Terminal) (h : IsAuth t) :
    ∃ e : AuthEvidence, t = Sum.inl e := h

/-- Concrete finite witness proving inhabitation of `ResidualOutcome`. -/
def residualWitness : ResidualOutcome :=
  ResidualOutcome.residualClass "q42"

/-- Unconditional emptiness of the authority extractor family using the concrete witness. -/
theorem authExtractor_empty : AuthExtractor → False :=
  nat_residual_auth_empty residualWitness


/- =========================================================================
   Part 2: Discrete Diagnostic Cochain Complex
   ========================================================================= -/

/-- Directed cell complex topology for discrete transition networks. -/
structure ComplexTopology (V E : Type) where
  src : E → V
  tgt : E → V

/-- Discrete 0-cochains: potentials on vertices (integer-valued). -/
def C0 (V : Type) := V → Int

/-- Discrete 1-cochains: transition discrepancies on edges. -/
def C1 (E : Type) := E → Int

/-- Discrete coboundary operator d⁰ : C⁰ → C¹. -/
def d0 {V E : Type} (top : ComplexTopology V E) (s : C0 V) : C1 E :=
  fun e => s (top.tgt e) - s (top.src e)

/-- Exact repair predicate: a 1-cochain is a coboundary (zero defect mass δ = 0). -/
def IsCoboundary {V E : Type} (top : ComplexTopology V E) (c : C1 E) : Prop :=
  ∃ s : C0 V, d0 top s = c

/-- Non-repairable obstruction predicate: nonzero class in Q¹ = C¹ / im(d⁰). -/
def IsObstruction {V E : Type} (top : ComplexTopology V E) (c : C1 E) : Prop :=
  ¬ IsCoboundary top c


/- =========================================================================
   Part 3: Mechanization of the Seven Operational Guards (IsAuth_S)
   ========================================================================= -/

/-- The seven operational guards of Definition 2.2. -/
structure SevenGuards where
  validHash : Bool
  replayMatches : Bool
  terminalizerPresent : Bool
  kappaZero : Bool
  deltaZero : Bool
  descentWitness : Bool
  replayFresh : Bool
  deriving DecidableEq, Repr

/-- Conjunction of all seven operational guards. -/
def AllGuardsPass (g : SevenGuards) : Prop :=
  g.validHash = true ∧
  g.replayMatches = true ∧
  g.terminalizerPresent = true ∧
  g.kappaZero = true ∧
  g.deltaZero = true ∧
  g.descentWitness = true ∧
  g.replayFresh = true

/-- Guarded authority evidence requiring proof of all seven guards. -/
structure GuardedAuthEvidence where
  packetId : String
  verifierId : String
  guards : SevenGuards
  guards_pass : AllGuardsPass guards

/-- Diagnostic residual codomain for obstruction reports and guard failures. -/
inductive DiagnosticResidual where
  | nonRepairableObstruction (code : String) (desc : String) : DiagnosticResidual
  | guardFailure (guard_name : String) : DiagnosticResidual
  | unverifiedSearch (kappa : Nat) : DiagnosticResidual
  deriving DecidableEq, Repr

/-- Guarded terminal coproduct 𝕋_guarded = GuardedAuthEvidence ⊕ DiagnosticResidual. -/
abbrev GuardedTerminal := GuardedAuthEvidence ⊕ DiagnosticResidual

/-- Guarded summand membership predicate. -/
def IsGuardedAuth (t : GuardedTerminal) : Prop :=
  ∃ e : GuardedAuthEvidence, t = Sum.inl e

/-- Operational seven-guard authority predicate IsAuth_S. -/
def IsAuth_S (t : GuardedTerminal) : Prop :=
  ∃ e : GuardedAuthEvidence, t = Sum.inl e ∧ AllGuardsPass e.guards

/-- Guard Factorization Theorem:
    Operational authority IsAuth_S factors through structural coproduct authority IsGuardedAuth. -/
theorem is_auth_s_factors_through_is_auth (t : GuardedTerminal) :
    IsAuth_S t → IsGuardedAuth t := by
  intro ⟨e, he_eq, _⟩
  exact ⟨e, he_eq⟩

/-- Guard Satisfaction Theorem:
    Any validly constructed GuardedAuthEvidence satisfies IsAuth_S. -/
theorem guarded_evidence_satisfies_is_auth_s (e : GuardedAuthEvidence) :
    IsAuth_S (Sum.inl e : GuardedTerminal) := by
  exact ⟨e, rfl, e.guards_pass⟩

/-- Diagnostic terminalizer mapping residual outcomes into Sum.inr. -/
def diagnosticTerminal (r : DiagnosticResidual) : GuardedTerminal :=
  Sum.inr r

/-- Pointwise constructor disjointness for guarded terminals:
    Diagnostic residuals cannot inhabit the guarded authority summand. -/
theorem diagnostic_not_guarded_auth (r : DiagnosticResidual) :
    ¬ IsGuardedAuth (diagnosticTerminal r) := by
  intro ⟨e, he⟩
  contradiction

/-- Diagnostic terminals cannot satisfy the operational seven-guard predicate. -/
theorem diagnostic_not_auth_s (r : DiagnosticResidual) :
    ¬ IsAuth_S (diagnosticTerminal r) := by
  intro h_s
  have h_auth := is_auth_s_factors_through_is_auth (diagnosticTerminal r) h_s
  exact diagnostic_not_guarded_auth r h_auth


/- =========================================================================
   Part 4: Typed Component Bridge
   ========================================================================= -/

/-- Canonical diagnostic route: maps an obstruction to a diagnostic terminal. -/
def diagnosticRoute (code : String) (desc : String) : GuardedTerminal :=
  Sum.inr (DiagnosticResidual.nonRepairableObstruction code desc)

/-- Canonical guarded authority route: maps verified evidence to an authority terminal. -/
def authorityRoute (e : GuardedAuthEvidence) : GuardedTerminal :=
  Sum.inl e

/-- Bridge Mutual Exclusion Theorem:
    The diagnostic cochain route and the guarded authority route have strictly disjoint images. -/
theorem bridge_mutual_exclusion
    (code : String) (desc : String)
    (e : GuardedAuthEvidence) :
    diagnosticRoute code desc ≠ authorityRoute e := by
  intro h_eq
  contradiction

/-- Bridge Soundness Theorem:
    A diagnostic route terminal carries no authority under either IsGuardedAuth or IsAuth_S. -/
theorem bridge_diagnostic_carries_no_authority (code : String) (desc : String) :
    ¬ IsGuardedAuth (diagnosticRoute code desc) ∧ ¬ IsAuth_S (diagnosticRoute code desc) := by
  constructor
  · intro ⟨e, he⟩
    contradiction
  · intro h_s
    have ⟨e, he⟩ := is_auth_s_factors_through_is_auth (diagnosticRoute code desc) h_s
    contradiction

/-- Truthful delta guard: deltaZero can only claim true if the cochain defect is a coboundary. -/
def DeltaGuardTruthful {V E : Type} (top : ComplexTopology V E) (g : SevenGuards) (c : C1 E) : Prop :=
  g.deltaZero = true → IsCoboundary top c

/-- Obstruction Defect Refusal Theorem:
    If a cochain is an obstruction (non-repairable), no evidence whose deltaZero
    guard is truthful can claim all seven guards pass for that cochain. -/
theorem obstruction_cannot_pass_truthful_guards
    {V E : Type} (top : ComplexTopology V E)
    (c : C1 E) (h_obs : IsObstruction top c)
    (g : SevenGuards) (h_truth : DeltaGuardTruthful top g c) :
    AllGuardsPass g → False := by
  intro h_pass
  have h_delta : g.deltaZero = true := h_pass.2.2.2.2.1
  have h_coboundary : IsCoboundary top c := h_truth h_delta
  exact h_obs h_coboundary

/-- Discrete Diagnostic Cochain Bridge:
    Maps an obstructed 1-cochain to the diagnostic residual terminal. -/
def cochainToDiagnostic {V E : Type} (_top : ComplexTopology V E)
    (_c : C1 E) (_h_obs : IsObstruction _top _c) : GuardedTerminal :=
  diagnosticRoute "NON_REPAIRABLE_OBSTRUCTION" "cochain has non-zero class in Q¹ = C¹/im(d⁰)"

/-- Cochain Bridge Terminal Disjointness:
    Any cochain proven to be an obstruction lands in a terminal that cannot be authority. -/
theorem cochain_bridge_obstruction_disjoint
    {V E : Type} (top : ComplexTopology V E)
    (c : C1 E) (h_obs : IsObstruction top c) :
    ¬ IsGuardedAuth (cochainToDiagnostic top c h_obs) := by
  intro ⟨e, he⟩
  contradiction

/-- Cochain Bridge Operational Disjointness:
    Any cochain proven to be an obstruction lands in a terminal that cannot satisfy IsAuth_S. -/
theorem cochain_bridge_obstruction_not_auth_s
    {V E : Type} (top : ComplexTopology V E)
    (c : C1 E) (h_obs : IsObstruction top c) :
    ¬ IsAuth_S (cochainToDiagnostic top c h_obs) := by
  intro h_s
  have h_auth := is_auth_s_factors_through_is_auth (cochainToDiagnostic top c h_obs) h_s
  exact cochain_bridge_obstruction_disjoint top c h_obs h_auth

/- =========================================================================
   Part 5: Axiom Verification (All Theorems Depend on Zero External Axioms)
   ========================================================================= -/

#print axioms residual_not_auth
#print axioms nat_residual_auth_empty
#print axioms authority_only_via_evidence
#print axioms authExtractor_empty
#print axioms is_auth_s_factors_through_is_auth
#print axioms guarded_evidence_satisfies_is_auth_s
#print axioms diagnostic_not_guarded_auth
#print axioms diagnostic_not_auth_s
#print axioms bridge_mutual_exclusion
#print axioms bridge_diagnostic_carries_no_authority
#print axioms obstruction_cannot_pass_truthful_guards
#print axioms cochain_bridge_obstruction_disjoint
#print axioms cochain_bridge_obstruction_not_auth_s

end OmegaCore.ResidualClosureLayer

```
