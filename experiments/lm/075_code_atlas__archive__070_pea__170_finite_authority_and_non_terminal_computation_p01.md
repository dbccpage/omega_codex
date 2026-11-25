# code bundle for atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation

Part 1. Unique sources: 6.

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/verify_deposit.py.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/verify_deposit.py`
- sha256: `2b5b9e38535e212a72c70998df22c95c83c31ff6b48b62e169279c42f0f6c522`
- words: 762
- also_byte_identical:
  - `atlas/archive/070_pea/180_the_anomalon_boundary/verify_deposit.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/verify_deposit.py`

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

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/code/mod_finite_authority_core.py.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/code/mod_finite_authority_core.py`
- sha256: `a13b6eef22510d221691944b9b90cf56e2a098ba9eb781944a548a5fa4a051ce`
- words: 1905

```python
"""Reference implementation for Finite Authority and Non-Terminal Computation.

Formalizes:
1. Proposal traces vs terminal authority: model probability P_theta does not imply Authority.
2. Evaluated Path Kernel (EPK): continuous exponential kernel and exact-rational Pade surrogate.
3. The C1–C8 gate stack matching Section 6 with strict boolean type checking and typed refusal reasons.
4. Terminal authority vs scoped checklist certificate: checklist conjunction != evidence-bearing authority.
5. Counterfeit descent detection: surface signs with non-zero residual defect or unverified gates.
6. The Primitive-Difference Local Green != Global Red (LGGR) quotient obstruction theorem on declared finite carriers.
7. Constructive minimal verdict-preserving quotient refinement (X / ~_*).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
import math
from typing import Callable, Optional, TypeVar


class TerminalStatus(str, Enum):
    AUTHORITY = "AUTHORITY"
    CHECKLIST_CERTIFIED = "CHECKLIST_CERTIFIED"
    REFUSAL = "REFUSAL"
    NON_AUTHORITY_HALT = "NON_AUTHORITY_HALT"
    PROPOSAL_ONLY = "PROPOSAL_ONLY"


class RefusalReason(str, Enum):
    PROPOSAL_FAILURE = "ProposalFailure"
    EXTRACTION_FAILURE = "ExtractionFailure"
    PARSER_INSUFFICIENT = "ParserInsufficient"
    CANONICALIZER_FAILURE = "CanonicalizerFailure"
    CANONICALIZER_AMBIGUITY = "CanonicalizerAmbiguity"
    VERIFIER_REJECTED = "VerifierRejected"
    VERIFIER_FAILURE = "VerifierFailure"
    AMBIGUOUS_ANSWER_FIBER = "AmbiguousAnswerFiber"
    NO_ACCEPTED = "NoAccepted"
    REPLAY_HASH_MISMATCH = "ReplayHashMismatch"
    ENVIRONMENT_MISMATCH = "EnvironmentMismatch"
    LEAKAGE_DETECTED = "LeakageDetected"
    PROVENANCE_UNKNOWN = "ProvenanceUnknown"
    BOUNDARY_INSUFFICIENT = "BoundaryInsufficient"
    TERMINAL_MISMATCH = "TerminalMismatch"
    COUNTERFEIT_PACKET = "CounterfeitPacket"
    NON_AUTHORITY_TERMINAL = "NonAuthorityTerminal"
    BUDGET_UNKNOWN = "BudgetUnknown"
    LIFT_REQUIRED = "LiftRequired"


@dataclass(frozen=True)
class TerminalWitness:
    """Constructs terminal object t and evidence-bearing IsAuth witness required by §0 and §6."""
    terminal_id: str
    is_auth_proof: str
    verified_answer: str

    def __post_init__(self) -> None:
        if not self.terminal_id or not self.terminal_id.strip():
            raise ValueError("terminal_id must be non-empty.")
        if not self.is_auth_proof or not self.is_auth_proof.strip():
            raise ValueError("is_auth_proof must be non-empty.")


@dataclass(frozen=True)
class ProposalTrace:
    """Trace emitted by a proposal system (LLM, Turing machine, or search algorithm)."""
    trace_id: str
    input_claim: str
    extracted_answer: str
    proposal_probability: Fraction
    cost: Fraction = Fraction(1)
    residual_risk: Fraction = Fraction(0)
    is_halted: bool = True
    surface_signs: dict[str, bool] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if isinstance(self.proposal_probability, bool) or not isinstance(self.proposal_probability, (int, Fraction)):
            raise TypeError(f"proposal_probability must be exact rational, got {type(self.proposal_probability).__name__}")
        if self.proposal_probability < 0 or self.proposal_probability > 1:
            raise ValueError(f"proposal_probability must be in [0, 1], got {self.proposal_probability}")

        if isinstance(self.cost, bool) or not isinstance(self.cost, (int, Fraction)):
            raise TypeError(f"cost must be exact rational, got {type(self.cost).__name__}")
        if self.cost < 0:
            raise ValueError(f"cost must be non-negative, got {self.cost}")

        if isinstance(self.residual_risk, bool) or not isinstance(self.residual_risk, (int, Fraction)):
            raise TypeError(f"residual_risk must be exact rational, got {type(self.residual_risk).__name__}")
        if self.residual_risk < 0:
            raise ValueError(f"residual_risk must be non-negative, got {self.residual_risk}")


@dataclass(frozen=True)
class EvaluatedPathKernel:
    """Computes accepted proposal mass under a declared evaluator (Section 4).

    Implements:
    - compute_exponential_kernel: canonical continuous-discount kernel e^{-lambda C - mu R}
    - compute_rational_kernel: exact rational Pade surrogate 1 / (1 + lambda C + mu R) in Q
    """
    cost_sensitivity: Fraction = Fraction(1)
    risk_sensitivity: Fraction = Fraction(1)

    def __post_init__(self) -> None:
        if isinstance(self.cost_sensitivity, bool) or not isinstance(self.cost_sensitivity, (int, Fraction)):
            raise TypeError(f"cost_sensitivity must be exact rational, got {type(self.cost_sensitivity).__name__}")
        if self.cost_sensitivity < 0:
            raise ValueError(f"cost_sensitivity must be non-negative, got {self.cost_sensitivity}")

        if isinstance(self.risk_sensitivity, bool) or not isinstance(self.risk_sensitivity, (int, Fraction)):
            raise TypeError(f"risk_sensitivity must be exact rational, got {type(self.risk_sensitivity).__name__}")
        if self.risk_sensitivity < 0:
            raise ValueError(f"risk_sensitivity must be non-negative, got {self.risk_sensitivity}")

    def compute_exponential_kernel(
        self,
        traces: list[ProposalTrace],
        evaluator: Callable[[ProposalTrace], bool],
    ) -> float:
        """Calculate canonical EPK: Z_theta = sum_{gamma, E(gamma)=1} P_theta(gamma) * exp(-lambda C[gamma] - mu R[gamma])."""
        total_mass = 0.0
        for trace in traces:
            if evaluator(trace):
                exponent = float(self.cost_sensitivity * trace.cost + self.risk_sensitivity * trace.residual_risk)
                discount = math.exp(-exponent)
                total_mass += float(trace.proposal_probability) * discount
        return total_mass

    def compute_rational_kernel(
        self,
        traces: list[ProposalTrace],
        evaluator: Callable[[ProposalTrace], bool],
    ) -> Fraction:
        """Calculate rational surrogate EPK: Z_theta = sum_{gamma, E(gamma)=1} P_theta(gamma) / (1 + lambda C + mu R)."""
        total_mass = Fraction(0)
        for trace in traces:
            if evaluator(trace):
                denom = Fraction(1, 1) + self.cost_sensitivity * trace.cost + self.risk_sensitivity * trace.residual_risk
                discount = Fraction(1, denom)
                total_mass += trace.proposal_probability * discount
        return total_mass

    def compute_kernel(
        self,
        traces: list[ProposalTrace],
        evaluator: Callable[[ProposalTrace], bool],
    ) -> Fraction:
        """Default exact-rational kernel computation (Pade surrogate in Q)."""
        return self.compute_rational_kernel(traces, evaluator)


@dataclass(frozen=True)
class GateStack:
    """The C1–C8 gate stack from Section 6 of the monograph.

    Enforces strict boolean typing on all fields, rejecting string truthiness like GateStack(*['False']*8).
    Schema matches Section 6 Table:
    - C1: proposal generated
    - C2: parseable output
    - C3: canonicalization succeeds
    - C4: verifier accepts
    - C5: unique answer fiber
    - C6: replay confirms
    - C7: leakage/provenance boundary clean
    - C8: terminal gate accepts
    """
    c1_proposal_generated: bool
    c2_parseable_output: bool
    c3_canonicalization_succeeds: bool
    c4_verifier_accepts: bool
    c5_unique_answer_fiber: bool
    c6_replay_confirms: bool
    c7_leakage_provenance_clean: bool
    c8_terminal_gate_accepts: bool

    def __post_init__(self) -> None:
        for f_name in [
            "c1_proposal_generated",
            "c2_parseable_output",
            "c3_canonicalization_succeeds",
            "c4_verifier_accepts",
            "c5_unique_answer_fiber",
            "c6_replay_confirms",
            "c7_leakage_provenance_clean",
            "c8_terminal_gate_accepts",
        ]:
            val = getattr(self, f_name)
            if not isinstance(val, bool):
                raise TypeError(f"Gate {f_name} must be an explicit boolean, got {type(val).__name__} ({val!r})")

    def evaluate(self) -> tuple[bool, Optional[RefusalReason]]:
        """Evaluate conjunction of all eight gates; return failure reason on first defect."""
        if not self.c1_proposal_generated:
            return False, RefusalReason.PROPOSAL_FAILURE
        if not self.c2_parseable_output:
            return False, RefusalReason.PARSER_INSUFFICIENT
        if not self.c3_canonicalization_succeeds:
            return False, RefusalReason.CANONICALIZER_FAILURE
        if not self.c4_verifier_accepts:
            return False, RefusalReason.VERIFIER_REJECTED
        if not self.c5_unique_answer_fiber:
            return False, RefusalReason.AMBIGUOUS_ANSWER_FIBER
        if not self.c6_replay_confirms:
            return False, RefusalReason.REPLAY_HASH_MISMATCH
        if not self.c7_leakage_provenance_clean:
            return False, RefusalReason.LEAKAGE_DETECTED
        if not self.c8_terminal_gate_accepts:
            return False, RefusalReason.NON_AUTHORITY_TERMINAL
        return True, None


@dataclass(frozen=True)
class TerminalOutcome:
    status: TerminalStatus
    refusal_reason: Optional[RefusalReason] = None
    details: str = ""


def evaluate_halted_trace(
    trace: ProposalTrace,
    gates: Optional[GateStack] = None,
    terminal_witness: Optional[TerminalWitness] = None,
) -> TerminalOutcome:
    """Demonstrates Theorem T6: Halting is not evidence (§2.2, §6).

    Syntactic halting without external descent verification yields NON_AUTHORITY_HALT.
    A conjunction of eight passing gates yields CHECKLIST_CERTIFIED.
    Full operational AUTHORITY is refused unless accompanied by a constructed terminal
    object and verified IsAuth witness (§6).
    """
    if not trace.is_halted:
        return TerminalOutcome(
            status=TerminalStatus.PROPOSAL_ONLY,
            details="Trace has not reached a syntactic halt state."
        )

    if gates is None:
        return TerminalOutcome(
            status=TerminalStatus.NON_AUTHORITY_HALT,
            refusal_reason=RefusalReason.NON_AUTHORITY_TERMINAL,
            details="Computation halted, but no finite descent packet or gate stack was provided."
        )

    passed, reason = gates.evaluate()
    if not passed:
        return TerminalOutcome(
            status=TerminalStatus.REFUSAL,
            refusal_reason=reason,
            details=f"Descent failed gate check: {reason.value if reason else 'unknown'}"
        )

    if terminal_witness is None:
        return TerminalOutcome(
            status=TerminalStatus.CHECKLIST_CERTIFIED,
            details="Trace passed C1–C8 gate checklist; sufficiency to operational authority is refused without terminal IsAuth witness (§6)."
        )

    if terminal_witness.verified_answer != trace.extracted_answer:
        return TerminalOutcome(
            status=TerminalStatus.REFUSAL,
            refusal_reason=RefusalReason.TERMINAL_MISMATCH,
            details=f"Terminal witness verified_answer ({terminal_witness.verified_answer!r}) does not match trace extracted_answer ({trace.extracted_answer!r})."
        )

    return TerminalOutcome(
        status=TerminalStatus.AUTHORITY,
        details="Trace successfully descended through C1–C8 gate stack with verified terminal IsAuth witness."
    )


def detect_counterfeit_descent(
    trace: ProposalTrace,
    residual_defect_mass: Fraction,
    gates: Optional[GateStack] = None,
    terminal_witness: Optional[TerminalWitness] = None,
) -> tuple[bool, TerminalOutcome]:
    """Detect counterfeit descent: surface signs imitating authority with non-zero obstruction.

    Returns (is_counterfeit, outcome).

    Enforces:
    1. Unhalted traces cannot produce authority.
    2. Non-zero residual defect mass is an unconditional refusal (COUNTERFEIT_PACKET if surface signs present, else VERIFIER_REJECTED).
    3. Zero residual defect mass alone without gates yields NON_AUTHORITY_HALT.
    4. Passing gate stack without terminal witness yields CHECKLIST_CERTIFIED.
    5. Only passing gate stack with valid terminal witness produces AUTHORITY.
    """
    if not trace.is_halted:
        return False, TerminalOutcome(
            status=TerminalStatus.PROPOSAL_ONLY,
            details="Trace has not halted; unhalted trace cannot bear authority."
        )

    if isinstance(residual_defect_mass, bool) or not isinstance(residual_defect_mass, (int, Fraction)):
        raise TypeError(
            "residual_defect_mass must be an exact rational (Fraction or int), "
            f"got {type(residual_defect_mass).__name__}"
        )
    if residual_defect_mass < 0:
        raise ValueError(f"residual_defect_mass must be non-negative, got {residual_defect_mass}")

    has_surface_signs = (
        trace.surface_signs.get("has_citations", False)
        or trace.surface_signs.get("has_json_tags", False)
        or trace.surface_signs.get("claims_confidence", False)
    )

    if residual_defect_mass > 0:
        if has_surface_signs:
            return True, TerminalOutcome(
                status=TerminalStatus.REFUSAL,
                refusal_reason=RefusalReason.COUNTERFEIT_PACKET,
                details=f"Surface signs present but residual defect mass is non-zero: {residual_defect_mass}"
            )
        return False, TerminalOutcome(
            status=TerminalStatus.REFUSAL,
            refusal_reason=RefusalReason.VERIFIER_REJECTED,
            details=f"Residual defect mass is non-zero: {residual_defect_mass}; an open obstruction is never authority."
        )

    # residual_defect_mass == 0
    if gates is None:
        return False, TerminalOutcome(
            status=TerminalStatus.NON_AUTHORITY_HALT,
            refusal_reason=RefusalReason.NON_AUTHORITY_TERMINAL,
            details="Zero residual defect alone without verified gate stack does not confer authority."
        )

    passed, reason = gates.evaluate()
    if not passed:
        return True if has_surface_signs else False, TerminalOutcome(
            status=TerminalStatus.REFUSAL,
            refusal_reason=RefusalReason.COUNTERFEIT_PACKET if has_surface_signs else reason,
            details="Failed gate stack."
        )

    if terminal_witness is None:
        return False, TerminalOutcome(
            status=TerminalStatus.CHECKLIST_CERTIFIED,
            details="Zero residual defect and valid C1–C8 gate checklist; operational authority requires terminal IsAuth witness (§6)."
        )

    if terminal_witness.verified_answer != trace.extracted_answer:
        return True, TerminalOutcome(
            status=TerminalStatus.REFUSAL,
            refusal_reason=RefusalReason.TERMINAL_MISMATCH,
            details="Terminal witness does not match extracted answer."
        )

    return False, TerminalOutcome(
        status=TerminalStatus.AUTHORITY,
        details="Valid descent with verified terminal IsAuth witness."
    )


class LGGRObstruction:
    """Models the Primitive-Difference Local Green != Global Red Theorem (Section 4.3).

    Checks whether:
    1. Local dashboard L factors through the zero-difference quotient (L is constant on each equivalence class).
    2. Global verdict G fails to factor through the quotient (G differs on at least one pair of equivalent states).

    Requires exhaustive evaluation over a declared finite carrier X.
    """

    def __init__(
        self,
        zero_relation: Callable[[str, str], bool],
        local_dashboard: Callable[[str], str],
        global_verdict: Callable[[str], str],
        carrier: Optional[list[str]] = None,
    ):
        self.zero_rel = zero_relation
        self.local = local_dashboard
        self.global_v = global_verdict
        self.carrier = list(carrier) if carrier is not None else []

    def compute_equivalence_classes(self, carrier: Optional[list[str]] = None) -> list[list[str]]:
        """Compute connected components of the zero relation on declared carrier."""
        states = list(carrier) if carrier is not None else self.carrier
        classes: list[list[str]] = []
        visited: set[str] = set()

        for s in states:
            if s in visited:
                continue
            comp: list[str] = []
            queue = [s]
            visited.add(s)
            while queue:
                curr = queue.pop(0)
                comp.append(curr)
                for other in states:
                    if other not in visited and (self.zero_rel(curr, other) or self.zero_rel(other, curr)):
                        visited.add(other)
                        queue.append(other)
            classes.append(comp)
        return classes

    def check_local_factorization(self, pairs_or_carrier: Optional[list] = None) -> bool:
        """Check if local dashboard L is constant on every zero-difference equivalence class."""
        if pairs_or_carrier is None:
            pairs_or_carrier = self.carrier

        if pairs_or_carrier and isinstance(pairs_or_carrier[0], tuple):
            for x, y in pairs_or_carrier:
                if self.zero_rel(x, y):
                    if self.local(x) != self.local(y):
                        return False
            return True

        classes = self.compute_equivalence_classes(pairs_or_carrier)
        for comp in classes:
            if len(comp) > 1:
                val0 = self.local(comp[0])
                for other in comp[1:]:
                    if self.local(other) != val0:
                        return False
        return True

    def check_joint_factorization(self, pairs_or_carrier: Optional[list] = None) -> bool:
        """Check if paired dashboard (L, G) factors through zero-difference quotient."""
        if pairs_or_carrier is None:
            pairs_or_carrier = self.carrier

        if pairs_or_carrier and isinstance(pairs_or_carrier[0], tuple):
            for x, y in pairs_or_carrier:
                if self.zero_rel(x, y):
                    if self.local(x) != self.local(y) or self.global_v(x) != self.global_v(y):
                        return False
            return True

        classes = self.compute_equivalence_classes(pairs_or_carrier)
        for comp in classes:
            if len(comp) > 1:
                l0 = self.local(comp[0])
                g0 = self.global_v(comp[0])
                for other in comp[1:]:
                    if self.local(other) != l0 or self.global_v(other) != g0:
                        return False
        return True

    def verify_lggr_obstruction(self, pairs_or_carrier: Optional[list] = None) -> bool:
        """Returns True if Local Green (L factors through quotient) AND Global Red (Joint fails to factor)."""
        local_ok = self.check_local_factorization(pairs_or_carrier)
        joint_ok = self.check_joint_factorization(pairs_or_carrier)
        return local_ok and not joint_ok


@dataclass(frozen=True)
class RefinementSplitWitness:
    """Witness for a necessary boundary refinement split under verdict map G."""
    quotient_class: str
    state_a: str
    state_b: str
    verdict_a: str
    verdict_b: str


@dataclass(frozen=True)
class RefinementResult:
    """Result of minimal verdict-preserving quotient refinement X / ~_*."""
    carrier_size: int
    original_quotient_size: int
    refined_quotient_size: int
    class_increase: int
    splits: list[RefinementSplitWitness]
    refined_classes: list[list[str]]


def compute_minimal_verdict_refinement(
    carrier: list[str],
    quotient_map: Callable[[str], str],
    verdict_map: Callable[[str], str],
) -> RefinementResult:
    """Computes the minimal verdict-preserving refinement X / ~_*.

    Given carrier X, quotient map q: X -> Q, and verdict G: X -> Y:
    x ~_* y <=> q(x) == q(y) and G(x) == G(y).

    Proved properties:
    1. X / ~_* is the coarsest refinement preserving the existing quotient through which G descends.
    2. Exact increase in classes is: |X / ~_*| - |Q| = sum_{u in Q} (|G(q^{-1}(u))| - 1).
    3. Every split has an explicit witness (state_a, state_b) with q(a)==q(b) but G(a)!=G(b).
    """
    fibers: dict[str, list[str]] = {}
    for x in carrier:
        u = quotient_map(x)
        fibers.setdefault(u, []).append(x)

    original_q_size = len(fibers)
    refined_classes: list[list[str]] = []
    splits: list[RefinementSplitWitness] = []
    total_class_increase = 0

    for u, fiber in fibers.items():
        by_verdict: dict[str, list[str]] = {}
        for x in fiber:
            v = verdict_map(x)
            by_verdict.setdefault(v, []).append(x)

        num_subclasses = len(by_verdict)
        increase_for_u = num_subclasses - 1
        total_class_increase += increase_for_u

        if num_subclasses > 1:
            verdicts = list(by_verdict.keys())
            v_a = verdicts[0]
            v_b = verdicts[1]
            state_a = by_verdict[v_a][0]
            state_b = by_verdict[v_b][0]
            splits.append(
                RefinementSplitWitness(
                    quotient_class=u,
                    state_a=state_a,
                    state_b=state_b,
                    verdict_a=v_a,
                    verdict_b=v_b,
                )
            )

        for sub_class in by_verdict.values():
            refined_classes.append(sub_class)

    return RefinementResult(
        carrier_size=len(carrier),
        original_quotient_size=original_q_size,
        refined_quotient_size=len(refined_classes),
        class_increase=total_class_increase,
        splits=splits,
        refined_classes=refined_classes,
    )

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/code/tests/test_finite_authority.py.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/code/tests/test_finite_authority.py`
- sha256: `ffed33c0f5c9a5be72cbc7d84a6529f63a7f07390c9804ddcdb05eb561923b0e`
- words: 1127

```python
"""Unit tests for Finite Authority and Non-Terminal Computation."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_finite_authority_core import (
    EvaluatedPathKernel,
    GateStack,
    LGGRObstruction,
    ProposalTrace,
    RefusalReason,
    TerminalOutcome,
    TerminalStatus,
    TerminalWitness,
    compute_minimal_verdict_refinement,
    detect_counterfeit_descent,
    evaluate_halted_trace,
)


def test_epk_exact_rational_and_exponential_computation():
    t1 = ProposalTrace(
        trace_id="gamma_1",
        input_claim="x",
        extracted_answer="y",
        proposal_probability=Fraction(6, 10),
        cost=Fraction(1),
        residual_risk=Fraction(0),
    )
    t2 = ProposalTrace(
        trace_id="gamma_2",
        input_claim="x",
        extracted_answer="y",
        proposal_probability=Fraction(4, 10),
        cost=Fraction(2),
        residual_risk=Fraction(1),
    )

    epk = EvaluatedPathKernel(cost_sensitivity=Fraction(1), risk_sensitivity=Fraction(1))

    # 1. Exact rational Pade surrogate:
    # t1 discount = 1 / (1 + 1 + 0) = 1/2. Mass = 6/10 * 1/2 = 3/10
    # t2 discount = 1 / (1 + 2 + 1) = 1/4. Mass = 4/10 * 1/4 = 1/10
    # Total = 4/10 = 2/5 = 0.4
    rational_mass = epk.compute_rational_kernel([t1, t2], evaluator=lambda t: True)
    assert rational_mass == Fraction(2, 5)

    # 2. Continuous exponential kernel:
    # t1: 0.6 * exp(-1) = 0.2207276647...
    # t2: 0.4 * exp(-(2+1)) = 0.4 * exp(-3) = 0.019914827...
    # Total = 0.24064249...
    exp_mass = epk.compute_exponential_kernel([t1, t2], evaluator=lambda t: True)
    assert pytest.approx(0.24064249, rel=1e-5) == exp_mass

    # Filtering works on both
    filtered_rat = epk.compute_rational_kernel([t1, t2], evaluator=lambda t: t.trace_id == "gamma_1")
    assert filtered_rat == Fraction(3, 10)

    filtered_exp = epk.compute_exponential_kernel([t1, t2], evaluator=lambda t: t.trace_id == "gamma_1")
    assert pytest.approx(float(Fraction(6, 10)) * math.exp(-1), rel=1e-5) == filtered_exp


def test_epk_input_validation_rejects_negative_and_floats():
    # Negative cost
    with pytest.raises(ValueError):
        ProposalTrace(
            trace_id="g",
            input_claim="x",
            extracted_answer="y",
            proposal_probability=Fraction(1, 2),
            cost=Fraction(-1),
        )

    # Negative residual risk
    with pytest.raises(ValueError):
        ProposalTrace(
            trace_id="g",
            input_claim="x",
            extracted_answer="y",
            proposal_probability=Fraction(1, 2),
            residual_risk=Fraction(-1),
        )

    # Float rejection on exact rational fields
    with pytest.raises(TypeError):
        ProposalTrace(
            trace_id="g",
            input_claim="x",
            extracted_answer="y",
            proposal_probability=0.5,  # type: ignore[arg-type]
        )

    # Negative sensitivities
    with pytest.raises(ValueError):
        EvaluatedPathKernel(cost_sensitivity=Fraction(-1))
    with pytest.raises(ValueError):
        EvaluatedPathKernel(risk_sensitivity=Fraction(-1))


def test_gate_stack_schema_and_boolean_enforcement():
    all_passing = GateStack(
        c1_proposal_generated=True,
        c2_parseable_output=True,
        c3_canonicalization_succeeds=True,
        c4_verifier_accepts=True,
        c5_unique_answer_fiber=True,
        c6_replay_confirms=True,
        c7_leakage_provenance_clean=True,
        c8_terminal_gate_accepts=True,
    )
    passed, reason = all_passing.evaluate()
    assert passed is True
    assert reason is None

    # Test each gate failure mapping
    failing_c3 = GateStack(True, True, False, True, True, True, True, True)
    assert failing_c3.evaluate() == (False, RefusalReason.CANONICALIZER_FAILURE)

    failing_c5 = GateStack(True, True, True, True, False, True, True, True)
    assert failing_c5.evaluate() == (False, RefusalReason.AMBIGUOUS_ANSWER_FIBER)

    failing_c7 = GateStack(True, True, True, True, True, True, False, True)
    assert failing_c7.evaluate() == (False, RefusalReason.LEAKAGE_DETECTED)

    # String truthiness rejection: GateStack(*['False']*8) MUST raise TypeError
    with pytest.raises(TypeError):
        GateStack(*["False"] * 8)  # type: ignore[arg-type]


def test_halting_does_not_imply_authority_and_checklist_scoping():
    trace = ProposalTrace(
        trace_id="turing_halt_01",
        input_claim="TM_INPUT",
        extracted_answer="TM_OUTPUT",
        proposal_probability=Fraction(1),
        is_halted=True,
    )

    valid_gates = GateStack(
        c1_proposal_generated=True,
        c2_parseable_output=True,
        c3_canonicalization_succeeds=True,
        c4_verifier_accepts=True,
        c5_unique_answer_fiber=True,
        c6_replay_confirms=True,
        c7_leakage_provenance_clean=True,
        c8_terminal_gate_accepts=True,
    )

    # 1. Halting without gates -> NON_AUTHORITY_HALT
    outcome_no_gates = evaluate_halted_trace(trace, gates=None)
    assert outcome_no_gates.status == TerminalStatus.NON_AUTHORITY_HALT
    assert outcome_no_gates.refusal_reason == RefusalReason.NON_AUTHORITY_TERMINAL

    # 2. Halting with passing gates but NO terminal witness -> CHECKLIST_CERTIFIED (not AUTHORITY!)
    outcome_checklist = evaluate_halted_trace(trace, gates=valid_gates, terminal_witness=None)
    assert outcome_checklist.status == TerminalStatus.CHECKLIST_CERTIFIED
    assert "sufficiency to operational authority is refused" in outcome_checklist.details

    # 3. Halting with passing gates AND verified terminal witness -> AUTHORITY
    auth_witness = TerminalWitness(
        terminal_id="term_01",
        is_auth_proof="proof_is_auth_turing_01",
        verified_answer="TM_OUTPUT",
    )
    outcome_auth = evaluate_halted_trace(trace, gates=valid_gates, terminal_witness=auth_witness)
    assert outcome_auth.status == TerminalStatus.AUTHORITY

    # 4. Terminal witness answer mismatch -> REFUSAL (TERMINAL_MISMATCH)
    mismatched_witness = TerminalWitness(
        terminal_id="term_01",
        is_auth_proof="proof_is_auth_turing_01",
        verified_answer="DIFFERENT_ANSWER",
    )
    outcome_mismatch = evaluate_halted_trace(trace, gates=valid_gates, terminal_witness=mismatched_witness)
    assert outcome_mismatch.status == TerminalStatus.REFUSAL
    assert outcome_mismatch.refusal_reason == RefusalReason.TERMINAL_MISMATCH

    # 5. Un-halted trace -> PROPOSAL_ONLY
    unhalted = ProposalTrace(
        trace_id="running_01",
        input_claim="x",
        extracted_answer="y",
        proposal_probability=Fraction(1, 2),
        is_halted=False,
    )
    assert evaluate_halted_trace(unhalted, gates=valid_gates).status == TerminalStatus.PROPOSAL_ONLY


def test_counterfeit_descent_detection_and_missing_evidence_safeguards():
    counterfeit_trace = ProposalTrace(
        trace_id="llm_fake_cert",
        input_claim="Prove Theorem X",
        extracted_answer="Verified by Q.E.D.",
        proposal_probability=Fraction(99, 100),
        surface_signs={"has_citations": True, "has_json_tags": True, "claims_confidence": True},
    )

    # 1. Non-zero residual defect mass with surface signs -> COUNTERFEIT_PACKET
    is_counterfeit, outcome = detect_counterfeit_descent(
        trace=counterfeit_trace,
        residual_defect_mass=Fraction(1, 10),
    )
    assert is_counterfeit is True
    assert outcome.status == TerminalStatus.REFUSAL
    assert outcome.refusal_reason == RefusalReason.COUNTERFEIT_PACKET

    # 2. Non-zero residual defect mass without surface signs -> VERIFIER_REJECTED
    plain_trace = ProposalTrace(
        trace_id="plain",
        input_claim="x",
        extracted_answer="y",
        proposal_probability=Fraction(1),
        surface_signs={},
    )
    is_counterfeit, outcome = detect_counterfeit_descent(
        trace=plain_trace,
        residual_defect_mass=Fraction(1, 10),
    )
    assert is_counterfeit is False
    assert outcome.status == TerminalStatus.REFUSAL
    assert outcome.refusal_reason == RefusalReason.VERIFIER_REJECTED

    # 3. Reviewer probe: detect_counterfeit_descent(trace, 0) without gates must NOT return AUTHORITY!
    unhalted_bad = ProposalTrace(
        trace_id="bad_unhalted",
        input_claim="compute 2+2",
        extracted_answer="5",  # Incorrect answer
        proposal_probability=Fraction(1),
        is_halted=False,       # Unhalted
    )
    _, outcome_unhalted = detect_counterfeit_descent(unhalted_bad, residual_defect_mass=Fraction(0))
    assert outcome_unhalted.status == TerminalStatus.PROPOSAL_ONLY

    # Halted trace with 0 residual but no gates -> NON_AUTHORITY_HALT (not AUTHORITY)
    halted_plain = ProposalTrace(
        trace_id="halted_plain",
        input_claim="compute 2+2",
        extracted_answer="4",
        proposal_probability=Fraction(1),
        is_halted=True,
    )
    _, outcome_no_gates = detect_counterfeit_descent(halted_plain, residual_defect_mass=Fraction(0), gates=None)
    assert outcome_no_gates.status == TerminalStatus.NON_AUTHORITY_HALT

    # 4. Halted trace with 0 residual and passing gates, but NO witness -> CHECKLIST_CERTIFIED (not AUTHORITY)
    all_passing = GateStack(True, True, True, True, True, True, True, True)
    _, outcome_checklist = detect_counterfeit_descent(
        halted_plain,
        residual_defect_mass=Fraction(0),
        gates=all_passing,
        terminal_witness=None,
    )
    assert outcome_checklist.status == TerminalStatus.CHECKLIST_CERTIFIED

    # 5. Halted trace with 0 residual, passing gates, AND verified witness -> AUTHORITY
    valid_witness = TerminalWitness("t_2plus2", "proof_arith_4", "4")
    _, outcome_auth = detect_counterfeit_descent(
        halted_plain,
        residual_defect_mass=Fraction(0),
        gates=all_passing,
        terminal_witness=valid_witness,
    )
    assert outcome_auth.status == TerminalStatus.AUTHORITY


def test_lggr_quotient_obstruction_exhaustive_carrier_and_counterexample():
    # 1. Standard valid LGGR setup on carrier:
    carrier_valid = ["state_0", "state_1"]
    zero_rel = lambda x, y: (x, y) in [("state_0", "state_1"), ("state_1", "state_0"), ("state_0", "state_0"), ("state_1", "state_1")]
    local_dashboard = lambda s: "GREEN"
    global_verdict = lambda s: "PASS" if s == "state_0" else "FAIL"

    lggr_valid = LGGRObstruction(
        zero_relation=zero_rel,
        local_dashboard=local_dashboard,
        global_verdict=global_verdict,
        carrier=carrier_valid,
    )
    assert lggr_valid.check_local_factorization() is True
    assert lggr_valid.check_joint_factorization() is False
    assert lggr_valid.verify_lggr_obstruction() is True

    # 2. Reviewer probe: three mutually equivalent states with local GREEN, GREEN, RED
    # Carrier = [s0, s1, s2]
    # zero_rel: all three are mutually equivalent (single class)
    # L(s0)=GREEN, L(s1)=GREEN, L(s2)=RED
    # G(s0)=PASS, G(s1)=FAIL, G(s2)=PASS
    carrier_probe = ["s0", "s1", "s2"]
    probe_zero_rel = lambda x, y: True  # All three are in the same class
    probe_local = lambda s: "RED" if s == "s2" else "GREEN"
    probe_global = lambda s: "FAIL" if s == "s1" else "PASS"

    lggr_probe = LGGRObstruction(
        zero_relation=probe_zero_rel,
        local_dashboard=probe_local,
        global_verdict=probe_global,
        carrier=carrier_probe,
    )

    # Local dashboard FAILS to factor on the class {s0, s1, s2} because L(s0) != L(s2)
    assert lggr_probe.check_local_factorization() is False
    # LGGR obstruction MUST be False (Local Green is rejected!)
    assert lggr_probe.verify_lggr_obstruction() is False


def test_minimal_verdict_refinement_derivation():
    # Carrier X = {x0, x1, x2, x3, x4}
    carrier = ["x0", "x1", "x2", "x3", "x4"]

    # Initial quotient map q partitions into 2 classes:
    # q(x0) = q(x1) = q(x2) = "Q0"
    # q(x3) = q(x4) = "Q1"
    quotient_map = lambda s: "Q0" if s in ["x0", "x1", "x2"] else "Q1"

    # Global verdict map G:
    # On Q0: G(x0)="PASS", G(x1)="FAIL", G(x2)="PASS" (2 distinct verdicts: split!)
    # On Q1: G(x3)="OK", G(x4)="OK" (1 distinct verdict: no split)
    def verdict_map(s: str) -> str:
        if s == "x0":
            return "PASS"
        if s == "x1":
            return "FAIL"
        if s == "x2":
            return "PASS"
        return "OK"

    result = compute_minimal_verdict_refinement(carrier, quotient_map, verdict_map)

    assert result.carrier_size == 5
    assert result.original_quotient_size == 2
    # Q0 splits into 2 classes ({x0, x2} and {x1}); Q1 remains 1 class ({x3, x4})
    # Refined quotient size = 3
    assert result.refined_quotient_size == 3
    # Class increase = sum_{u in Q} (|G(q^{-1}(u))| - 1) = (2 - 1) + (1 - 1) = 1
    assert result.class_increase == 1

    # Check split witness
    assert len(result.splits) == 1
    witness = result.splits[0]
    assert witness.quotient_class == "Q0"
    assert witness.state_a in ["x0", "x2"]
    assert witness.state_b == "x1"
    assert witness.verdict_a != witness.verdict_b

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/Census.lean`
- sha256: `99220749ea671875e9832af562a39413c5ddeec9a97b427297fc5afead089c69`
- words: 88

```lean
import FiniteAuthority

open FiniteAuthority

#print axioms allB_false
#print axioms allB_mem
#print axioms mem_rangePairs
#print axioms beq_false_ne
#print axioms beq_true_eq
#print axioms lggr_has_global_split
#print axioms two_point_lggr
#print axioms two_point_has_split
#print axioms three_point_not_lggr
#print axioms distinct_pos
#print axioms sum_sub_one
#print axioms increase_formula
#print axioms demo_fibers_nonempty
#print axioms demo_increase
#print axioms demo_refined
#print axioms demo_formula
#print axioms demo_split_verdicts
#print axioms halt_alone_not_authority
#print axioms gates_without_witness_not_authority
#print axioms gates_and_witness_authority
#print axioms witness_mismatch_refuses
#print axioms unhalted_is_proposal
#print axioms residual_surface_counterfeit
#print axioms residual_plain_refuses
#print axioms zero_residual_no_gates
#print axioms zero_residual_gates_checklist
#print axioms zero_residual_witness_authority
#print axioms unhalted_counterfeit_is_proposal

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/FiniteAuthority.lean.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/FiniteAuthority.lean`
- sha256: `9dcc2a4e73620c8946b309e3a862f33f13a7f1f32c640afe0fa7bca19db4cc93`
- words: 1803

```lean
namespace FiniteAuthority

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: as => p a && allB p as

def anyB {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | a :: as => p a || anyB p as

theorem allB_false {α : Type} (p : α → Bool) (l : List α) (h : allB p l = false) :
    ∃ a, a ∈ l ∧ p a = false := by
  induction l with
  | nil => simp [allB] at h
  | cons a as ih =>
    simp only [allB] at h
    cases hp : p a with
    | false => exact ⟨a, List.Mem.head as, hp⟩
    | true =>
      have hrest : allB p as = false := by simpa [hp] using h
      obtain ⟨b, hb, pb⟩ := ih hrest
      exact ⟨b, List.mem_cons_of_mem a hb, pb⟩

def rangePairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

theorem mem_rangePairs {n i j : Nat} (h : (i, j) ∈ rangePairs n) : i < n ∧ j < n := by
  simp only [rangePairs, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ⟨a, ha, b, hb, heq⟩
  cases heq
  exact ⟨ha, hb⟩

inductive Color where
  | green
  | red
  deriving DecidableEq, Repr

inductive Verdict where
  | pass
  | fail
  deriving DecidableEq, Repr

def symRel (edges : List (Nat × Nat)) (i j : Nat) : Bool :=
  i == j || edges.contains (i, j) || edges.contains (j, i)

def closeStep (rel : Nat → Nat → Bool) (k : Nat) : Nat → Nat → Bool :=
  fun i j => rel i j || (rel i k && rel k j)

def warshall : Nat → (Nat → Nat → Bool) → Nat → Nat → Bool
  | 0, rel => rel
  | n + 1, rel => closeStep (warshall n rel) n

def localOk (rel : Nat → Nat → Bool) (color : Nat → Color) (n : Nat) : Bool :=
  allB (fun p => !rel p.1 p.2 || color p.1 == color p.2) (rangePairs n)

def jointOk (rel : Nat → Nat → Bool) (color : Nat → Color) (verdict : Nat → Verdict) (n : Nat) : Bool :=
  allB (fun p => !rel p.1 p.2 || (color p.1 == color p.2 && verdict p.1 == verdict p.2)) (rangePairs n)

def lggr (rel : Nat → Nat → Bool) (color : Nat → Color) (verdict : Nat → Verdict) (n : Nat) : Bool :=
  localOk rel color n && !jointOk rel color verdict n

theorem allB_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α) (a : α), a ∈ l → allB p l = true → p a = true
  | [], _, hm, _ => by simp at hm
  | b :: bs, a, hm, h => by
    simp only [allB] at h
    have hhead : p b = true := by
      cases hp : p b with
      | true => rfl
      | false => simp [hp] at h
    have htail : allB p bs = true := by simpa [hhead] using h
    cases List.mem_cons.mp hm with
    | inl heq =>
      subst heq
      exact hhead
    | inr hmem =>
      exact allB_mem p bs a hmem htail

theorem beq_false_ne {α : Type} [DecidableEq α] {a b : α} (h : ((a == b) = false)) : a ≠ b := by
  intro hab
  cases hab
  simp at h

theorem beq_true_eq {α : Type} [DecidableEq α] {a b : α} (h : ((a == b) = true)) : a = b :=
  of_decide_eq_true h

theorem lggr_has_global_split
    (rel : Nat → Nat → Bool) (color : Nat → Color) (verdict : Nat → Verdict) (n : Nat)
    (h : lggr rel color verdict n = true) :
    ∃ i j, i < n ∧ j < n ∧ rel i j = true ∧ color i = color j ∧ verdict i ≠ verdict j := by
  have hLocal : localOk rel color n = true := by
    cases hloc : localOk rel color n with
    | false => simp [lggr, hloc] at h
    | true => rfl
  have hJoint : jointOk rel color verdict n = false := by
    cases hjoint : jointOk rel color verdict n with
    | true => simp [lggr, hLocal, hjoint] at h
    | false => rfl
  have hAll : allB (fun p => !rel p.1 p.2 || (color p.1 == color p.2 && verdict p.1 == verdict p.2)) (rangePairs n) = false := by
    simpa [jointOk] using hJoint
  obtain ⟨p, hp, hpred⟩ := allB_false _ (rangePairs n) hAll
  have hbounds := mem_rangePairs hp
  have hLocalAll :
      allB (fun q => !rel q.1 q.2 || color q.1 == color q.2) (rangePairs n) = true := by
    simpa [localOk] using hLocal
  have hlocalP : (!rel p.1 p.2 || color p.1 == color p.2) = true :=
    allB_mem (fun q => !rel q.1 q.2 || color q.1 == color q.2) (rangePairs n) p hp hLocalAll
  cases hr : rel p.1 p.2 with
  | false => simp [hr] at hpred
  | true =>
    cases hc : color p.1 == color p.2 with
    | false => simp [hr, hc] at hlocalP
    | true =>
      cases hv : verdict p.1 == verdict p.2 with
      | true => simp [hr, hc, hv] at hpred
      | false =>
        exact ⟨p.1, p.2, hbounds.1, hbounds.2, hr, beq_true_eq hc, beq_false_ne hv⟩

def twoRel : Nat → Nat → Bool := warshall 2 (symRel [(0, 1)])

def twoColor : Nat → Color
  | _ => Color.green

def twoVerdict : Nat → Verdict
  | 0 => Verdict.pass
  | _ => Verdict.fail

theorem two_point_lggr : lggr twoRel twoColor twoVerdict 2 = true := by
  decide

theorem two_point_has_split :
    anyB (fun p => twoRel p.1 p.2 && twoVerdict p.1 != twoVerdict p.2) (rangePairs 2) = true := by
  decide

def threeRel : Nat → Nat → Bool := fun _ _ => true

def threeColor : Nat → Color
  | 2 => Color.red
  | _ => Color.green

def threeVerdict : Nat → Verdict
  | 1 => Verdict.fail
  | _ => Verdict.pass

theorem three_point_not_lggr : lggr threeRel threeColor threeVerdict 3 = false := by
  decide

def countNew (seen : List Nat) : List Nat → Nat
  | [] => 0
  | a :: as =>
    match seen.contains a with
    | true => countNew seen as
    | false => countNew (a :: seen) as + 1

def distinctCount (l : List Nat) : Nat := countNew [] l

theorem distinct_pos (l : List Nat) (h : l ≠ []) : 0 < distinctCount l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as =>
    have hempty : ([] : List Nat).contains a = false := by
      unfold List.contains
      rfl
    have hstep : distinctCount (a :: as) = countNew [a] as + 1 := by
      simp only [distinctCount, countNew, hempty]
    omega

theorem sum_sub_one (ds : List Nat) (h : ∀ d ∈ ds, 1 ≤ d) :
    ds.sum = ds.length + (ds.map (· - 1)).sum := by
  induction ds with
  | nil => simp
  | cons d rest ih =>
    have hd : 1 ≤ d := h d (List.Mem.head rest)
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => h x (List.mem_cons_of_mem d hx)
    have ih' := ih hrest
    simp only [List.sum_cons, List.length_cons, List.map_cons, List.sum_cons]
    have hcancel : d - 1 + 1 = d := Nat.sub_add_cancel hd
    omega

def refinedSize (fibers : List (List Nat)) : Nat :=
  (fibers.map distinctCount).sum

def classIncrease (fibers : List (List Nat)) : Nat :=
  ((fibers.map distinctCount).map (· - 1)).sum

theorem increase_formula (fibers : List (List Nat)) (h : ∀ f ∈ fibers, f ≠ []) :
    refinedSize fibers = fibers.length + classIncrease fibers := by
  let ds := fibers.map distinctCount
  have hcounts : ∀ d ∈ ds, 1 ≤ d := by
    intro d hd
    simp only [ds, List.mem_map] at hd
    rcases hd with ⟨f, hf, rfl⟩
    exact Nat.succ_le_of_lt (distinct_pos f (h f hf))
  have hsum := sum_sub_one ds hcounts
  calc
    refinedSize fibers = ds.sum := by simp [refinedSize, ds]
    _ = ds.length + (ds.map (· - 1)).sum := hsum
    _ = fibers.length + classIncrease fibers := by simp [ds, classIncrease]

def demoFibers : List (List Nat) := [[0, 1, 0], [2, 2]]

theorem demo_fibers_nonempty : ∀ f ∈ demoFibers, f ≠ [] := by
  decide

theorem demo_increase : classIncrease demoFibers = 1 := by
  decide

theorem demo_refined : refinedSize demoFibers = 3 := by
  decide

theorem demo_formula : refinedSize demoFibers = demoFibers.length + classIncrease demoFibers :=
  increase_formula demoFibers demo_fibers_nonempty

theorem demo_split_verdicts : ∃ u v, u ∈ [0, 1, 0] ∧ v ∈ [0, 1, 0] ∧ u ≠ v :=
  ⟨0, 1, by simp, by simp, by decide⟩

inductive HaltStatus where
  | authority
  | checklistCertified
  | refusal
  | nonAuthorityHalt
  | proposalOnly
  deriving DecidableEq, Repr

def evalHalt (halted : Bool) (gatesPassed : Option Bool) (witnessOk : Option Bool) : HaltStatus :=
  if !halted then HaltStatus.proposalOnly
  else
    match gatesPassed with
    | none => HaltStatus.nonAuthorityHalt
    | some false => HaltStatus.refusal
    | some true =>
      match witnessOk with
      | none => HaltStatus.checklistCertified
      | some false => HaltStatus.refusal
      | some true => HaltStatus.authority

theorem halt_alone_not_authority :
    evalHalt true none none = HaltStatus.nonAuthorityHalt := rfl

theorem gates_without_witness_not_authority :
    evalHalt true (some true) none = HaltStatus.checklistCertified := rfl

theorem gates_and_witness_authority :
    evalHalt true (some true) (some true) = HaltStatus.authority := rfl

theorem witness_mismatch_refuses :
    evalHalt true (some true) (some false) = HaltStatus.refusal := rfl

theorem unhalted_is_proposal :
    evalHalt false (some true) (some true) = HaltStatus.proposalOnly := rfl

inductive CounterfeitStatus where
  | counterfeitRefusal
  | verifierRefusal
  | nonAuthorityHalt
  | proposalOnly
  | checklistCertified
  | authority
  | gateRefusal
  deriving DecidableEq, Repr

def evalCounterfeit
    (halted residualPos surface : Bool)
    (gatesPassed : Option Bool)
    (witnessOk : Option Bool) : CounterfeitStatus :=
  if !halted then CounterfeitStatus.proposalOnly
  else if residualPos then
    if surface then CounterfeitStatus.counterfeitRefusal else CounterfeitStatus.verifierRefusal
  else
    match gatesPassed with
    | none => CounterfeitStatus.nonAuthorityHalt
    | some false =>
      if surface then CounterfeitStatus.counterfeitRefusal else CounterfeitStatus.gateRefusal
    | some true =>
      match witnessOk with
      | none => CounterfeitStatus.checklistCertified
      | some false => CounterfeitStatus.counterfeitRefusal
      | some true => CounterfeitStatus.authority

theorem residual_surface_counterfeit :
    evalCounterfeit true true true none none = CounterfeitStatus.counterfeitRefusal := rfl

theorem residual_plain_refuses :
    evalCounterfeit true true false none none = CounterfeitStatus.verifierRefusal := rfl

theorem zero_residual_no_gates :
    evalCounterfeit true false false none none = CounterfeitStatus.nonAuthorityHalt := rfl

theorem zero_residual_gates_checklist :
    evalCounterfeit true false false (some true) none = CounterfeitStatus.checklistCertified := rfl

theorem zero_residual_witness_authority :
    evalCounterfeit true false false (some true) (some true) = CounterfeitStatus.authority := rfl

theorem unhalted_counterfeit_is_proposal :
    evalCounterfeit false false false none none = CounterfeitStatus.proposalOnly := rfl

end FiniteAuthority

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/lakefile.lean`
- sha256: `5ac8aa50614c454c4ac9a453a0cd0645dc94e9ca4c48245396601b9a6184259c`
- words: 22

```lean
import Lake
open Lake DSL

package «finite_authority» where
  version := v!"0.1.0"

@[default_target]
lean_lib «FiniteAuthority» where
  srcDir := "."
  roots := #[`FiniteAuthority, `Census]

```
