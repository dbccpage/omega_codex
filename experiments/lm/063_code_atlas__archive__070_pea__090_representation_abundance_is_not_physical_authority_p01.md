# code bundle for atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority

Part 1. Unique sources: 15.

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/verify_deposit.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/verify_deposit.py`
- sha256: `00af975cd9ff3df32a513d6124b0583f357f2f1a7c4f577e5f2d9863a07b0ced`
- words: 1077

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
import os
import re
import runpy
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "code"))
from deposit_paths import read_manifest, safe_path, walk_files

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "dist",
    "build",
    "htmlcov",
    "dev_rips",
    "rt",
    "target",
    "b",
    "scratch",
    "_support",
    "evidence",
    "reconstruction_v1",
}
EXCLUDED_NAMES = {"SHA256SUMS", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep"}
EXCLUDED_SUFFIXES = {".zip", ".pyc", ".pyo", ".tmp"}

REQUIRED_PATTERNS = (
    "*_monograph.md",
    "*_change_log.md",
    "*_claim_ledger.md",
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

AXIOM_WHITELIST = frozenset({"Quot.sound", "propext", "Classical.choice"})
EXPECTED_DECLARATIONS = frozenset(
    {
        "observation_decision_agrees",
        "plenitude_inflation",
        "cycle_coboundary_holonomy_zero",
        "false_green_holonomy",
        "false_green_local",
        "cycle_defect_bound",
        "sharp_cycle_attains",
        "unique_acceptance_breaks",
    }
)
validate_archive = runpy.run_path(str(ROOT / "tools/rebuild_release.py"))["validate"]


def capture_release_state() -> dict[str, str]:
    """Revalidate payload, regular controls and the selected complete ZIP bytes."""
    errors = check_manifest(ROOT / "SHA256SUMS")
    errors.extend(validate_archive(ROOT))
    if errors:
        raise ValueError("Release integrity: " + "; ".join(errors))
    paths = walk_files(ROOT, EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES)
    paths += [ROOT / "SHA256SUMS", *ROOT.glob("*.zip")]
    state = {}
    for path in paths:
        relative = path.relative_to(ROOT).as_posix()
        safe_path(ROOT, relative)
        if not stat.S_ISREG(path.lstat().st_mode):
            raise ValueError(f"Nonregular release control: {relative}")
        state[relative] = sha256_of(path)
    return state


def run_preserving_release(command: list[str], **kwargs) -> subprocess.CompletedProcess:
    before = capture_release_state()
    try:
        result = subprocess.run(command, check=False, **kwargs)
    finally:
        after = capture_release_state()
        if before != after:
            raise ValueError("Release bytes or membership changed during subprocess.")
    return result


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
                        p
                        for p in ROOT.glob("*.md")
                        if p.name.lower() not in ("readme.md", "review_scope.md")
                        and not p.name.endswith(
                            (
                                "_change_log.md",
                                "_claim_ledger.md",
                                "_supplement.md",
                                "supplement.md",
                            )
                        )
                    ]
                if pattern == "*_change_log.md" and not matches:
                    matches = list(ROOT.glob("paper_change_log.md"))
                if pattern == "*_claim_ledger.md" and not matches:
                    matches = list(ROOT.glob("paper_claim_ledger.md"))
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
            if (
                not target.startswith("code/tests/test_")
                or path.suffix != ".py"
                or not path.is_file()
            ):
                raise ValueError(f"Invalid test target: {target}")
            env = dict(
                os.environ,
                PYTHONDONTWRITEBYTECODE="1",
                PYTEST_DISABLE_PLUGIN_AUTOLOAD="1",
                PYTHONPATH=str(ROOT / "code"),
            )
            with tempfile.TemporaryDirectory(prefix="representation-tests-") as temp:
                result = run_preserving_release(
                    [sys.executable, "-m", "pytest", target, "-q", "--basetemp", temp],
                    env=env,
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    timeout=180,
                )
            if not result.returncode:
                print(result.stdout.strip())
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
    if not (lean_dir / "Census.lean").is_file():
        return ["Missing mandatory lean4/Census.lean"]

    def source_state(directory: Path) -> dict[str, str]:
        return {
            path.relative_to(directory).as_posix(): sha256_of(path)
            for path in walk_files(directory, EXCLUDED_DIRS, set(), EXCLUDED_SUFFIXES)
        }

    expected_sources = source_state(lean_dir)
    with tempfile.TemporaryDirectory(prefix="repr-lean-") as raw_temp:
        work = Path(raw_temp) / "lean4"
        shutil.copytree(lean_dir, work, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        if source_state(work) != expected_sources:
            return ["Copied Lean sources differ from release sources"]

        def run_lean(command: list[str]) -> subprocess.CompletedProcess:
            try:
                return run_preserving_release(
                    command,
                    cwd=str(work),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    timeout=60,
                )
            finally:
                if source_state(work) != expected_sources:
                    raise ValueError("Copied Lean sources changed during compilation.")

        build_result = run_lean(["lake", "build"])
        if build_result.returncode:
            return [f"lake build failed:\n{build_result.stdout}\n{build_result.stderr}"]
        census_result = run_lean(["lake", "env", "lean", "Census.lean"])
        if census_result.returncode:
            return [f"axiom census failed:\n{census_result.stdout}\n{census_result.stderr}"]

    found = set()
    for line in census_result.stdout.splitlines():
        match = re.fullmatch(
            r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line.strip()
        )
        if match is None:
            continue
        declaration, axioms = match.groups()
        if declaration in found:
            errors.append(f"Duplicate census declaration: {declaration}")
        found.add(declaration)
        for axiom in (axioms or "").split(","):
            if axiom.strip() and axiom.strip() not in AXIOM_WHITELIST:
                errors.append(f"Unauthorized axiom dependency: {axiom.strip()}")
    if found != EXPECTED_DECLARATIONS:
        errors.append(
            f"Census inventory mismatch: expected {sorted(EXPECTED_DECLARATIONS)}, got {sorted(found)}"
        )

    return errors


def main() -> int:
    sys.stdout.reconfigure(errors="backslashreplace")
    sys.stderr.reconfigure(errors="backslashreplace")
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument(
        "--lean", action="store_true", help="Run Lean verification and axiom audit."
    )
    parser.add_argument(
        "--test", action="append", default=[], help="Named test file; repeat as needed."
    )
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

    try:
        capture_release_state()
    except (OSError, UnicodeError, ValueError) as error:
        print(f"FAIL: {error}")
        return 1
    print("OK: manifests, two-way sweep and canonical ZIP passed.")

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
        except (OSError, UnicodeError, ValueError, subprocess.TimeoutExpired) as error:
            lean_errors = [f"Lean verification did not complete: {error}"]
        all_errors.extend(lean_errors)
        if lean_errors:
            print("FAIL: Lean checks failed.")
            for err in lean_errors:
                print(f"  - {err}")
        else:
            print("OK: eight supporting Lean components and their axiom census verified.")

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

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/deposit_paths.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/deposit_paths.py`
- sha256: `d25f89869ba386966b6c3dd425a40962446763bf08d6129ced3c75c79d707939`
- words: 466

```python
"""Fail-closed paths shared by deposit verification, manifests and ZIP assembly."""

from __future__ import annotations

import hashlib
import os
import re
import stat
from pathlib import Path, PurePosixPath


def _link(path: Path) -> bool:
    try:
        metadata = path.lstat()
    except FileNotFoundError:
        return False
    return stat.S_ISLNK(metadata.st_mode) or bool(
        getattr(metadata, "st_file_attributes", 0) & 0x400
    )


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


def _register_path(seen: dict[str, tuple[str, bool]], relative: str) -> None:
    """Reject file/directory and ancestor casing conflicts across components."""
    parts = PurePosixPath(relative).parts
    for index in range(1, len(parts) + 1):
        spelling = "/".join(parts[:index])
        is_file = index == len(parts)
        key = spelling.casefold()
        previous = seen.get(key)
        if previous is not None and (previous != (spelling, is_file) or is_file):
            raise ValueError(f"case-colliding deposit path: {relative}")
        seen[key] = (spelling, is_file)


def _walk_error(error: OSError) -> None:
    raise error


def walk_files(
    root: Path, excluded_dirs: set[str], excluded_names: set[str], excluded_suffixes: set[str]
) -> list[Path]:
    safe_path(root, "__root_check__")
    files: list[Path] = []
    seen: dict[str, tuple[str, bool]] = {}
    for directory, dirs, names in os.walk(root, followlinks=False, onerror=_walk_error):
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
            _register_path(seen, relative)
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
    if not stat.S_ISREG(manifest.lstat().st_mode):
        raise ValueError(f"nonregular manifest control: {manifest.name}")
    entries: list[tuple[str, str]] = []
    seen: dict[str, tuple[str, bool]] = {}
    for number, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        match = re.fullmatch(r"([a-fA-F0-9]{64})  (.+)", line)
        if match is None:
            raise ValueError(f"malformed manifest line {number}")
        digest, relative = match.groups()
        safe_path(root, relative)
        _register_path(seen, relative)
        if relative == manifest.name or relative.lower().endswith(".zip"):
            raise ValueError(f"circular manifest entry: {relative}")
        entries.append((relative, digest.lower()))
    return entries

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/mod_representation_abundance_core.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/mod_representation_abundance_core.py`
- sha256: `6cea299bc3ca21c5209b13bde29a4dfb51bce79a248715bebdea0d4c3e31d80c`
- words: 2937

```python
"""Deterministic core implementation for representation abundance and finite selectors.

This module formalizes:
1. Witnessed difference quotients and observer equivalence classes.
2. Finite terminal selectors with deterministic verifiers and terminalizers.
3. The Local-Green Global-Red boundary gate over discrete cochain complexes.
4. Concrete landscape vacua evaluations with exact rational arithmetic.

All mathematical computations use exact rational arithmetic (fractions.Fraction)
to eliminate floating-point drift and ensure local reproducibility.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from types import MappingProxyType
from typing import Callable, Dict, List, Mapping, Optional, Sequence, Tuple


def _to_exact_fraction(val: object, field_name: str = "value") -> Fraction:
    """Convert an input to an exact Fraction, rejecting Python floats.

    Accepts:
        - fractions.Fraction instances (returned unchanged)
        - int instances
        - str representing integers, rationals ('p/q'), or explicit decimals ('0.1')

    Rejects:
        - float instances (to prevent precision drift and spurious discrepancies)
        - any other non-convertible type
    """
    if isinstance(val, bool):
        raise TypeError(f"Boolean input {field_name} is not an exact numeric value.")
    if isinstance(val, float):
        raise TypeError(
            f"Floating-point input {field_name}={val!r} is rejected to prevent precision drift. "
            "Pass an exact int, decimal string (e.g. '0.1'), or fractions.Fraction."
        )
    if isinstance(val, Fraction):
        return val
    if isinstance(val, (int, str)):
        return Fraction(val)
    raise TypeError(
        f"Unsupported type {type(val).__name__} for {field_name}; expected int, str, or Fraction."
    )


class TerminalVerdict(str, Enum):
    """Candidate verifier and family terminal categories; their allowed subsets differ."""

    ACCEPTED = "ACCEPTED"
    SURVIVOR = "SURVIVOR"
    REFUTED = "REFUTED"
    UNDERDETERMINED = "UNDERDETERMINED"
    REFUSED = "REFUSED"


@dataclass(frozen=True)
class ObservableDatum:
    """An exact observed datum with measurement tolerance."""

    name: str
    value: Fraction
    tolerance: Fraction = field(default_factory=lambda: Fraction(0, 1))

    def __post_init__(self) -> None:
        if isinstance(self.value, float) or isinstance(self.tolerance, float):
            raise TypeError(
                "Floating-point values are rejected; use int, decimal string, or Fraction."
            )
        if not isinstance(self.value, Fraction):
            object.__setattr__(
                self, "value", _to_exact_fraction(self.value, f"value for '{self.name}'")
            )
        if not isinstance(self.tolerance, Fraction):
            object.__setattr__(
                self,
                "tolerance",
                _to_exact_fraction(self.tolerance, f"tolerance for '{self.name}'"),
            )
        if self.tolerance < 0:
            raise ValueError(f"Tolerance must be non-negative, got {self.tolerance}")


@dataclass(frozen=True)
class EvidenceRecord:
    """A finite record of observed evidence.

    Premise Note (External Certification):
        The operational selector takes certified evidence as an explicit input premise.
        Verification of instrumental calibration, experimental provenance, and certificate
        authenticity occurs upstream / outside this deterministic computational selector.
    """

    record_id: str
    observables: Mapping[str, ObservableDatum]
    certificate: Optional[str] = None

    def __post_init__(self) -> None:
        clean_obs = {}
        for k, v in self.observables.items():
            if isinstance(v, ObservableDatum):
                clean_obs[k] = v
            elif isinstance(v, tuple) and len(v) == 2:
                clean_obs[k] = ObservableDatum(
                    name=k,
                    value=_to_exact_fraction(v[0], f"value for '{k}'"),
                    tolerance=_to_exact_fraction(v[1], f"tolerance for '{k}'"),
                )
            else:
                raise TypeError(
                    f"Expected ObservableDatum or (value, tolerance) tuple for '{k}', got {type(v).__name__}"
                )
        object.__setattr__(self, "observables", MappingProxyType(clean_obs))

    @classmethod
    def from_dict(
        cls,
        record_id: str,
        data: Mapping[str, Tuple[int | str | Fraction, int | str | Fraction]],
        certificate: Optional[str] = None,
    ) -> EvidenceRecord:
        """Create evidence record from mapping of name -> (value, tolerance)."""
        obs = {}
        for k, (v, tol) in data.items():
            obs[k] = ObservableDatum(
                name=k,
                value=_to_exact_fraction(v, f"value for '{k}'"),
                tolerance=_to_exact_fraction(tol, f"tolerance for '{k}'"),
            )
        return cls(record_id=record_id, observables=obs, certificate=certificate)


@dataclass(frozen=True)
class CandidateModel:
    """A candidate model within a representation proposal space."""

    candidate_id: str
    predictions: Mapping[str, Fraction]
    internal_parameters: Mapping[str, Fraction] = field(default_factory=dict)

    def __post_init__(self) -> None:
        clean_preds = {
            k: _to_exact_fraction(v, f"prediction for '{k}'") for k, v in self.predictions.items()
        }
        object.__setattr__(self, "predictions", MappingProxyType(clean_preds))

        clean_params = {
            k: _to_exact_fraction(v, f"parameter for '{k}'")
            for k, v in self.internal_parameters.items()
        }
        object.__setattr__(self, "internal_parameters", MappingProxyType(clean_params))

    @classmethod
    def from_dict(
        cls,
        candidate_id: str,
        predictions: Mapping[str, int | str | Fraction],
        params: Optional[Mapping[str, int | str | Fraction]] = None,
    ) -> CandidateModel:
        preds = {k: _to_exact_fraction(v, f"prediction for '{k}'") for k, v in predictions.items()}
        p_dict = {}
        if params:
            p_dict = {k: _to_exact_fraction(v, f"parameter for '{k}'") for k, v in params.items()}
        return cls(candidate_id=candidate_id, predictions=preds, internal_parameters=p_dict)


@dataclass(frozen=True)
class EvaluationReceipt:
    """Receipt documenting verification of a candidate model against evidence."""

    candidate_id: str
    evidence_record_id: str
    discrepancies: Mapping[str, Fraction]
    max_discrepancy: Fraction
    l1_discrepancy: Fraction
    is_consistent: bool
    is_complete: bool
    verdict: TerminalVerdict
    details: str

    def __post_init__(self) -> None:
        if self.verdict not in {
            TerminalVerdict.SURVIVOR,
            TerminalVerdict.REFUTED,
            TerminalVerdict.REFUSED,
        }:
            raise ValueError("Candidate receipts require a candidate-level verdict.")
        object.__setattr__(self, "discrepancies", MappingProxyType(dict(self.discrepancies)))


@dataclass(frozen=True)
class FamilySelectionResult:
    """Family terminalization bound to the declared alternatives and evidence ID."""

    evidence_record_id: str
    candidate_ids: Tuple[str, ...]
    verdict: TerminalVerdict
    selected_candidate_id: Optional[str]
    receipts: Mapping[str, EvaluationReceipt]

    def __post_init__(self) -> None:
        object.__setattr__(self, "receipts", MappingProxyType(dict(self.receipts)))


class WitnessedDifferenceQuotient:
    """Analyzes candidate representation spaces modulo observer evaluation equivalence."""

    def __init__(self, observer_observables: Sequence[str]):
        self.observer_observables = tuple(sorted(observer_observables))

    def observe(self, candidate: CandidateModel) -> Tuple[Tuple[str, Optional[Fraction]], ...]:
        """Project a candidate to the observer's observable profile."""
        profile = []
        for obs in self.observer_observables:
            val = candidate.predictions.get(obs)
            profile.append((obs, val))
        return tuple(profile)

    def partition_quotient(
        self, candidates: Sequence[CandidateModel]
    ) -> Dict[Tuple[Tuple[str, Optional[Fraction]], ...], List[CandidateModel]]:
        """Partition candidates into equivalence classes S / ker(O)."""
        if not candidates:
            return {}
        identifiers = [c.candidate_id for c in candidates]
        if len(set(identifiers)) != len(identifiers):
            raise ValueError(
                "Candidate identifiers must be unique within a declared candidate family."
            )

        quotient: Dict[Tuple[Tuple[str, Optional[Fraction]], ...], List[CandidateModel]] = {}
        for c in candidates:
            profile = self.observe(c)
            if profile not in quotient:
                quotient[profile] = []
            quotient[profile].append(c)
        return quotient

    def underdetermination_ratio(self, candidates: Sequence[CandidateModel]) -> Fraction:
        """Compute the ratio |F| / |F / ker(O)|.

        The underdetermination ratio is defined only for non-empty candidate families F
        with unique candidate identifiers. A ratio > 1 indicates that representation
        abundance exceeds observer distinction capacity.
        """
        if not candidates:
            raise ValueError(
                "Underdetermination ratio is defined only for non-empty candidate families."
            )

        identifiers = [c.candidate_id for c in candidates]
        if len(set(identifiers)) != len(identifiers):
            raise ValueError(
                "Candidate identifiers must be unique within a declared candidate family."
            )

        quotient = self.partition_quotient(candidates)
        return Fraction(len(candidates), len(quotient))

    def observation_decision_agrees(
        self,
        first: CandidateModel,
        second: CandidateModel,
        decision: Callable[[Tuple[Tuple[str, Optional[Fraction]], ...]], object],
    ) -> bool:
        """Finite instance of observation_decision_agrees.

        Returns False unless the two candidates are distinct and share an
        observation profile. Otherwise the decision, which receives only that
        profile, agrees on both.
        """
        if first.candidate_id == second.candidate_id:
            return False
        profile_first = self.observe(first)
        profile_second = self.observe(second)
        if profile_first != profile_second:
            return False
        return decision(profile_first) == decision(profile_second)

    def plenitude_inflates(
        self,
        family: Sequence[CandidateModel],
        extended: Sequence[CandidateModel],
    ) -> bool:
        """Finite instance of plenitude_inflation.

        Returns False unless ``family`` is a nonempty proper identifier subset
        of ``extended``, retained identifiers have identical model content, and the
        two families have the same observation profiles.
        Otherwise compares the shipped underdetermination ratios.
        """
        if not family or not extended:
            return False
        family_ids = [candidate.candidate_id for candidate in family]
        extended_ids = [candidate.candidate_id for candidate in extended]
        if len(set(family_ids)) != len(family_ids) or len(set(extended_ids)) != len(extended_ids):
            return False
        if not set(family_ids) < set(extended_ids):
            return False
        retained = {candidate.candidate_id: candidate for candidate in extended}
        if any(retained[candidate.candidate_id] != candidate for candidate in family):
            return False
        family_profiles = set(self.partition_quotient(family))
        extended_profiles = set(self.partition_quotient(extended))
        if family_profiles != extended_profiles:
            return False
        return self.underdetermination_ratio(extended) > self.underdetermination_ratio(family)


class FiniteTerminalSelector:
    """Evaluate a declared finite family against explicit, per-observable evidence.

    The selector never manufactures a discrepancy for unavailable data and never
    substitutes a global tolerance for an explicitly declared zero tolerance.
    Incomplete evidence routes to ``REFUSED`` rather than to refutation or
    acceptance.
    """

    def verify_candidate(
        self, evidence: EvidenceRecord, candidate: CandidateModel
    ) -> EvaluationReceipt:
        """Run deterministic verification of a candidate against an evidence record."""
        discrepancies: Dict[str, Fraction] = {}
        missing: List[str] = []
        is_consistent = True

        if not evidence.observables:
            return EvaluationReceipt(
                candidate_id=candidate.candidate_id,
                evidence_record_id=evidence.record_id,
                discrepancies={},
                max_discrepancy=Fraction(0, 1),
                l1_discrepancy=Fraction(0, 1),
                is_consistent=False,
                is_complete=False,
                verdict=TerminalVerdict.REFUSED,
                details="Selection refused: the evidence record contains no observables.",
            )

        for name, obs in evidence.observables.items():
            if name not in candidate.predictions:
                missing.append(name)
                is_consistent = False
                continue

            pred = candidate.predictions[name]
            diff = abs(pred - obs.value)
            discrepancies[name] = diff
            if diff > obs.tolerance:
                is_consistent = False

        if not discrepancies:
            max_d = Fraction(0, 1)
            l1_d = Fraction(0, 1)
        else:
            max_d = max(discrepancies.values())
            l1_d = sum(discrepancies.values())

        if missing:
            verdict = TerminalVerdict.REFUSED
            details = (
                f"Selection refused: candidate {candidate.candidate_id} has no prediction for "
                f"{', '.join(sorted(missing))}."
            )
        elif not is_consistent:
            verdict = TerminalVerdict.REFUTED
            details = (
                f"Candidate {candidate.candidate_id} refuted by evidence: max discrepancy {max_d}."
            )
        else:
            verdict = TerminalVerdict.SURVIVOR
            details = (
                f"Candidate {candidate.candidate_id} consistent with evidence within tolerance."
            )

        return EvaluationReceipt(
            candidate_id=candidate.candidate_id,
            evidence_record_id=evidence.record_id,
            discrepancies=discrepancies,
            max_discrepancy=max_d,
            l1_discrepancy=l1_d,
            is_consistent=is_consistent,
            is_complete=not missing,
            verdict=verdict,
            details=details,
        )

    def select_family(
        self, evidence: EvidenceRecord, candidates: Sequence[CandidateModel]
    ) -> FamilySelectionResult:
        """Return family context; candidate receipts retain their verifier verdicts.

        Callers use result.verdict and result.receipts rather than tuple unpacking.
        Evidence IDs are supplied labels, not authenticity certificates.
        """
        identifiers = tuple(candidate.candidate_id for candidate in candidates)
        if len(set(identifiers)) != len(identifiers):
            raise ValueError("Candidate identifiers must be unique within a declared family")
        receipts = {
            candidate.candidate_id: self.verify_candidate(evidence, candidate)
            for candidate in candidates
        }
        survivors = [
            identifier
            for identifier, receipt in receipts.items()
            if receipt.verdict == TerminalVerdict.SURVIVOR
        ]
        if not candidates or any(not receipt.is_complete for receipt in receipts.values()):
            verdict = TerminalVerdict.REFUSED
        elif not survivors:
            verdict = TerminalVerdict.REFUTED
        elif len(survivors) == 1:
            verdict = TerminalVerdict.ACCEPTED
        else:
            verdict = TerminalVerdict.UNDERDETERMINED
        return FamilySelectionResult(
            evidence_record_id=evidence.record_id,
            candidate_ids=identifiers,
            verdict=verdict,
            selected_candidate_id=survivors[0] if verdict == TerminalVerdict.ACCEPTED else None,
            receipts=receipts,
        )

    def acceptance_relaxes_when_another_survivor_joins(
        self,
        evidence: EvidenceRecord,
        family: Sequence[CandidateModel],
        extra: CandidateModel,
    ) -> bool:
        """Check loss of unique family selection when a new survivor is added."""
        if extra.candidate_id in {candidate.candidate_id for candidate in family}:
            return False
        original = self.select_family(evidence, family)
        if original.verdict != TerminalVerdict.ACCEPTED or original.selected_candidate_id is None:
            return False
        enlarged = self.select_family(evidence, [*family, extra])
        return (
            enlarged.verdict == TerminalVerdict.UNDERDETERMINED
            and enlarged.receipts[original.selected_candidate_id].verdict
            == TerminalVerdict.SURVIVOR
        )


@dataclass(frozen=True)
class DirectedEdge:
    """A directed edge between two discrete vertices."""

    source: int
    target: int


class LocalGreenGlobalRedGate:
    """Evaluates 1-cochain cycle complexes to detect False-Green conditions and cycle obstructions.

    Models a discrete graph G = (V, E) with cochain spaces:
    C^0(V, Q) -> C^1(E, Q) via coboundary d_0.
    """

    def __init__(self, num_vertices: int, edges: Sequence[Tuple[int, int]]):
        if type(num_vertices) is not int or num_vertices < 0:
            raise ValueError("num_vertices must be a nonnegative integer.")
        self.num_vertices = num_vertices
        self.edges = tuple(DirectedEdge(u, v) for u, v in edges)
        unoriented = set()
        for edge in self.edges:
            if any(
                type(v) is not int or not 0 <= v < num_vertices for v in (edge.source, edge.target)
            ):
                raise ValueError("Edge vertices must be integer indices in the graph.")
            key = frozenset((edge.source, edge.target))
            if edge.source == edge.target or key in unoriented:
                raise ValueError("Store one orientation per edge, without loops or duplicates.")
            unoriented.add(key)
        self.edge_index = {self.edges[i]: i for i in range(len(self.edges))}

    def validate_cycle(self, cycle_edges: Sequence[Tuple[int, int, int]]) -> None:
        """Validate that cycle_edges is non-empty, uses valid graph edges, and forms a closed cycle.

        Each element of cycle_edges is (u, v, sign) where sign is in {-1, 1}.
        If sign == 1, the step traverses along the edge u -> v.
        If sign == -1, the step traverses along the edge v -> u.
        The step must use an edge existing in self.edges.
        """
        if not cycle_edges:
            raise ValueError("Cycle must be non-empty.")

        traversed_steps: List[Tuple[int, int]] = []
        for idx, step in enumerate(cycle_edges):
            if len(step) != 3:
                raise ValueError(f"Step {idx} must be a 3-tuple (u, v, sign), got {step}")
            u, v, sign = step
            if type(sign) is not int or sign not in (-1, 1):
                raise ValueError(f"Step {idx}: sign must be +1 or -1, got {sign}")
            if type(u) is not int or type(v) is not int:
                raise ValueError("Cycle vertices must be integer indices.")
            forward = DirectedEdge(u, v)
            reverse = DirectedEdge(v, u)
            if forward not in self.edges and reverse not in self.edges:
                raise ValueError(f"Step {idx}: edge ({u}, {v}) is not an edge in the graph.")
            start = u if sign == 1 else v
            end = v if sign == 1 else u
            traversed_steps.append((start, end))

        k = len(traversed_steps)
        for i in range(k):
            current_end = traversed_steps[i][1]
            next_start = traversed_steps[(i + 1) % k][0]
            if current_end != next_start:
                raise ValueError(
                    f"Cycle is not closed: step {i} ends at vertex {current_end}, "
                    f"but step {(i + 1) % k} starts at vertex {next_start}."
                )

    def coboundary_0(
        self, vertex_field: Mapping[int, int | str | Fraction]
    ) -> Dict[DirectedEdge, Fraction]:
        """Compute coboundary (d_0 f)(u, v) = f(v) - f(u)."""
        edge_field: Dict[DirectedEdge, Fraction] = {}
        for edge in self.edges:
            if edge.target not in vertex_field:
                raise ValueError(
                    f"Missing vertex {edge.target} in vertex_field for edge ({edge.source}, {edge.target})"
                )
            if edge.source not in vertex_field:
                raise ValueError(
                    f"Missing vertex {edge.source} in vertex_field for edge ({edge.source}, {edge.target})"
                )
            fv = _to_exact_fraction(vertex_field[edge.target], f"vertex {edge.target}")
            fu = _to_exact_fraction(vertex_field[edge.source], f"vertex {edge.source}")
            edge_field[edge] = fv - fu
        return edge_field

    def cycle_holonomy(
        self,
        edge_field: Mapping[DirectedEdge, int | str | Fraction],
        cycle_edges: Sequence[Tuple[int, int, int]],
    ) -> Fraction:
        """Compute holonomy around a cycle: sum s_i * omega(e_i) where s_i in {-1, 1}."""
        self.validate_cycle(cycle_edges)
        values = self._canonical_values(edge_field, "edge_field")
        total = Fraction(0, 1)
        for u, v, sign in cycle_edges:
            stored = self._stored_edge(u, v)
            stored_sign = sign if stored == DirectedEdge(u, v) else -sign
            total += stored_sign * values[stored]
        return total

    def evaluate_local_green(
        self,
        edge_field: Mapping[DirectedEdge, int | str | Fraction],
        tolerances: Mapping[DirectedEdge, int | str | Fraction],
        allow_sparse_default: bool = False,
    ) -> bool:
        """Check whether edge_field is locally consistent ('Local Green') on all edges.

        By default (allow_sparse_default=False), the evaluator enforces a complete input contract:
        every edge in the graph must have an explicitly declared value and non-negative tolerance.
        Passing incomplete records raises ValueError rather than defaulting unmeasured edges to 0.
        If allow_sparse_default=True, missing edges are treated as 0 value and 0 tolerance.
        """
        values = self._canonical_values(edge_field, "edge_field", allow_sparse_default)
        caps = self._canonical_values(tolerances, "tolerances", allow_sparse_default)
        if any(tau < 0 for tau in caps.values()):
            raise ValueError("Negative tolerance on graph edge.")
        return all(abs(values[edge]) <= caps[edge] for edge in self.edges)

    def _canonical_values(
        self,
        supplied: Mapping[DirectedEdge, int | str | Fraction],
        name: str,
        allow_sparse_default: bool = False,
    ) -> Dict[DirectedEdge, Fraction]:
        """Use only the declared stored-edge domain, including for sparse inputs."""
        if set(supplied) - set(self.edges):
            raise ValueError(f"Noncanonical {name}: entries outside stored graph edges.")
        if not allow_sparse_default and set(self.edges) - set(supplied):
            raise ValueError(f"Incomplete {name}: declare every stored graph edge.")
        return {
            edge: _to_exact_fraction(supplied.get(edge, 0), f"{name} {edge}") for edge in self.edges
        }

    def check_evaluator_soundness(
        self,
        vertex_field: Mapping[int, int | str | Fraction],
        cycle_edges: Sequence[Tuple[int, int, int]],
    ) -> bool:
        """Verify the Evaluator Soundness Theorem: exact coboundaries have zero cycle holonomy.

        For any f in C^0, holonomy around any closed cycle of d_0 f must be identically zero.
        """
        self.validate_cycle(cycle_edges)
        edge_field = self.coboundary_0(vertex_field)
        holonomy = self.cycle_holonomy(edge_field, cycle_edges)
        return holonomy == Fraction(0, 1)

    def _stored_edge(self, source: int, target: int) -> DirectedEdge | None:
        forward = DirectedEdge(source, target)
        reverse = DirectedEdge(target, source)
        if forward in self.edge_index:
            return forward
        if reverse in self.edge_index:
            return reverse
        return None

    def false_green_witness(
        self,
        cycle_edges: Sequence[Tuple[int, int, int]],
        tolerances: Mapping[DirectedEdge, int | str | Fraction],
    ) -> bool:
        """Construct the rational half-minimum witness and test it.

        Returns False unless the cycle is closed, has length at least 3, uses
        each stored edge at most once, and every cycle tolerance is positive.
        Otherwise builds ``omega = sign * eps`` with ``eps = tau_min / 2``,
        then calls the shipped local-green and holonomy checks.
        """
        try:
            self.validate_cycle(cycle_edges)
        except ValueError:
            return False
        if len(cycle_edges) < 3:
            return False
        for edge in self.edges:
            if edge not in tolerances:
                return False
        used: set[DirectedEdge] = set()
        cycle_taus: list[Fraction] = []
        assignments: list[tuple[DirectedEdge, int]] = []
        for source, target, sign in cycle_edges:
            stored = self._stored_edge(source, target)
            if stored is None or stored in used:
                return False
            used.add(stored)
            tau = _to_exact_fraction(tolerances[stored], "cycle tolerance")
            if tau <= 0:
                return False
            cycle_taus.append(tau)
            stored_sign = sign if stored == DirectedEdge(source, target) else -sign
            assignments.append((stored, stored_sign))
        epsilon = min(cycle_taus) / 2
        if epsilon <= 0:
            return False
        edge_field: dict[DirectedEdge, Fraction] = {edge: Fraction(0) for edge in self.edges}
        for stored, stored_sign in assignments:
            edge_field[stored] = Fraction(stored_sign) * epsilon
        if not self.evaluate_local_green(edge_field, tolerances):
            return False
        holonomy = self.cycle_holonomy(edge_field, cycle_edges)
        return holonomy == len(cycle_edges) * epsilon and holonomy != 0

    def cycle_defect_within_tolerance_sum(
        self,
        edge_field: Mapping[DirectedEdge, int | str | Fraction],
        tolerances: Mapping[DirectedEdge, int | str | Fraction],
        cycle_edges: Sequence[Tuple[int, int, int]],
    ) -> bool:
        """Return whether a Local-Green field obeys the signed tolerance sum."""
        try:
            if not self.evaluate_local_green(edge_field, tolerances):
                return False
            holonomy = abs(self.cycle_holonomy(edge_field, cycle_edges))
        except (ValueError, KeyError):
            return False
        total = Fraction(0)
        for source, target, _sign in cycle_edges:
            stored = self._stored_edge(source, target)
            if stored is None or stored not in tolerances:
                return False
            tau = _to_exact_fraction(tolerances[stored], "cycle tolerance")
            if tau < 0:
                return False
            total += tau
        return holonomy <= total

    def sharp_cycle_attains_tolerance_sum(
        self,
        tolerances: Mapping[DirectedEdge, int | str | Fraction],
        cycle_edges: Sequence[Tuple[int, int, int]],
    ) -> bool:
        """Attain the tolerance sum on an edge-simple closed cycle, including zero.

        Repeated stored edges are outside this construction's domain. The bound
        checker still accepts general closed walks and counts every traversal.
        """
        try:
            self.validate_cycle(cycle_edges)
        except ValueError:
            return False
        edge_field: dict[DirectedEdge, Fraction] = {edge: Fraction(0) for edge in self.edges}
        total = Fraction(0)
        used: set[DirectedEdge] = set()
        for source, target, sign in cycle_edges:
            stored = self._stored_edge(source, target)
            if stored is None or stored not in tolerances or stored in used:
                return False
            used.add(stored)
            tau = _to_exact_fraction(tolerances[stored], "cycle tolerance")
            if tau < 0:
                return False
            stored_sign = sign if stored == DirectedEdge(source, target) else -sign
            edge_field[stored] = Fraction(stored_sign) * tau
            total += tau
        for edge in self.edges:
            if edge not in tolerances:
                return False
        try:
            holonomy = self.cycle_holonomy(edge_field, cycle_edges)
        except (ValueError, KeyError):
            return False
        return holonomy == total and self.cycle_defect_within_tolerance_sum(
            edge_field, tolerances, cycle_edges
        )


class LandscapeVacuaModel:
    """Reference multi-vacuum landscape model demonstrating the representation-authority gap."""

    @staticmethod
    def standard_five_vacua() -> List[CandidateModel]:
        """Generate a toy landscape of 5 distinct vacua with 4 observable predictions:

        - lambda_cc: cosmological constant analogue
        - gauge_rank: rank of low-energy gauge group
        - num_generations: count of fermion generations
        - higgs_mass_sq: scalar mass parameter
        """
        v1 = CandidateModel.from_dict(
            "Vacuum_1",
            {
                "lambda_cc": Fraction(1, 100),
                "gauge_rank": Fraction(4, 1),
                "num_generations": Fraction(3, 1),
                "higgs_mass_sq": Fraction(125, 1),
            },
        )
        v2 = CandidateModel.from_dict(
            "Vacuum_2",
            {
                "lambda_cc": Fraction(1, 100),
                "gauge_rank": Fraction(4, 1),
                "num_generations": Fraction(3, 1),
                "higgs_mass_sq": Fraction(250, 1),  # Differs from V1 only on higgs_mass_sq
            },
        )
        v3 = CandidateModel.from_dict(
            "Vacuum_3",
            {
                "lambda_cc": Fraction(-1, 100),  # Negative cosmological constant
                "gauge_rank": Fraction(4, 1),
                "num_generations": Fraction(3, 1),
                "higgs_mass_sq": Fraction(125, 1),
            },
        )
        v4 = CandidateModel.from_dict(
            "Vacuum_4",
            {
                "lambda_cc": Fraction(1, 100),
                "gauge_rank": Fraction(5, 1),  # Non-standard gauge rank
                "num_generations": Fraction(3, 1),
                "higgs_mass_sq": Fraction(125, 1),
            },
        )
        v5 = CandidateModel.from_dict(
            "Vacuum_5",
            {
                "lambda_cc": Fraction(1, 100),
                "gauge_rank": Fraction(4, 1),
                "num_generations": Fraction(2, 1),  # Two generations
                "higgs_mass_sq": Fraction(125, 1),
            },
        )
        return [v1, v2, v3, v4, v5]

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/verify_witnesses.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/verify_witnesses.py`
- sha256: `958eadfc92ac856bd389dfcd61a63a2bbe72c9bdc7be9049be6c045f68261cbc`
- words: 165
- also_byte_identical:
  - `atlas/archive/070_pea/100_role_non_impersonation_and_authority_preservation/code/verify_witnesses.py`
  - `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/code/verify_witnesses.py`

```python
#!/usr/bin/env python3
"""Check finite primal/dual certificates with exact rational arithmetic.

These two cycle examples witness the stated linear repair definitions; they
are not certificates for every manuscript claim or an empirical system.
"""
from fractions import Fraction as Q
from pathlib import Path
import json

def check(case, boundary):
    delta, alpha, y = ([Q(x) for x in case[k]] for k in ("delta", "primal", "dual"))
    m, n = len(boundary), len(boundary[0])
    if len(delta) != m or len(y) != m or len(alpha) != n:
        raise ValueError("Certificate dimension mismatch")
    residual = [delta[i] - sum(Q(boundary[i][j])*alpha[j] for j in range(n)) for i in range(m)]
    if any(sum(Q(boundary[i][j])*y[i] for i in range(m)) for j in range(n)):
        raise ValueError("Dual does not annihilate repairs")
    if max(map(abs,y), default=Q(0)) > 1:
        raise ValueError("Dual norm exceeds one")
    upper = sum(map(abs,residual)); lower = sum(a*b for a,b in zip(delta,y,strict=True))
    if lower != upper or upper != Q(case["optimum"]):
        raise ValueError("Primal and dual bounds do not meet")
    return {"case":case["name"], "residual":list(map(str,residual)), "lower":str(lower), "upper":str(upper), "status":"PASS"}

if __name__ == "__main__":
    data=json.loads((Path(__file__).resolve().parents[1]/"docs/witnesses/cycle_certificates.json").read_text())
    print(json.dumps([check(c,data["d0"]) for c in data["cases"]],sort_keys=True))

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/__init__.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/__init__.py`
- sha256: `00e45ee52ef3bc42d1a2a68ca122b08762857772c7b8df17a03526058eb38e98`
- words: 10

```python
"""Research code package for Representation Abundance Is Not Physical Authority."""

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/tests/test_release_integrity.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/tests/test_release_integrity.py`
- sha256: `b91dd0fb8f1d733f73dfedb5335b5198fce038bd5addd1752a24df5e589edc61`
- words: 451

```python
"""Synthetic custody probes; these do not claim an actual published ZIP is corrupt."""

import io
import subprocess
import zipfile
from pathlib import Path

import deposit_paths
import pytest

import verify_deposit as verifier

refresh = verifier.runpy.run_path(str(Path(verifier.__file__).parent / "tools/rebuild_release.py"))[
    "refresh"
]


@pytest.fixture
def release(tmp_path, monkeypatch):
    package = tmp_path / "synthetic"
    package.mkdir()
    (package / "README.md").write_text("payload", encoding="utf-8")
    (package / "MANIFEST.sha256").write_text(
        verifier.sha256_of(package / "README.md") + "  README.md\n", encoding="utf-8"
    )
    refresh(package, ("README.md",))
    monkeypatch.setattr(verifier, "ROOT", package)
    monkeypatch.setattr(verifier, "REQUIRED_PATTERNS", ())
    return package


def test_rebuild_is_byte_identical_and_inventory_complete(release):
    before = verifier.capture_release_state()
    refresh(release)
    assert verifier.capture_release_state() == before


@pytest.mark.parametrize("control", ["SHA256SUMS", "MANIFEST.sha256", "archive"])
def test_nonregular_control_after_subprocess_is_fatal(release, monkeypatch, control):
    path = next(release.glob("*.zip")) if control == "archive" else release / control

    def replace_control(command, **kwargs):
        path.unlink()
        path.mkdir()
        return subprocess.CompletedProcess(command, 0)

    monkeypatch.setattr(verifier.subprocess, "run", replace_control)
    with pytest.raises((ValueError, OSError)):
        verifier.run_preserving_release(["synthetic"])


@pytest.mark.parametrize("mutation", ["edit", "delete", "add", "reseal"])
def test_subprocess_payload_mutation_is_fatal(release, monkeypatch, mutation):
    def mutate(command, **kwargs):
        if mutation == "edit":
            (release / "README.md").write_text("changed", encoding="utf-8")
        elif mutation == "delete":
            (release / "README.md").unlink()
        else:
            (release / "extra.md").write_text("added", encoding="utf-8")
            if mutation == "reseal":
                refresh(release, ("extra.md",))
        return subprocess.CompletedProcess(command, 0)

    monkeypatch.setattr(verifier.subprocess, "run", mutate)
    with pytest.raises((ValueError, OSError)):
        verifier.run_preserving_release(["synthetic"])


@pytest.mark.parametrize(
    "mutation", ["prefix", "suffix", "comment", "duplicate", "timestamp", "omitted_sums"]
)
def test_noncanonical_archive_is_rejected(release, mutation):
    archive = next(release.glob("*.zip"))
    data = archive.read_bytes()
    if mutation in {"prefix", "suffix"}:
        data = b"extra" + data if mutation == "prefix" else data + b"extra"
    else:
        output = io.BytesIO()
        with (
            zipfile.ZipFile(io.BytesIO(data)) as old,
            zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as new,
        ):
            for info in old.infolist():
                if mutation == "omitted_sums" and info.filename.endswith("/SHA256SUMS"):
                    continue
                content = old.read(info)
                if mutation == "timestamp":
                    info.date_time = (2000, 1, 1, 0, 0, 0)
                new.writestr(info, content)
            if mutation == "comment":
                new.comment = b"noncanonical"
            if mutation == "duplicate":
                with pytest.warns(UserWarning, match="Duplicate"):
                    new.writestr(old.infolist()[0], old.read(old.infolist()[0]))
        data = output.getvalue()
    archive.write_bytes(data)
    with pytest.raises(ValueError, match="Release integrity"):
        verifier.capture_release_state()


@pytest.mark.parametrize(
    "entries",
    [
        ["Dir/a", "dir/b"],
        ["Asset", "asset/child"],
        ["file", "file"],
    ],
)
def test_manifest_component_case_collisions_are_fatal(tmp_path, entries):
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(
        "".join("0" * 64 + "  " + name + "\n" for name in entries), encoding="utf-8"
    )
    with pytest.raises(ValueError, match="case-colliding"):
        deposit_paths.read_manifest(tmp_path, manifest)


def test_traversal_error_is_fatal(tmp_path, monkeypatch):
    def broken_walk(root, *, followlinks, onerror):
        onerror(PermissionError("synthetic unreadable directory"))
        return []

    monkeypatch.setattr(deposit_paths.os, "walk", broken_walk)
    with pytest.raises(PermissionError, match="unreadable"):
        deposit_paths.walk_files(tmp_path, set(), set(), set())


def test_missing_census_is_fatal(release):
    lean = release / "lean4"
    lean.mkdir()
    (lean / "lakefile.lean").write_text("import Lake", encoding="utf-8")
    assert verifier.check_lean() == ["Missing mandatory lean4/Census.lean"]


def test_missing_census_declarations_are_fatal(release, monkeypatch):
    lean = release / "lean4"
    lean.mkdir()
    (lean / "lakefile.lean").write_text("import Lake", encoding="utf-8")
    (lean / "Census.lean").write_text("-- synthetic", encoding="utf-8")
    monkeypatch.setattr(
        verifier,
        "run_preserving_release",
        lambda command, **kwargs: subprocess.CompletedProcess(command, 0, stdout="", stderr=""),
    )
    assert any("inventory mismatch" in error for error in verifier.check_lean())


@pytest.mark.parametrize("control", ["SHA256SUMS", "MANIFEST.sha256", "archive"])
def test_reparse_control_after_subprocess_is_fatal(release, monkeypatch, control):
    from types import SimpleNamespace

    path = next(release.glob("*.zip")) if control == "archive" else release / control
    original = Path.lstat

    def mark_reparse(command, **kwargs):
        def metadata(self, *args, **kw):
            result = original(self, *args, **kw)
            if self == path:
                return SimpleNamespace(st_mode=result.st_mode, st_file_attributes=0x400)
            return result

        monkeypatch.setattr(Path, "lstat", metadata)
        return subprocess.CompletedProcess(command, 0)

    monkeypatch.setattr(verifier.subprocess, "run", mark_reparse)
    with pytest.raises((ValueError, OSError)):
        verifier.run_preserving_release(["synthetic"])

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/tests/test_representation_abundance.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/code/tests/test_representation_abundance.py`
- sha256: `cafe29cf957ffcbfa80ad1c8c7b398b1a6d6b9f0c512c644d945794e975bf5ba`
- words: 2057

```python
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_representation_abundance_core import (
    CandidateModel,
    DirectedEdge,
    EvidenceRecord,
    FiniteTerminalSelector,
    LandscapeVacuaModel,
    LocalGreenGlobalRedGate,
    ObservableDatum,
    TerminalVerdict,
    WitnessedDifferenceQuotient,
)


class TestObservableAndEvidence:
    """Test exact observable structures."""

    def test_observable_datum_creation(self) -> None:
        obs = ObservableDatum(name="alpha", value=Fraction(1, 137), tolerance=Fraction(1, 10000))
        assert obs.name == "alpha"
        assert obs.value == Fraction(1, 137)
        assert obs.tolerance == Fraction(1, 10000)

    def test_negative_tolerance_raises(self) -> None:
        with pytest.raises(ValueError, match="Tolerance must be non-negative"):
            ObservableDatum(name="bad", value=Fraction(1), tolerance=Fraction(-1))

    def test_evidence_record_from_dict(self) -> None:
        rec = EvidenceRecord.from_dict(
            "ev1",
            {
                "lambda_cc": (Fraction(1, 100), Fraction(1, 1000)),
                "gauge_rank": (4, 0),
            },
        )
        assert rec.record_id == "ev1"
        assert len(rec.observables) == 2
        assert rec.observables["gauge_rank"].value == Fraction(4, 1)
        assert rec.observables["gauge_rank"].tolerance == Fraction(0, 1)

    def test_exact_rational_inputs_enforcement_and_float_rejection(self) -> None:
        """Priority 1: Reject floats to prevent precision drift and parse decimal strings to exact Fractions."""
        # Floating point values are rejected in ObservableDatum
        with pytest.raises(TypeError, match="Floating-point.*rejected"):
            ObservableDatum(name="alpha", value=0.1, tolerance=Fraction(0, 1))

        with pytest.raises(TypeError, match="Floating-point.*rejected"):
            ObservableDatum(name="alpha", value=Fraction(1, 10), tolerance=0.05)

        # Floating point values are rejected in EvidenceRecord.from_dict
        with pytest.raises(TypeError, match="Floating-point.*rejected"):
            EvidenceRecord.from_dict("ev_bad", {"alpha": (0.1, 0)})

        with pytest.raises(TypeError, match="Floating-point.*rejected"):
            EvidenceRecord.from_dict("ev_bad", {"alpha": (1, 0.05)})

        # Floating point values are rejected in CandidateModel.from_dict
        with pytest.raises(TypeError, match="Floating-point.*rejected"):
            CandidateModel.from_dict("cand_bad", {"alpha": 0.1})

        with pytest.raises(TypeError, match="Floating-point.*rejected"):
            CandidateModel.from_dict("cand_bad", {"alpha": 1}, params={"modulus": 0.5})

        # Explicit decimal strings parse into exact Fraction without float inaccuracies:
        # Note: 0.1 + 0.2 in float is 0.30000000000000004 != 0.3
        # In exact Fraction: Fraction("0.1") + Fraction("0.2") == Fraction("0.3") == Fraction(3, 10)
        ev_exact = EvidenceRecord.from_dict("ev_decimal", {"x": ("0.3", "0")})
        c_exact = CandidateModel.from_dict("c_decimal", {"x": Fraction("0.1") + Fraction("0.2")})
        receipt = FiniteTerminalSelector().verify_candidate(ev_exact, c_exact)
        assert receipt.is_consistent is True
        assert receipt.max_discrepancy == Fraction(0, 1)

    def test_certified_evidence_premise_and_certificate_metadata(self) -> None:
        """Priority 3: EvidenceRecord represents an explicitly certified premise with external provenance."""
        ev = EvidenceRecord.from_dict(
            "E_lab_certified",
            {"lambda_cc": ("0.01", "0.001")},
            certificate="sha256:cert_calibration_20261008",
        )
        assert ev.certificate == "sha256:cert_calibration_20261008"
        assert ev.observables["lambda_cc"].value == Fraction(1, 100)


class TestWitnessedDifferenceQuotient:
    """Test quotient space partitioning and underdetermination metrics."""

    def test_quotient_partitioning(self) -> None:
        vacua = LandscapeVacuaModel.standard_five_vacua()
        # Observer only measures lambda_cc and gauge_rank
        quot = WitnessedDifferenceQuotient(["lambda_cc", "gauge_rank"])
        partition = quot.partition_quotient(vacua)

        # Vacua 1, 2, and 5 share lambda_cc = 1/100, gauge_rank = 4
        # Vacuum 3 has lambda_cc = -1/100, gauge_rank = 4
        # Vacuum 4 has lambda_cc = 1/100, gauge_rank = 5
        assert len(partition) == 3
        ratio = quot.underdetermination_ratio(vacua)
        assert ratio == Fraction(5, 3)

    def test_full_observables_partition(self) -> None:
        vacua = LandscapeVacuaModel.standard_five_vacua()
        quot = WitnessedDifferenceQuotient(
            ["lambda_cc", "gauge_rank", "num_generations", "higgs_mass_sq"]
        )
        partition = quot.partition_quotient(vacua)
        # All 5 vacua are distinct under all 4 observables
        assert len(partition) == 5
        assert quot.underdetermination_ratio(vacua) == Fraction(1, 1)

    def test_underdetermination_ratio_rejects_empty_and_duplicate_candidates(self) -> None:
        """Priority 4: Reject empty families and duplicate candidate identifiers."""
        quot = WitnessedDifferenceQuotient(["lambda_cc"])

        # Empty candidate family rejected
        with pytest.raises(ValueError, match="non-empty candidate families"):
            quot.underdetermination_ratio([])

        # Duplicate candidate identifiers rejected
        c1 = CandidateModel.from_dict("V1", {"lambda_cc": 1})
        c1_dup = CandidateModel.from_dict("V1", {"lambda_cc": 1})
        with pytest.raises(ValueError, match="identifiers must be unique"):
            quot.underdetermination_ratio([c1, c1_dup])

        with pytest.raises(ValueError, match="identifiers must be unique"):
            quot.partition_quotient([c1, c1_dup])


class TestFiniteTerminalSelector:
    """Test verification, refutation, and family terminalization."""

    def test_refute_inconsistent_candidate(self) -> None:
        evidence = EvidenceRecord.from_dict(
            "E1",
            {
                "lambda_cc": (Fraction(1, 100), Fraction(1, 1000)),
                "gauge_rank": (4, 0),
            },
        )
        selector = FiniteTerminalSelector()
        v3 = LandscapeVacuaModel.standard_five_vacua()[2]  # lambda_cc = -1/100
        receipt = selector.verify_candidate(evidence, v3)

        assert receipt.is_consistent is False
        assert receipt.verdict == TerminalVerdict.REFUTED
        assert receipt.max_discrepancy == Fraction(2, 100)

    def test_survivor_consistent_candidate(self) -> None:
        evidence = EvidenceRecord.from_dict(
            "E1",
            {
                "lambda_cc": (Fraction(1, 100), Fraction(1, 1000)),
                "gauge_rank": (4, 0),
            },
        )
        selector = FiniteTerminalSelector()
        v1 = LandscapeVacuaModel.standard_five_vacua()[0]
        receipt = selector.verify_candidate(evidence, v1)

        assert receipt.is_consistent is True
        assert receipt.verdict == TerminalVerdict.SURVIVOR
        assert receipt.max_discrepancy == Fraction(0, 1)

    def test_family_underdetermined(self) -> None:
        # Evidence only measures 3 of the 4 observables
        evidence = EvidenceRecord.from_dict(
            "E_partial",
            {
                "lambda_cc": (Fraction(1, 100), Fraction(0, 1)),
                "gauge_rank": (4, 0),
                "num_generations": (3, 0),
            },
        )
        vacua = LandscapeVacuaModel.standard_five_vacua()
        selector = FiniteTerminalSelector()
        result = selector.select_family(evidence, vacua)
        family_verdict, receipts = result.verdict, result.receipts

        # Vacua 1 and 2 both survive
        assert family_verdict == TerminalVerdict.UNDERDETERMINED
        assert receipts["Vacuum_1"].verdict == TerminalVerdict.SURVIVOR
        assert receipts["Vacuum_2"].verdict == TerminalVerdict.SURVIVOR
        assert receipts["Vacuum_3"].verdict == TerminalVerdict.REFUTED
        assert receipts["Vacuum_4"].verdict == TerminalVerdict.REFUTED
        assert receipts["Vacuum_5"].verdict == TerminalVerdict.REFUTED

    def test_family_accepted_when_discriminating_observable_added(self) -> None:
        # Add higgs_mass_sq = 125 to evidence
        evidence = EvidenceRecord.from_dict(
            "E_complete",
            {
                "lambda_cc": (Fraction(1, 100), Fraction(0, 1)),
                "gauge_rank": (4, 0),
                "num_generations": (3, 0),
                "higgs_mass_sq": (125, 0),
            },
        )
        vacua = LandscapeVacuaModel.standard_five_vacua()
        selector = FiniteTerminalSelector()
        result = selector.select_family(evidence, vacua)
        family_verdict, receipts = result.verdict, result.receipts

        assert family_verdict == TerminalVerdict.ACCEPTED
        assert receipts["Vacuum_1"].verdict == TerminalVerdict.SURVIVOR
        assert receipts["Vacuum_2"].verdict == TerminalVerdict.REFUTED

    def test_explicit_zero_tolerance_is_never_overridden(self) -> None:
        evidence = EvidenceRecord.from_dict("exact", {"x": (Fraction(0), Fraction(0))})
        candidate = CandidateModel.from_dict("near", {"x": Fraction(1, 100)})

        receipt = FiniteTerminalSelector().verify_candidate(evidence, candidate)

        assert receipt.verdict == TerminalVerdict.REFUTED
        assert receipt.is_complete is True

    def test_missing_prediction_refuses_instead_of_fabricating_discrepancy(self) -> None:
        evidence = EvidenceRecord.from_dict("required", {"x": (0, 0), "y": (0, 0)})
        candidate = CandidateModel.from_dict("partial", {"x": 0})

        receipt = FiniteTerminalSelector().verify_candidate(evidence, candidate)
        result = FiniteTerminalSelector().select_family(evidence, [candidate])
        verdict, receipts = result.verdict, result.receipts

        assert receipt.verdict == TerminalVerdict.REFUSED
        assert receipt.max_discrepancy == Fraction(0)
        assert receipt.is_complete is False
        assert verdict == TerminalVerdict.REFUSED
        assert receipts["partial"].verdict == TerminalVerdict.REFUSED

    def test_empty_evidence_and_duplicate_identifiers_cannot_authorize(self) -> None:
        candidate = CandidateModel.from_dict("same", {"x": 0})
        empty = EvidenceRecord.from_dict("empty", {})

        result = FiniteTerminalSelector().select_family(empty, [candidate])
        verdict, receipts = result.verdict, result.receipts
        assert verdict == TerminalVerdict.REFUSED
        assert receipts["same"].verdict == TerminalVerdict.REFUSED

        with pytest.raises(ValueError, match="identifiers must be unique"):
            FiniteTerminalSelector().select_family(empty, [candidate, candidate])


class TestLocalGreenGlobalRedGate:
    """Test cochain complex evaluations, False-Green conditions, and cycle holonomies."""

    def setup_method(self) -> None:
        # 6-vertex directed cycle (hexagon): 0->1, 1->2, 2->3, 3->4, 4->5, 5->0
        self.edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
        self.gate = LocalGreenGlobalRedGate(num_vertices=6, edges=self.edges)
        self.cycle = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (5, 0, 1)]

    def test_evaluator_soundness_on_coboundaries(self) -> None:
        """For any 0-cochain f in C^0(V), the cycle holonomy of d_0 f is identically zero."""
        vertex_field = {
            0: Fraction(1, 2),
            1: Fraction(7, 3),
            2: Fraction(-4, 5),
            3: Fraction(11, 7),
            4: Fraction(0, 1),
            5: Fraction(3, 4),
        }
        assert self.gate.check_evaluator_soundness(vertex_field, self.cycle) is True

    def test_false_green_cycle_obstruction(self) -> None:
        """Construct a 1-cochain that is Local-Green on all edges, yet obstructed on the global cycle."""
        # Each edge has local discrepancy 1/10
        edge_field = {
            DirectedEdge(0, 1): Fraction(1, 10),
            DirectedEdge(1, 2): Fraction(1, 10),
            DirectedEdge(2, 3): Fraction(1, 10),
            DirectedEdge(3, 4): Fraction(1, 10),
            DirectedEdge(4, 5): Fraction(1, 10),
            DirectedEdge(5, 0): Fraction(1, 10),
        }
        # Local tolerance on each edge is 1/5 (so 1/10 < 1/5 => Local Green passes)
        tolerances = {edge: Fraction(1, 5) for edge in edge_field}

        assert self.gate.evaluate_local_green(edge_field, tolerances) is True

        # But global cycle holonomy is 6 * 1/10 = 3/5 != 0 (Global Red!)
        holonomy = self.gate.cycle_holonomy(edge_field, self.cycle)
        assert holonomy == Fraction(3, 5)
        assert holonomy != Fraction(0, 1)

    def test_graph_evaluator_input_contract_and_incomplete_records(self) -> None:
        """Priority 2: Refuse incomplete records by default; declare intentional sparse-zero convention."""
        # Empty edge_field and tolerances on nonempty graph refuse by default
        with pytest.raises(ValueError, match="Incomplete edge_field"):
            self.gate.evaluate_local_green({}, {})

        # Missing tolerance refuses
        complete_field = {edge: Fraction(1, 10) for edge in self.gate.edges}
        with pytest.raises(ValueError, match="Incomplete tolerances"):
            self.gate.evaluate_local_green(complete_field, {})

        # Intentional sparse-zero convention allowed when explicitly enabled
        assert self.gate.evaluate_local_green({}, {}, allow_sparse_default=True) is True

        # Negative tolerance raises
        complete_tols = {edge: Fraction(-1, 5) for edge in self.gate.edges}
        with pytest.raises(ValueError, match="Negative tolerance"):
            self.gate.evaluate_local_green(complete_field, complete_tols)

    def test_cycle_validation_closure_and_graph_edges(self) -> None:
        """Priority 2: Validate cycle is non-empty, uses graph edges, and is strictly closed."""
        # Empty cycle
        with pytest.raises(ValueError, match="Cycle must be non-empty"):
            self.gate.validate_cycle([])

        # Edge not in graph
        with pytest.raises(ValueError, match="not an edge in the graph"):
            self.gate.validate_cycle([(0, 99, 1)])

        # Open path (not closed)
        open_path = [(0, 1, 1), (1, 2, 1)]
        with pytest.raises(ValueError, match="Cycle is not closed"):
            self.gate.validate_cycle(open_path)

        # Evaluator soundness refuses unclosed cycle
        vertex_field = {i: Fraction(i, 1) for i in range(6)}
        with pytest.raises(ValueError, match="Cycle is not closed"):
            self.gate.check_evaluator_soundness(vertex_field, open_path)

        # cycle_holonomy refuses unclosed cycle
        edge_field = {edge: Fraction(1, 10) for edge in self.gate.edges}
        with pytest.raises(ValueError, match="Cycle is not closed"):
            self.gate.cycle_holonomy(edge_field, open_path)


class TestRepresentationPlenitudeVsAuthority:
    """Stress test showing that generating 1000 vacua increases underdetermination, not authority."""

    def test_plenitude_increases_underdetermination(self) -> None:
        base_vacua = []
        for i in range(100):
            # 100 vacua with identical standard observables but varying hidden internal parameters
            base_vacua.append(
                CandidateModel.from_dict(
                    candidate_id=f"Vac_{i}",
                    predictions={
                        "lambda_cc": Fraction(1, 100),
                        "gauge_rank": Fraction(4, 1),
                        "num_generations": Fraction(3, 1),
                    },
                    params={"hidden_modulus": Fraction(i, 1)},
                )
            )

        evidence = EvidenceRecord.from_dict(
            "E_standard",
            {
                "lambda_cc": (Fraction(1, 100), Fraction(0, 1)),
                "gauge_rank": (4, 0),
                "num_generations": (3, 0),
            },
        )

        selector = FiniteTerminalSelector()
        result = selector.select_family(evidence, base_vacua)
        family_verdict, receipts = result.verdict, result.receipts

        # Despite generating 100 candidate universes, the family is strictly underdetermined
        assert family_verdict == TerminalVerdict.UNDERDETERMINED
        assert len([r for r in receipts.values() if r.verdict == TerminalVerdict.SURVIVOR]) == 100

        # The quotient underdetermination ratio is exactly 100/1
        quot = WitnessedDifferenceQuotient(["lambda_cc", "gauge_rank", "num_generations"])
        assert quot.underdetermination_ratio(base_vacua) == Fraction(100, 1)


class TestProvedFiniteClaims:
    """Calls the shipped checkers for the six proved finite statements."""

    def test_observation_decision_agrees_only_on_a_shared_profile(self) -> None:
        vacua = LandscapeVacuaModel.standard_five_vacua()
        blind = WitnessedDifferenceQuotient(["lambda_cc", "gauge_rank", "num_generations"])
        assert (
            blind.observation_decision_agrees(vacua[0], vacua[1], lambda profile: profile[0][1])
            is True
        )
        sharp = WitnessedDifferenceQuotient(
            ["lambda_cc", "gauge_rank", "num_generations", "higgs_mass_sq"]
        )
        assert (
            sharp.observation_decision_agrees(vacua[0], vacua[1], lambda profile: profile) is False
        )

    def test_plenitude_inflates_only_when_no_new_profile_appears(self) -> None:
        quot = WitnessedDifferenceQuotient(["x"])
        first = CandidateModel.from_dict("a", {"x": Fraction(1)})
        second = CandidateModel.from_dict("b", {"x": Fraction(1)})
        third = CandidateModel.from_dict("c", {"x": Fraction(1)})
        novel = CandidateModel.from_dict("d", {"x": Fraction(2)})
        assert quot.plenitude_inflates([first, second], [first, second, third]) is True
        assert quot.plenitude_inflates([first, second], [first, second, novel]) is False

    def test_false_green_witness_and_cycle_defect_bound(self) -> None:
        edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
        gate = LocalGreenGlobalRedGate(num_vertices=6, edges=edges)
        cycle = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (5, 0, 1)]
        tolerances = {edge: Fraction(1, 5) for edge in gate.edges}
        assert gate.false_green_witness(cycle, tolerances) is True
        zero = dict(tolerances)
        zero[gate.edges[0]] = Fraction(0)
        assert gate.false_green_witness(cycle, zero) is False

        field = {edge: Fraction(1, 10) for edge in gate.edges}
        assert gate.cycle_defect_within_tolerance_sum(field, tolerances, cycle) is True
        assert gate.sharp_cycle_attains_tolerance_sum(tolerances, cycle) is True
        assert (
            gate.cycle_defect_within_tolerance_sum(field, tolerances, [(0, 1, 1), (1, 2, 1)])
            is False
        )

    def test_unique_acceptance_is_relative_to_the_declared_family(self) -> None:
        vacua = LandscapeVacuaModel.standard_five_vacua()
        evidence = EvidenceRecord.from_dict(
            "partial",
            {
                "lambda_cc": (Fraction(1, 100), Fraction(0)),
                "gauge_rank": (4, 0),
                "num_generations": (3, 0),
            },
        )
        selector = FiniteTerminalSelector()
        assert (
            selector.acceptance_relaxes_when_another_survivor_joins(evidence, [vacua[0]], vacua[1])
            is True
        )
        assert (
            selector.acceptance_relaxes_when_another_survivor_joins(evidence, [vacua[0]], vacua[2])
            is False
        )


class TestRepublicationRegressions:
    def test_reverse_extra_cannot_bypass_local_cochain_domain(self) -> None:
        gate = LocalGreenGlobalRedGate(3, [(0, 1), (1, 2), (2, 0)])
        field = {edge: Fraction(0) for edge in gate.edges}
        tolerances = {edge: Fraction(1) for edge in gate.edges}
        field[DirectedEdge(1, 0)] = Fraction(99)
        with pytest.raises(ValueError, match="Noncanonical"):
            gate.evaluate_local_green(field, tolerances)

    def test_zero_tolerances_attain_cycle_bound(self) -> None:
        gate = LocalGreenGlobalRedGate(3, [(0, 1), (1, 2), (2, 0)])
        assert gate.sharp_cycle_attains_tolerance_sum(
            {edge: Fraction(0) for edge in gate.edges},
            [(0, 1, 1), (1, 2, 1), (2, 0, 1)],
        )

    def test_plenitude_rejects_swapped_retained_predictions(self) -> None:
        quotient = WitnessedDifferenceQuotient(["x"])
        old = [CandidateModel.from_dict("a", {"x": 0}), CandidateModel.from_dict("b", {"x": 1})]
        swapped = [
            CandidateModel.from_dict("a", {"x": 1}),
            CandidateModel.from_dict("b", {"x": 0}),
            CandidateModel.from_dict("c", {"x": 0}),
        ]
        assert not quotient.plenitude_inflates(old, swapped)

    def test_family_acceptance_preserves_candidate_survivor_status(self) -> None:
        evidence = EvidenceRecord.from_dict("record", {"x": (0, 0)})
        candidate = CandidateModel.from_dict("a", {"x": 0})
        result = FiniteTerminalSelector().select_family(evidence, [candidate])
        assert result.verdict == TerminalVerdict.ACCEPTED
        assert result.evidence_record_id == "record"
        assert result.candidate_ids == ("a",)
        assert result.selected_candidate_id == "a"
        receipts = result.receipts
        assert receipts["a"].evidence_record_id == "record"
        assert receipts["a"].verdict == TerminalVerdict.SURVIVOR

    def test_equivalent_signed_presentations_and_reversed_traversal(self) -> None:
        gate = LocalGreenGlobalRedGate(3, [(0, 1), (1, 2), (2, 0)])
        field = {e: Fraction(i + 1, 7) for i, e in enumerate(gate.edges)}
        ordinary = [(0, 1, 1), (1, 2, 1), (2, 0, 1)]
        reexpressed = [(1, 0, -1), (1, 2, 1), (2, 0, 1)]
        reverse = [(0, 2, 1), (2, 1, 1), (1, 0, 1)]
        assert gate.cycle_holonomy(field, ordinary) == Fraction(6, 7)
        assert gate.cycle_holonomy(field, ordinary) == gate.cycle_holonomy(field, reexpressed)
        assert gate.cycle_holonomy(field, reverse) == Fraction(-6, 7)
        caps = {e: Fraction(1) for e in gate.edges}
        assert gate.sharp_cycle_attains_tolerance_sum(caps, reexpressed)
        assert gate.false_green_witness(reexpressed, caps)
        field[DirectedEdge(1, 0)] = Fraction(99)
        with pytest.raises(ValueError, match="Noncanonical"):
            gate.cycle_holonomy(field, reexpressed)
        caps[DirectedEdge(1, 0)] = Fraction(1)
        with pytest.raises(ValueError, match="Noncanonical"):
            gate.evaluate_local_green({e: 0 for e in gate.edges}, caps)

    def test_backtracking_bound_holds_but_sharpness_contract_refuses(self) -> None:
        gate = LocalGreenGlobalRedGate(3, [(0, 1), (1, 2)])
        walk = [(0, 1, 1), (1, 2, 1), (1, 2, -1), (0, 1, -1)]
        caps = {e: Fraction(1) for e in gate.edges}
        field = {e: Fraction(1, 2) for e in gate.edges}
        assert gate.cycle_holonomy(field, walk) == 0
        assert gate.cycle_defect_within_tolerance_sum(field, caps, walk)
        assert not gate.sharp_cycle_attains_tolerance_sum(caps, walk)
        assert not gate.false_green_witness(walk, caps)

    def test_retained_identity_includes_hidden_model_content(self) -> None:
        quotient = WitnessedDifferenceQuotient(["x"])
        first = CandidateModel.from_dict("a", {"x": 0}, {"hidden": 1})
        changed = CandidateModel.from_dict("a", {"x": 0}, {"hidden": 2})
        extra = CandidateModel.from_dict("b", {"x": 0})
        assert not quotient.plenitude_inflates([first], [changed, extra])
        assert quotient.plenitude_inflates([first], [first, extra])
        with pytest.raises(TypeError):
            first.predictions["x"] = Fraction(99)

    def test_family_context_changes_without_promoting_receipt(self) -> None:
        evidence = EvidenceRecord.from_dict("record", {"x": (0, 0)})
        a = CandidateModel.from_dict("a", {"x": 0})
        b = CandidateModel.from_dict("b", {"x": 0})
        selector = FiniteTerminalSelector()
        unique = selector.select_family(evidence, [a])
        enlarged = selector.select_family(evidence, [a, b])
        assert unique.receipts["a"] == enlarged.receipts["a"]
        assert enlarged.verdict == TerminalVerdict.UNDERDETERMINED
        assert enlarged.candidate_ids == ("a", "b")
        assert enlarged.selected_candidate_id is None
        assert {a.predictions["x"], b.predictions["x"]} == {Fraction(0)}
        empty = selector.select_family(evidence, [])
        assert empty.verdict == TerminalVerdict.REFUSED
        assert empty.candidate_ids == ()
        with pytest.raises(TypeError):
            unique.receipts["b"] = enlarged.receipts["b"]

    def test_graph_domain_rejects_ambiguous_edge_storage(self) -> None:
        for edges in ([(0, 1), (1, 0)], [(0, 1), (0, 1)], [(0, 0)]):
            with pytest.raises(ValueError, match="one orientation"):
                LocalGreenGlobalRedGate(2, edges)
        with pytest.raises(ValueError, match="indices"):
            LocalGreenGlobalRedGate(2, [(0, 2)])
        with pytest.raises(TypeError, match="Boolean"):
            CandidateModel.from_dict("boolean", {"x": True})

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/lean4/Census.lean`
- sha256: `1304776c8ca133daf5fb9399a02a3f81f32ce9243d837a98a740f7b7809fc741`
- words: 26

```lean
import Representation

#print axioms observation_decision_agrees
#print axioms plenitude_inflation
#print axioms cycle_coboundary_holonomy_zero
#print axioms false_green_holonomy
#print axioms false_green_local
#print axioms cycle_defect_bound
#print axioms sharp_cycle_attains
#print axioms unique_acceptance_breaks

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/lean4/lakefile.lean`
- sha256: `b6c80f0a11bbf5658ec7420325f06dc0db07e98e004675991608fa9dc8919727`
- words: 22

```lean
import Lake
open Lake DSL

package «representation_abundance» where
  version := v!"0.1.0"

@[default_target]
lean_lib «RepresentationAbundance» where
  srcDir := "."
  roots := #[`Representation, `Census]

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/lean4/Representation.lean.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/lean4/Representation.lean`
- sha256: `f7e513883be1f5a7f2b64da2ec35b4ad4fc0fe406abf5c1e35c743c0be32cf85`
- words: 782

```lean
/-
Finite statements of the representation-abundance deposit.
Profiles are natural numbers. Closed walks are lists of integer values.
A survivor list is a list of booleans.
-/

def walkHolonomy : List Int → Int
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) + walkHolonomy (b :: rest)

theorem walkHolonomy_telescope :
    ∀ vals : List Int, (hne : vals ≠ []) →
      walkHolonomy vals = vals.getLast hne - vals.head hne
  | [], hne => by simp at hne
  | [_], _ => by simp [walkHolonomy, List.getLast, List.head]
  | a :: b :: rest, _ => by
      have hrest : b :: rest ≠ [] := by simp
      have ih := walkHolonomy_telescope (b :: rest) hrest
      simp [walkHolonomy, List.head, List.getLast, ih]
      omega

theorem cycle_coboundary_holonomy_zero (vals : List Int) (hne : vals ≠ [])
    (hclosed : vals.head hne = vals.getLast hne) :
    walkHolonomy vals = 0 := by
  rw [walkHolonomy_telescope vals hne, hclosed]
  omega

theorem observation_decision_agrees {α β γ : Type} (obs : α → β) (decide : β → γ)
    (s1 s2 : α) (h : obs s1 = obs s2) :
    decide (obs s1) = decide (obs s2) := by
  rw [h]

theorem plenitude_inflation (n d n' : Nat) (hd : 0 < d) (hn : n < n') :
    n * d < n' * d :=
  Nat.mul_lt_mul_of_pos_right hn hd

theorem false_green_holonomy (k : Nat) (eps : Int) (hk : 3 ≤ k) (he : 0 < eps) :
    0 < (k : Int) * eps := by
  have hkI : (0 : Int) < k := by omega
  exact Int.mul_pos hkI he

theorem false_green_local (eps tau : Int) (he : 0 < eps) (ht : eps < tau) :
    eps.natAbs ≤ tau.natAbs := by
  cases eps with
  | ofNat a =>
    cases tau with
    | ofNat b =>
      simp [Int.natAbs] at he ht ⊢
      omega
    | negSucc _ =>
      omega
  | negSucc _ =>
    omega

def tripleHolonomy : List (Int × Int × Nat) → Int
  | [] => 0
  | (s, w, _) :: rest => s * w + tripleHolonomy rest

def tripleTau : List (Int × Int × Nat) → Nat
  | [] => 0
  | (_, _, t) :: rest => t + tripleTau rest

theorem natAbs_signed_one (s w : Int) (hs : s = 1 ∨ s = -1) :
    (s * w).natAbs = w.natAbs := by
  cases hs with
  | inl h => simp [h]
  | inr h => simp [h]

theorem cycle_defect_bound :
    ∀ rows : List (Int × Int × Nat),
      (∀ r ∈ rows, r.fst = 1 ∨ r.fst = -1) →
      (∀ r ∈ rows, r.snd.fst.natAbs ≤ r.snd.snd) →
      (tripleHolonomy rows).natAbs ≤ tripleTau rows
  | [], _, _ => by simp [tripleHolonomy, tripleTau]
  | (s, w, t) :: rest, hsign, hcap => by
      have hs : s = 1 ∨ s = -1 := hsign (s, w, t) (by simp)
      have hw : w.natAbs ≤ t := hcap (s, w, t) (by simp)
      have hsign' : ∀ r ∈ rest, r.fst = 1 ∨ r.fst = -1 := by
        intro r hr
        exact hsign r (by simp [hr])
      have hcap' : ∀ r ∈ rest, r.snd.fst.natAbs ≤ r.snd.snd := by
        intro r hr
        exact hcap r (by simp [hr])
      have ih := cycle_defect_bound rest hsign' hcap'
      have hmul := natAbs_signed_one s w hs
      simp [tripleHolonomy, tripleTau] at ih ⊢
      calc (s * w + tripleHolonomy rest).natAbs
          ≤ (s * w).natAbs + (tripleHolonomy rest).natAbs := Int.natAbs_add_le _ _
        _ = w.natAbs + (tripleHolonomy rest).natAbs := by rw [hmul]
        _ ≤ t + tripleTau rest := Nat.add_le_add hw ih

def sharpRows : List Nat → List (Int × Int × Nat)
  | [] => []
  | t :: ts => (1, Int.ofNat t, t) :: sharpRows ts

theorem sharp_holonomy : ∀ taus : List Nat,
    tripleHolonomy (sharpRows taus) = Int.ofNat (tripleTau (sharpRows taus))
  | [] => by simp [sharpRows, tripleHolonomy, tripleTau]
  | t :: ts => by
      simp [sharpRows, tripleHolonomy, tripleTau, sharp_holonomy ts]

theorem sharp_cycle_attains (taus : List Nat) :
    (tripleHolonomy (sharpRows taus)).natAbs = tripleTau (sharpRows taus) := by
  rw [sharp_holonomy taus]
  simp [Int.natAbs]

def survivorCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + survivorCount bs

theorem survivorCount_append_true (bs : List Bool) :
    survivorCount (bs ++ [true]) = survivorCount bs + 1 := by
  induction bs with
  | nil => simp [survivorCount]
  | cons b tl ih =>
    cases b <;> simp [survivorCount, ih, Nat.add_assoc, Nat.add_left_comm]

theorem unique_acceptance_breaks (bs : List Bool) (h : survivorCount bs = 1) :
    survivorCount (bs ++ [true]) = 2 := by
  rw [survivorCount_append_true, h]

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/build_paper_artifacts.py`
- sha256: `e12376c9084b79d342b7e16897de5495c4842a74174d1e2e3ebfb97850c248b7`
- words: 43
- also_byte_identical:
  - `atlas/archive/070_pea/100_role_non_impersonation_and_authority_preservation/scripts/build_paper_artifacts.py`

```python
#!/usr/bin/env python3
"""Compatibility entry point: all publication builds now pass through the math spine."""
from pathlib import Path
import argparse
from paper_spine import build

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true", help="Deprecated: a complete checked build is always performed")
    parser.parse_args()
    build(Path(__file__).resolve().parents[1])

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/build_pdf.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/build_pdf.py`
- sha256: `91e390fcd15c1617e7940c744ed37e10b817a243a25daf75ab86e208c2e49c27`
- words: 27
- also_byte_identical:
  - `atlas/archive/070_pea/100_role_non_impersonation_and_authority_preservation/scripts/build_pdf.py`
  - `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/scripts/build_pdf.py`
  - `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/scripts/build_pdf.py`
  - `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/scripts/build_pdf.py`
  - `atlas/archive/070_pea/180_the_anomalon_boundary/scripts/build_pdf.py`
  - `atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/scripts/build_pdf.py`
  - `atlas/archive/100_cognitive_warfare/020_contextual_prediction_and_self_certification/scripts/build_pdf.py`
  - `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/scripts/build_pdf.py`

```python
#!/usr/bin/env python3
"""Build only after the canonical math spine and every source occurrence agree."""
from pathlib import Path
from paper_spine import build

if __name__ == "__main__":
    build(Path(__file__).resolve().parents[1])

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/paper_spine.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/paper_spine.py`
- sha256: `d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f`
- words: 1964
- also_byte_identical:
  - `atlas/archive/070_pea/100_role_non_impersonation_and_authority_preservation/scripts/paper_spine.py`
  - `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/scripts/paper_spine.py`
  - `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/scripts/paper_spine.py`
  - `atlas/archive/070_pea/180_the_anomalon_boundary/scripts/paper_spine.py`
  - `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/scripts/paper_spine.py`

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
    spine.write_text(intro, encoding="utf-8")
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
        source.write_text(tex, encoding="utf-8")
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
    md.with_suffix(".tex").write_text(tex, encoding="utf-8")
    md.with_suffix(".txt").write_text(plain, encoding="utf-8")
    md.with_suffix(".pdf").write_bytes(pdf_data)
    docs = root / "docs"; docs.mkdir(exist_ok=True)
    (docs / "rendered_text.txt").write_text(pdf_text, encoding="utf-8")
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

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/scripts/regen_sha256sums.py`
- sha256: `954fb289ae8d1d630d374a19db8fd21d8c9937c94684c11456181bc29ed2a462`
- words: 310
- also_byte_identical:
  - `atlas/archive/070_pea/100_role_non_impersonation_and_authority_preservation/scripts/regen_sha256sums.py`

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the deposit checksum manifest.

A cryptographic hash match certifies only that the bytes on disk match the recorded digest.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

MANIFEST_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "dist",
    "build",
    "htmlcov",
    "dev_rips",
    "rt",
}

EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".zip", ".sha256"}
EXCLUDED_NAMES = {".coverage"}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    for p in root.rglob("*"):
        if not p.is_file() or p.is_symlink():
            continue
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS for part in rel.parts):
            continue
        if p.suffix in EXCLUDED_SUFFIXES:
            continue
        if p.name in EXCLUDED_NAMES:
            continue
        if rel.as_posix() == MANIFEST_NAME:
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


def _parse(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in text.splitlines():
        line = line.rstrip("\r")
        if not line.strip():
            continue
        digest, _, path = line.partition("  ")
        out[path] = digest
    return out


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    fresh = render(root)
    if "--check" in argv:
        if not manifest.is_file():
            print(f"FAIL: {MANIFEST_NAME} is missing from {root}")
            return 1
        committed = manifest.read_bytes().decode("utf-8")
        if committed == fresh:
            n = fresh.count("\n")
            print(f"OK: {MANIFEST_NAME} matches the tree ({n} files)")
            return 0
        committed_map = _parse(committed)
        fresh_map = _parse(fresh)
        for path in sorted(set(committed_map) | set(fresh_map)):
            a, b = committed_map.get(path), fresh_map.get(path)
            if a is None:
                print(f"FAIL: not listed in {MANIFEST_NAME}: {path}")
            elif b is None:
                print(f"FAIL: listed but absent from tree: {path}")
            elif a != b:
                print(f"FAIL: hash mismatch: {path}")
            return 1
    manifest.write_bytes(fresh.encode("utf-8"))
    print(f"wrote {MANIFEST_NAME}: {fresh.count(chr(10))} files")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/tools/rebuild_release.py.md`

- original: `atlas/archive/070_pea/090_representation_abundance_is_not_physical_authority/tools/rebuild_release.py`
- sha256: `82fb7330636940bb69a87a3113b55a72b3fc9d032d7f9d964f33357ddfda3e7c`
- words: 1236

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
            spec.loader.exec_module(dp)
            excluded_dirs = {
                ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
                ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
                "dist", "build", "htmlcov", "dev_rips", "rt", "target", "b", "scratch",
                "_support", "evidence", "reconstruction_v1",
            }
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp"}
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
            archive_entries = sorted(
                [*sums_entries, ("SHA256SUMS", sha256_file(sums))]
            )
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
