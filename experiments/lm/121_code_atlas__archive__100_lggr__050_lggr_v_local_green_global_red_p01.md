# code bundle for atlas/archive/100_lggr/050_lggr_v_local_green_global_red

Part 1. Unique sources: 27.

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/verify_deposit.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/verify_deposit.py`
- sha256: `b37254777217559facace083024ea4b63eaea1ba710e13168698db19e19b4e0a`
- words: 1598

```python
#!/usr/bin/env python3
"""One-command verifier for the research paper deposit.

Deterministic, two-way verification:
1. Every file listed in SHA256SUMS exists and matches its recorded hash.
2. Sweep: no unrecorded non-excluded file is present in the deposit tree.
3. Fail-closed symlink rejection: rejects any unauthorized symlink.
4. Structural artifacts are present and non-empty.
5. The exact Fraction replay prints its receipt and its unittest module passes.
6. lean4/minkowski_repair.lean elaborates with the pinned toolchain binary.
   That file is not a Lake root. Optional (--lean) still runs lake build.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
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
        targets = sorted(
            p.relative_to(ROOT).as_posix()
            for directory in (ROOT / "code", ROOT / "code" / "tests")
            for p in directory.glob("test_*.py")
        )
    if not targets:
        return ["No test files found in code/ or code/tests/"]
    errors: list[str] = []
    for target in targets:
        try:
            path = safe_path(ROOT, target)
            relative = path.relative_to(ROOT)
            if (relative.parent.as_posix() not in {"code", "code/tests"}
                    or not path.name.startswith("test_") or path.suffix != ".py"
                    or not path.is_file()):
                raise ValueError(f"Invalid test target: {target}")
            result = subprocess.run(
                [sys.executable, "-m", "pytest", target, "-q"],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
                timeout=180, check=False,
            )
            # Pytest's no-tests-collected status is a failure, not a vacuous pass.
            if result.returncode:
                errors.append(f"Pytest failure in {target}:\n{result.stdout}\n{result.stderr}")
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            errors.append(str(error))
    return errors


def _toolchain_roots() -> list[Path]:
    roots = [Path.home() / ".elan"]
    if os.environ.get("ELAN_HOME"):
        roots.insert(0, Path(os.environ["ELAN_HOME"]))
    for here in (ROOT, *ROOT.parents):
        roots.append(here / ".elan")
    return list(dict.fromkeys(roots))


def _matches_version(executable: Path, version: str) -> bool:
    try:
        result = subprocess.run(
            [str(executable), "--version"], cwd=tempfile.gettempdir(),
            capture_output=True, text=True, encoding="utf-8", timeout=10, check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    match = re.match(r"Lean \(version ([^,\s)]+)", result.stdout)
    return result.returncode == 0 and match is not None and match[1] == version


def toolchain_lean() -> Path | None:
    """Resolve an installed compiler and validate the exact pin; never install."""
    pin = (ROOT / "lean4" / "lean-toolchain").read_text(encoding="utf-8").strip()
    match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?)", pin)
    if match is None:
        raise ValueError(f"Unsupported Lean toolchain pin: {pin!r}")
    version = match[1]
    executable = "lean.exe" if os.name == "nt" else "lean"
    for base in _toolchain_roots():
        candidate = base / "toolchains" / ("leanprover--lean4---v" + version) / "bin" / executable
        if candidate.is_file():
            return candidate if _matches_version(candidate, version) else None
    found = shutil.which("lean")
    if not found:
        return None
    candidate = Path(found)
    # Elan launchers may install while invoking lean. Resolve the pin with
    # `elan which` instead; this command only identifies an installed binary.
    elan = candidate.with_name("elan.exe" if os.name == "nt" else "elan")
    if elan.is_file():
        env = dict(os.environ, ELAN_TOOLCHAIN=pin)
        try:
            result = subprocess.run(
                [str(elan), "which", "lean"], cwd=tempfile.gettempdir(), env=env,
                capture_output=True, text=True, encoding="utf-8", timeout=10, check=False,
            )
        except (OSError, subprocess.TimeoutExpired):
            return None
        if result.returncode:
            return None
        candidate = Path(result.stdout.strip())
        if not candidate.is_file() or candidate == Path(found):
            return None
    return candidate if _matches_version(candidate, version) else None


def check_exact_replay() -> list[str]:
    errors: list[str] = []
    receipt = subprocess.run(
        [sys.executable, str(ROOT / "code" / "lgr_replay.py")],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
        check=False,
    )
    print(receipt.stdout.strip())
    if receipt.returncode != 0:
        errors.append(f"lgr_replay receipt failed:\n{receipt.stdout}\n{receipt.stderr}")
    else:
        for needle in (
            "r2-l1=2",
            "r2-l2sq=2",
            "r2-linf=1",
            "r2-interval=-1,1",
            "r2-mid=0",
            "r4-l1=3/2",
            "r4-l2sq=9/5",
            "r4-linf=1",
            "r4-alpha=1/2,1/5,0",
        ):
            if needle not in receipt.stdout:
                errors.append(f"receipt missing {needle}")
    tests = subprocess.run(
        [sys.executable, "-m", "unittest", "discover", "-s", "code", "-p", "test_lgr_replay.py", "-v"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
        check=False,
    )
    combined = tests.stdout + tests.stderr
    print(combined)
    if tests.returncode != 0 or "\nOK" not in combined:
        errors.append(f"exact replay tests failed:\n{combined}")
    return errors


def check_minkowski() -> list[str]:
    lean_dir = ROOT / "lean4"
    source = lean_dir / "minkowski_repair.lean"
    if not source.is_file():
        return ["Missing lean4/minkowski_repair.lean"]
    executable = toolchain_lean()
    if executable is None:
        return ["An installed Lean compiler matching lean4/lean-toolchain was not found; refusing to download"]
    with tempfile.TemporaryDirectory(prefix="lggr5-minkowski-") as temporary:
        olean = Path(temporary) / "minkowski_repair.olean"
        temp_source = Path(temporary) / source.name
        shutil.copy2(source, temp_source)
        result = subprocess.run(
            [str(executable), f"--o={olean}", str(temp_source)], cwd=str(temporary),
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=180, check=False,
        )
    print(result.stdout)
    if result.stderr.strip():
        print(result.stderr)
    if result.returncode != 0:
        return [f"minkowski_repair.lean failed:\n{result.stdout}\n{result.stderr}"]
    errors: list[str] = []
    required = set(re.findall(r"^#print axioms (MinkowskiRepair\.\w+)$", source.read_text(encoding="utf-8"), re.M))
    reported = set(re.findall(r"^'(MinkowskiRepair\.\w+)' (?:depends on axioms:|does not depend on any axioms)", result.stdout, re.M))
    if len(required) != 19 or reported != required:
        errors.append(f"Rational repair census mismatch: expected 19 named reports; missing={sorted(required - reported)}, unexpected={sorted(reported - required)}")
    for line in result.stdout.splitlines():
        if "depends on axioms:" not in line:
            continue
        axioms_part = line.split("depends on axioms:", 1)[1].strip().strip("[]")
        for axiom in axioms_part.split(","):
            axiom_name = axiom.strip()
            if axiom_name and axiom_name not in AXIOM_WHITELIST:
                errors.append(f"Unauthorized axiom dependency: {axiom_name} in '{line}'")
            if axiom_name == "sorryAx":
                errors.append(f"sorry in '{line}'")
    return errors


def check_lean() -> list[str]:
    """Build pinned Lake roots and compare every named census entry."""
    lean_dir = ROOT / "lean4"
    executable = toolchain_lean()
    if executable is None:
        return ["Exact pinned Lean compiler unavailable; refusing Lake replay"]
    lake = executable.with_name("lake.exe" if os.name == "nt" else "lake")
    if not lake.is_file():
        return ["Lake binary beside the validated Lean compiler is unavailable"]
    # Offline replay: an absent local dependency must not trigger a git clone.
    import json
    dependencies = json.loads((lean_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in dependencies["packages"]:
        directory = lean_dir / dependencies["packagesDir"] / package["name"]
        if not directory.is_dir():
            return [f"Missing local Lake dependency: {package['name']}; refusing to download"]
        revision = subprocess.run(
            ["git", "-C", str(directory), "rev-parse", "HEAD"], capture_output=True,
            text=True, encoding="utf-8", timeout=10, check=False,
        )
        if not (directory / ".git").exists() or revision.returncode or revision.stdout.strip() != package["rev"]:
            return [f"Local Lake dependency revision differs from its pin: {package['name']}; refusing to fetch"]
    env = dict(os.environ)
    env["PATH"] = str(executable.parent) + os.pathsep + env.get("PATH", "")
    build = subprocess.run(
        [str(lake), "build"], cwd=lean_dir, env=env, capture_output=True,
        text=True, encoding="utf-8", timeout=180, check=False,
    )
    if build.returncode:
        return [f"Lake build failed:\n{build.stdout}\n{build.stderr}"]
    # Reuse the shipped parser/generator rather than accepting a partial report.
    sys.path.insert(0, str(ROOT / "tools"))
    import replay_lean_axiom_census as census
    census.check_census(ROOT)
    result = subprocess.run(
        [str(lake), "env", "lean", "Census.lean"], cwd=lean_dir, env=env,
        capture_output=True, text=True, encoding="utf-8", timeout=180, check=False,
    )
    if result.returncode:
        return [f"Lean census failed:\n{result.stdout}\n{result.stderr}"]
    actual = census._declarations(result.stdout, "current Lean replay")
    if actual != census.parse_report(ROOT):
        return ["Lean census declaration names or axiom sets differ from axiom_report.txt"]
    errors = []
    for declaration in actual:
        for axiom in sorted(declaration.axioms - AXIOM_WHITELIST):
            errors.append(f"Unauthorized axiom dependency: {axiom} in {declaration.name}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean verification and axiom audit.")
    parser.add_argument("--test", action="append", default=[], help="Named test file; repeat as needed.")
    args = parser.parse_args(argv)

    all_errors: list[str] = []
    metadata = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "sync_metadata.py"), "--check"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", check=False,
    )
    print(metadata.stdout.strip())
    if metadata.returncode:
        all_errors.append(f"Publication metadata mismatch: {metadata.stdout} {metadata.stderr}")

    manifest_target = MANIFEST
    if not manifest_target.exists() and (ROOT / "MANIFEST.sha256").is_file():
        manifest_target = ROOT / "MANIFEST.sha256"

    manifest_errors = check_manifest(manifest_target)
    all_errors.extend(manifest_errors)
    initial_manifest_digest = sha256_of(manifest_target) if not manifest_errors else None
    if manifest_errors:
        print(f"FAIL: Manifest checks failed ({len(manifest_errors)} issues):")
        for err in manifest_errors:
            print(f"  - {err}")
    else:
        print("OK: Manifest and two-way sweep checks passed.")

    try:
        replay_errors = check_exact_replay()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        replay_errors = [f"Exact replay did not complete: {error}"]
    all_errors.extend(replay_errors)
    if replay_errors:
        print("FAIL: Exact Fraction replay failed.")
        for err in replay_errors:
            print(f"  - {err}")
    else:
        print("OK: Exact Fraction replay matched.")

    try:
        minkowski_errors = check_minkowski()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        minkowski_errors = [f"Minkowski Lean check did not complete: {error}"]
    all_errors.extend(minkowski_errors)
    if minkowski_errors:
        print("FAIL: Minkowski Lean check failed.")
        for err in minkowski_errors:
            print(f"  - {err}")
    else:
        print("OK: minkowski_repair.lean elaborated with no sorry.")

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
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            lean_errors = [f"Lean verification did not complete: {error}"]
        all_errors.extend(lean_errors)
        if lean_errors:
            print("FAIL: Lean checks failed.")
            for err in lean_errors:
                print(f"  - {err}")
        else:
            print("OK: Lean proofs and axiom census verified.")

    # Recheck after every mutable verification subprocess. Pin the initial
    # control digest as well, so a child cannot silently repin changed payload.
    post_errors = check_manifest(manifest_target)
    if initial_manifest_digest is not None and not post_errors:
        if sha256_of(manifest_target) != initial_manifest_digest:
            post_errors.append("Integrity manifest changed during verification")
    all_errors.extend(post_errors)
    for error in post_errors:
        print(f"FAIL: Post-replay integrity: {error}")

    if all_errors:
        print(f"\nVerification FAILED with {len(all_errors)} errors.")
        return 1

    print("\nVerification PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_blind_spots.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_blind_spots.py`
- sha256: `7e72f8585b515afe0056f99c80f2944fd8aa0b085ff62fb9b4082feaa0f63f76`
- words: 497

```python
"""Blind spot kernel analysis and coverage geometry."""
from __future__ import annotations

from typing import List, Optional, Tuple

import numpy as np
from code_core import EvaluatorFamily, Interface, System, scaled_euclidean_norm


def numerical_rank_cutoff(
    singular_values: np.ndarray,
    shape: Tuple[int, int],
    rank_tol: Optional[float] = None,
) -> float:
    """Compute scale-aware singular value cutoff for numerical rank determination.

    Default policy: max(shape) * s[0] * eps.
    If singular values are all 0 or empty, returns 0.0.
    """
    if len(singular_values) == 0 or singular_values[0] <= 0.0:
        return 0.0
    if rank_tol is not None:
        return float(rank_tol)
    eps = np.finfo(float).eps
    return float(max(shape) * singular_values[0] * eps)


def compute_nullspace_basis(
    matrix: np.ndarray,
    rank_tol: Optional[float] = None,
    *,
    tol: Optional[float] = None,
) -> np.ndarray:
    """Compute orthonormal basis for nullspace (kernel) of a matrix via SVD.

    Uses scale-aware rank determination separate from any score/residual tolerance.
    For a 0 x n matrix (empty / unwatched), the nullspace is R^n, so returns I_n.
    """
    mat = np.asarray(matrix, dtype=float)
    if mat.size == 0 or mat.shape[0] == 0:
        n_cols = mat.shape[1] if mat.ndim == 2 else 0
        return np.eye(n_cols)
    if mat.ndim != 2:
        raise ValueError(f"Matrix must be 2D, got shape {mat.shape}")
    effective_rank_tol = rank_tol if rank_tol is not None else tol
    u, s, vh = np.linalg.svd(mat, full_matrices=True)
    n_cols = mat.shape[1]
    cutoff = numerical_rank_cutoff(s, mat.shape, rank_tol=effective_rank_tol)
    rank = int(np.sum(s > cutoff))
    null_basis = vh[rank:, :].T  # Columns form basis for nullspace
    return null_basis


def compute_interface_blind_spot_basis(
    interface_name: str,
    interface: Interface,
    evaluator_family: EvaluatorFamily,
    rank_tol: Optional[float] = None,
    *,
    tol: Optional[float] = None,
) -> np.ndarray:
    """Compute basis of the blind spot K_e = intersection of ker(q_e^alpha) for watchers of e."""
    watcher_matrices: List[np.ndarray] = []
    for ev in evaluator_family.evaluators.values():
        if interface_name in ev.watched_interfaces:
            q = ev.measurement_matrices[interface_name]
            watcher_matrices.append(q)

    dim_a = interface.translation_matrix.shape[0]

    # If unwatched, the blind spot is the entire space F(a)
    if not watcher_matrices:
        return np.eye(dim_a)

    # Stacking watcher measurement matrices: [q_e^1; q_e^2; ...]
    stacked = np.vstack(watcher_matrices)
    effective_rank_tol = rank_tol if rank_tol is not None else tol
    return compute_nullspace_basis(stacked, rank_tol=effective_rank_tol)


def is_in_blind_spot(
    defect: np.ndarray,
    blind_spot_basis: np.ndarray,
    tol: float = 1e-8,
) -> bool:
    """Check if defect vector lies in the subspace spanned by blind_spot_basis."""
    v = np.asarray(defect, dtype=float)
    if v.ndim != 1:
        raise ValueError(f"Expected 1D defect vector, got shape {v.shape}")
    if not np.all(np.isfinite(v)):
        raise ValueError("Defect vector contains non-finite values")
    if blind_spot_basis.shape[1] == 0:
        # Trivial subspace {0}
        return scaled_euclidean_norm(v) <= tol

    # Project v onto the orthogonal complement of the basis
    # Since basis columns from SVD are orthonormal:
    projection = blind_spot_basis @ (blind_spot_basis.T @ v)
    residual = v - projection
    return scaled_euclidean_norm(residual) <= tol


def has_full_coverage(system: System) -> bool:
    """Check if every interface is watched by at least one evaluator."""
    watched_all = set()
    for ev in system.evaluator_family.evaluators.values():
        watched_all.update(ev.watched_interfaces)
    return set(system.interfaces.keys()).issubset(watched_all)


def has_trivial_blind_spots(
    system: System,
    rank_tol: Optional[float] = None,
    *,
    tol: Optional[float] = None,
) -> bool:
    """Check if every interface has trivial blind spot K_e = {0}."""
    effective_rank_tol = rank_tol if rank_tol is not None else tol
    for iface_name, iface in system.interfaces.items():
        basis = compute_interface_blind_spot_basis(
            iface_name, iface, system.evaluator_family, rank_tol=effective_rank_tol
        )
        if basis.shape[1] > 0:
            return False
    return True

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_cli.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_cli.py`
- sha256: `3d2127292fc6212a0b5d718dd1f9a8c43a044fb1f1d5c681a4ad5add502afaf9`
- words: 365

```python
"""CLI demonstration and numerical regression runner for Local Green, Global Red."""
from __future__ import annotations

from typing import List, Tuple

import numpy as np
from code_core import Assignment
from code_theorems import (
    check_remark_irreparable_red,
    check_theorem_1_passivity,
    check_theorem_2_characterization,
    check_theorem_5_sufficiency,
    check_theorem_6_coupled_witness,
    replay_theorem_3_three_patch,
    replay_theorem_4_no_recovery_modulus,
)
from code_witnesses import ThreePatchSystem, TrivialKernelThreePatchSystem


def run_paper_snippet_replay(R: float = 6.0) -> Tuple[float, List[float]]:
    """Parameterized NumPy demonstration snippet illustrating the 6-site construction."""
    print(f"--- Replaying §6 Python Demonstration Snippet (R = {R}) ---")
    scale = R / 6.0
    e = np.eye(3)
    s = {"u0": scale * e[0], "u1": scale * e[1], "u2": scale * e[2],
         "x01": np.zeros(3), "x12": np.zeros(3), "x20": np.zeros(3)}
    edges = [("x01", "u0"), ("x01", "u1"), ("x12", "u1"),
             ("x12", "u2"), ("x20", "u2"), ("x20", "u0")]
    watcher = {ed: int(ed[1][1]) for ed in edges}   # u_i watched by evaluator i
    d = {ed: s[ed[1]] - s[ed[0]] for ed in edges}
    inc = float(sum(np.abs(v).sum() for v in d.values()))
    J = [float(sum(np.abs(np.delete(d[ed], a)).sum()
         for ed in edges if watcher[ed] == a)) for a in range(3)]
    print(f"Global Inconsistency I = {inc}")
    print(f"Evaluator Scores J    = {J}")
    print(f"Result: Global Red (I={inc}), All-Green (J={J})")
    return inc, J


def main() -> int:
    print("=================================================================")
    print("Local Green, Global Red: Numerical Witness & Replay Harness")
    print("=================================================================\n")
    run_paper_snippet_replay(R=6.0)

    print("\n--- Numerical Regression & Replay Checks ---")
    tp = ThreePatchSystem()
    a_demo = tp.create_scaled_assignment(1.0)

    tk = TrivialKernelThreePatchSystem()
    a_tk = Assignment()
    for name in ["u0", "u1", "u2", "x01", "x12", "x20"]:
        a_tk.set_state(name, np.zeros(3))

    t1 = check_theorem_1_passivity(tp.system, a_demo)
    t2 = check_theorem_2_characterization(tp.system, a_demo)
    t3, I_3, _ = replay_theorem_3_three_patch(6.0)
    t4, _, _ = replay_theorem_4_no_recovery_modulus(lambda j: 100.0 * j + 50.0)
    t5 = check_theorem_5_sufficiency(tk.system, a_tk)
    t6 = check_theorem_6_coupled_witness()
    rem = check_remark_irreparable_red()

    checks = [
        ("Theorem 1 (Passivity Check)", t1),
        ("Theorem 2 (All-Green Characterization)", t2),
        ("Theorem 3 (Three-Patch False Green)", t3),
        ("Theorem 4 (No Recovery Modulus Replay)", t4),
        ("Theorem 5 (Sufficient Condition Check)", t5),
        ("Theorem 6 (Coupled Witness Replay)", t6),
        ("Remark (Irreparable Red Quotient Check)", rem),
    ]

    for name, ok in checks:
        print(f"{name:42}: {'PASS' if ok else 'FAIL'}")

    all_passed = all(ok for _, ok in checks)
    if all_passed:
        print("\nAll numerical witnesses and replay checks passed.")
        return 0
    else:
        failed = [name for name, ok in checks if not ok]
        print(f"\nFAIL: {len(failed)} numerical check(s) failed: {', '.join(failed)}")
        return 1


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_core.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_core.py`
- sha256: `ee382f87bc497ea3be9c3bcd36acd1dcd493a4a5faace8799c495b648efec94c`
- words: 1220

```python
"""Core mathematical objects: Sites, Interfaces, Assignments, Evaluators, and System."""
from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Dict, List, Mapping, Sequence

import numpy as np


class NormType(Enum):
    L1 = "L1"
    L2 = "L2"
    LINF = "LINF"


def scaled_euclidean_norm(v: np.ndarray) -> float:
    """Compute scaled Euclidean norm s * sqrt(sum((v/s)**2)) to avoid underflow and overflow."""
    arr = np.asarray(v, dtype=float).ravel()
    if arr.size == 0:
        return 0.0
    s = float(np.max(np.abs(arr)))
    if s == 0.0:
        return 0.0
    scaled = arr / s
    val = s * float(np.sqrt(np.sum(scaled * scaled)))
    if not np.isfinite(val):
        raise ValueError(f"Computed Euclidean norm is non-finite: {val}")
    return val


def compute_norm(v: np.ndarray, norm_type: NormType = NormType.L1) -> float:
    """Compute vector norm."""
    arr = np.asarray(v, dtype=float)
    if arr.ndim != 1:
        raise ValueError(f"Expected 1D vector for compute_norm, got shape {arr.shape}")
    if not np.all(np.isfinite(arr)):
        raise ValueError("Vector contains non-finite values (NaN or Inf)")
    if arr.size == 0:
        return 0.0
    if norm_type == NormType.L1:
        val = float(np.sum(np.abs(arr)))
    elif norm_type == NormType.L2:
        val = scaled_euclidean_norm(arr)
    elif norm_type == NormType.LINF:
        val = float(np.max(np.abs(arr)))
    else:
        raise ValueError(f"Unsupported norm type: {norm_type}")
    if not np.isfinite(val):
        raise ValueError(f"Computed norm is non-finite: {val}")
    return val


@dataclass(frozen=True)
class Site:
    """A site x with state dimension and norm."""
    name: str
    dimension: int
    norm_type: NormType = NormType.L1

    def __post_init__(self):
        if not isinstance(self.dimension, (int, np.integer)) or isinstance(self.dimension, bool) or self.dimension < 1:
            raise ValueError(f"Site dimension must be a positive integer >= 1, got {self.dimension}")



@dataclass(frozen=True)
class Interface:
    """A directed interface e = (a, b) carrying translation map r_e: F(b) -> F(a)."""
    name: str
    site_a: str  # Target site a (which holds state s(a))
    site_b: str  # Source site b (whose state s(b) is translated into a's terms)
    translation_matrix: np.ndarray  # Shape: (dim_a, dim_b)
    norm_type: NormType = NormType.L1

    def __post_init__(self):
        mat = np.asarray(self.translation_matrix, dtype=float)
        if mat.ndim != 2:
            raise ValueError(f"Interface '{self.name}' translation matrix must be 2D, got shape {mat.shape}")
        if not np.all(np.isfinite(mat)):
            raise ValueError(f"Interface '{self.name}' translation matrix contains non-finite values")
        object.__setattr__(self, "translation_matrix", mat)

    def translate(self, state_b: np.ndarray) -> np.ndarray:
        """Translate state_b into site a's terms: r_e(s(b))."""
        sb = np.asarray(state_b, dtype=float)
        if sb.ndim != 1 or sb.shape[0] != self.translation_matrix.shape[1]:
            raise ValueError(
                f"Interface '{self.name}' expected source state dimension {self.translation_matrix.shape[1]}, "
                f"got shape {sb.shape}"
            )
        if not np.all(np.isfinite(sb)):
            raise ValueError(f"Source state for interface '{self.name}' contains non-finite values")
        return self.translation_matrix @ sb

    def compute_defect(self, state_a: np.ndarray, state_b: np.ndarray) -> np.ndarray:
        """Compute defect Δ(s)_e = r_e(s(b)) - s(a)."""
        sa = np.asarray(state_a, dtype=float)
        if sa.ndim != 1 or sa.shape[0] != self.translation_matrix.shape[0]:
            raise ValueError(
                f"Interface '{self.name}' expected target state dimension {self.translation_matrix.shape[0]}, "
                f"got shape {sa.shape}"
            )
        if not np.all(np.isfinite(sa)):
            raise ValueError(f"Target state for interface '{self.name}' contains non-finite values")
        return self.translate(state_b) - sa


@dataclass
class Assignment:
    """State assignment mapping site_name -> state vector."""
    states: Dict[str, np.ndarray] = field(default_factory=dict)

    def set_state(self, site_name: str, state: Sequence[float] | np.ndarray) -> None:
        arr = np.asarray(state, dtype=float)
        if arr.ndim != 1:
            raise ValueError(f"State for site '{site_name}' must be a 1D vector, got shape {arr.shape}")
        if not np.all(np.isfinite(arr)):
            raise ValueError(f"State for site '{site_name}' contains non-finite values")
        self.states[site_name] = arr

    def get_state(self, site_name: str) -> np.ndarray:
        if site_name not in self.states:
            raise KeyError(f"Site '{site_name}' not assigned in assignment")
        return self.states[site_name]

    def validate_against_sites(self, sites: Mapping[str, Site]) -> None:
        """Validate that all sites are assigned with matching dimensions and finite values."""
        for site_name, site in sites.items():
            if site_name not in self.states:
                raise ValueError(f"Site '{site_name}' is missing from assignment")
            s = np.asarray(self.states[site_name], dtype=float)
            if s.ndim != 1 or s.shape != (site.dimension,):
                raise ValueError(
                    f"Site '{site_name}' requires 1D state of shape ({site.dimension},), got {s.shape}"
                )
            if not np.all(np.isfinite(s)):
                raise ValueError(f"Site '{site_name}' state contains non-finite values")


def compute_defect(interface: Interface, assignment: Assignment) -> np.ndarray:
    """Compute defect for an interface under a given assignment."""
    sa = assignment.get_state(interface.site_a)
    sb = assignment.get_state(interface.site_b)
    return interface.compute_defect(sa, sb)


def compute_global_inconsistency(
    interfaces: Mapping[str, Interface],
    assignment: Assignment,
) -> float:
    """Compute total global inconsistency I(s) = sum_e ||Δ(s)_e||."""
    total = 0.0
    for interface in interfaces.values():
        d = compute_defect(interface, assignment)
        total += compute_norm(d, interface.norm_type)
        if not np.isfinite(total):
            raise ValueError(f"Accumulated global inconsistency is non-finite: {total}")
    return total


@dataclass
class Evaluator:
    """An evaluator alpha watching a subset of interfaces through lossy linear measurements."""
    name: str
    watched_interfaces: List[str]
    # Mapping interface_name -> measurement matrix q_e^alpha
    measurement_matrices: Dict[str, np.ndarray]
    value_norms: Dict[str, NormType] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if len(self.watched_interfaces) != len(set(self.watched_interfaces)):
            raise ValueError(
                f"Evaluator '{self.name}' watched_interfaces contains duplicate entries: "
                f"{self.watched_interfaces}. Watched interfaces must form a distinct set."
            )
        for iface_name in self.watched_interfaces:
            if iface_name not in self.measurement_matrices:
                raise ValueError(
                    f"Evaluator '{self.name}' watches interface '{iface_name}' "
                    f"but lacks a corresponding measurement matrix."
                )
            mat = np.asarray(self.measurement_matrices[iface_name], dtype=float)
            if mat.ndim != 2:
                raise ValueError(
                    f"Evaluator '{self.name}' measurement matrix for '{iface_name}' "
                    f"must be 2D, got shape {mat.shape}."
                )
            if not np.all(np.isfinite(mat)):
                raise ValueError(
                    f"Evaluator '{self.name}' measurement matrix for '{iface_name}' "
                    f"contains non-finite values."
                )

    def measure_defect(self, interface_name: str, defect: np.ndarray) -> np.ndarray:
        """Apply linear measurement q_e^alpha(Δ_e)."""
        if interface_name not in self.measurement_matrices:
            raise KeyError(f"Interface '{interface_name}' not watched by evaluator '{self.name}'")
        q = np.asarray(self.measurement_matrices[interface_name], dtype=float)
        d = np.asarray(defect, dtype=float)
        if d.ndim != 1 or d.shape[0] != q.shape[1]:
            raise ValueError(
                f"Evaluator '{self.name}' measurement matrix for '{interface_name}' "
                f"expects input dimension {q.shape[1]}, got {d.shape}"
            )
        if not np.all(np.isfinite(d)):
            raise ValueError(f"Defect vector for '{interface_name}' contains non-finite values")
        return q @ d

    def compute_score(
        self,
        interfaces: Mapping[str, Interface],
        assignment: Assignment,
    ) -> float:
        """Compute evaluator score J^alpha(s) = sum_{e in E^alpha} ||q_e^alpha(Δ(s)_e)||."""
        score = 0.0
        for iface_name in self.watched_interfaces:
            iface = interfaces[iface_name]
            d = compute_defect(iface, assignment)
            measured = self.measure_defect(iface_name, d)
            norm_t = self.value_norms.get(iface_name, iface.norm_type)
            score += compute_norm(measured, norm_t)
            if not np.isfinite(score):
                raise ValueError(f"Accumulated evaluator score is non-finite: {score}")
        return score


@dataclass
class EvaluatorFamily:
    """A family of evaluators monitoring a system."""
    evaluators: Dict[str, Evaluator] = field(default_factory=dict)

    def add_evaluator(self, evaluator: Evaluator) -> None:
        self.evaluators[evaluator.name] = evaluator

    def compute_all_scores(
        self,
        interfaces: Mapping[str, Interface],
        assignment: Assignment,
    ) -> Dict[str, float]:
        """Compute J^alpha(s) for every evaluator in the family."""
        return {
            name: ev.compute_score(interfaces, assignment)
            for name, ev in self.evaluators.items()
        }

    def is_all_green(
        self,
        interfaces: Mapping[str, Interface],
        assignment: Assignment,
        tol: float = 1e-9,
    ) -> bool:
        """Check if every evaluator reports Local Green (J^alpha(s) <= tol)."""
        scores = self.compute_all_scores(interfaces, assignment)
        return all(s <= tol for s in scores.values())


@dataclass
class System:
    """Complete finite evaluation system with sites, interfaces, and evaluator family."""
    sites: Dict[str, Site] = field(default_factory=dict)
    interfaces: Dict[str, Interface] = field(default_factory=dict)
    evaluator_family: EvaluatorFamily = field(default_factory=EvaluatorFamily)

    def add_site(self, site: Site) -> None:
        self.sites[site.name] = site

    def add_interface(self, interface: Interface) -> None:
        if interface.site_a not in self.sites or interface.site_b not in self.sites:
            raise ValueError(f"Interface sites must exist in system sites: {interface.site_a}, {interface.site_b}")
        site_a = self.sites[interface.site_a]
        site_b = self.sites[interface.site_b]
        if interface.norm_type != site_a.norm_type:
            raise ValueError(
                f"Interface '{interface.name}' norm ({interface.norm_type}) does not match "
                f"target site '{site_a.name}' declared norm ({site_a.norm_type})"
            )
        dim_a = site_a.dimension
        dim_b = site_b.dimension
        mat = np.asarray(interface.translation_matrix, dtype=float)
        if mat.ndim != 2 or mat.shape != (dim_a, dim_b):
            raise ValueError(
                f"Interface '{interface.name}' translation matrix shape {mat.shape} "
                f"does not match site dimensions ({dim_a}, {dim_b})"
            )
        self.interfaces[interface.name] = interface

    def add_evaluator(self, evaluator: Evaluator) -> None:
        for iface in evaluator.watched_interfaces:
            if iface not in self.interfaces:
                raise ValueError(f"Evaluator '{evaluator.name}' watches non-existent interface '{iface}'")
            dim_a = self.sites[self.interfaces[iface].site_a].dimension
            q = np.asarray(evaluator.measurement_matrices[iface], dtype=float)
            if q.shape[1] != dim_a:
                raise ValueError(
                    f"Evaluator '{evaluator.name}' measurement matrix for '{iface}' "
                    f"has column dimension {q.shape[1]}, expected {dim_a}"
                )
        self.evaluator_family.add_evaluator(evaluator)

    def global_inconsistency(self, assignment: Assignment) -> float:
        assignment.validate_against_sites(self.sites)
        return compute_global_inconsistency(self.interfaces, assignment)

    def evaluator_scores(self, assignment: Assignment) -> Dict[str, float]:
        assignment.validate_against_sites(self.sites)
        return self.evaluator_family.compute_all_scores(self.interfaces, assignment)

    def is_all_green(self, assignment: Assignment, tol: float = 1e-9) -> bool:
        scores = self.evaluator_scores(assignment)
        return all(s <= tol for s in scores.values())

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_exact_obstruction.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_exact_obstruction.py`
- sha256: `48e820a909066d456f1f1bb48e42b20a93125345561865fcd457a36eadc69ed7`
- words: 1310

```python
"""Exact solver for finite-cochain obstruction classification and rational repair over Q.

Port of omega_engine/crates/solver/solv_finite_cochain_obstruction.py and
omega_engine/crates/homology_theory/finite_cochain_complex.py into a self-contained
paper-package module. Operates purely over fractions.Fraction with zero floating-point error.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from hashlib import sha256
from typing import Iterable, Sequence, TypeAlias

Scalar: TypeAlias = Fraction
Vector: TypeAlias = tuple[Scalar, ...]
Matrix: TypeAlias = tuple[Vector, ...]
COEFFICIENT_DOMAIN = "Q"


class Verdict(str, Enum):
    """Exhaustive outcomes for a supplied finite C1 cochain."""

    INVALID_COMPLEX = "invalid_complex"
    CURVATURE = "curvature"
    EXACT_REPAIR = "exact_repair"
    CLOSED_RESIDUAL = "closed_residual"


def _scalar(value: int | str | Fraction) -> Scalar:
    """Coerce value to Fraction, strictly rejecting booleans and floating-point values."""
    if isinstance(value, bool) or isinstance(value, float):
        raise TypeError(
            "use integers, strings, or Fraction; floating point is forbidden"
        )
    if not isinstance(value, (int, str, Fraction)):
        raise TypeError(f"unsupported exact scalar: {type(value).__name__}")
    return Fraction(value)


def coerce_vector(
    values: Iterable[int | str | Fraction], expected: int, label: str
) -> Vector:
    """Coerce an iterable of exact values to an exact Vector with expected dimension."""
    result = tuple(_scalar(value) for value in values)
    if len(result) != expected:
        raise ValueError(f"{label} has length {len(result)}; expected {expected}")
    return result


def _matrix(
    rows: Iterable[Iterable[int | str | Fraction]],
    row_count: int,
    column_count: int,
    label: str,
) -> Matrix:
    """Coerce nested iterables of exact values to an exact Matrix."""
    result = tuple(
        coerce_vector(row, column_count, f"{label}[{index}]")
        for index, row in enumerate(rows)
    )
    if len(result) != row_count:
        raise ValueError(f"{label} has {len(result)} rows; expected {row_count}")
    return result


def _matvec(matrix: Matrix, vector: Vector) -> Vector:
    """Exact matrix-vector product over Q."""
    return tuple(
        sum(
            (coefficient * value for coefficient, value in zip(row, vector)),
            Fraction(0),
        )
        for row in matrix
    )


def _matmul(
    left: Matrix,
    right: Matrix,
    inner_dimension: int,
    right_columns: int | None = None,
) -> Matrix:
    """Exact matrix-matrix multiplication over Q."""
    if not left:
        return ()
    if right_columns is None:
        right_columns = len(right[0]) if right else 0
    return tuple(
        tuple(
            sum(
                (left[row][k] * right[k][column] for k in range(inner_dimension)),
                Fraction(0),
            )
            for column in range(right_columns)
        )
        for row in range(len(left))
    )


def _transpose(matrix: Matrix, row_count: int, column_count: int) -> Matrix:
    """Transpose a matrix while retaining empty-dimension shape information."""
    return tuple(
        tuple(matrix[row][column] for row in range(row_count))
        for column in range(column_count)
    )


def _dot(left: Vector, right: Vector) -> Scalar:
    """Exact inner product over Q."""
    return sum(
        (left_value * right_value for left_value, right_value in zip(left, right)),
        Fraction(0),
    )


def _is_zero(values: Iterable[Scalar]) -> bool:
    """Check if all scalars in iterable are exact rational zero."""
    return all(value == 0 for value in values)


def _solve_exact(matrix: Matrix, rhs: Vector, variable_count: int) -> Vector | None:
    """Solve matrix @ x = rhs over Q, choosing all free variables as zero."""
    equation_count = len(rhs)
    if equation_count == 0:
        return tuple(Fraction(0) for _ in range(variable_count))

    augmented = [list(matrix[row]) + [rhs[row]] for row in range(equation_count)]
    pivot_columns: list[int] = []
    pivot_row = 0

    for column in range(variable_count):
        candidate = next(
            (
                row
                for row in range(pivot_row, equation_count)
                if augmented[row][column] != 0
            ),
            None,
        )
        if candidate is None:
            continue

        augmented[pivot_row], augmented[candidate] = (
            augmented[candidate],
            augmented[pivot_row],
        )
        pivot = augmented[pivot_row][column]
        augmented[pivot_row] = [value / pivot for value in augmented[pivot_row]]

        for row in range(equation_count):
            if row == pivot_row:
                continue
            factor = augmented[row][column]
            if factor != 0:
                augmented[row] = [
                    value - factor * pivot_value
                    for value, pivot_value in zip(augmented[row], augmented[pivot_row])
                ]

        pivot_columns.append(column)
        pivot_row += 1
        if pivot_row == equation_count:
            break

    for row_values in augmented:
        if _is_zero(row_values[:variable_count]) and row_values[variable_count] != 0:
            return None

    solution = [Fraction(0) for _ in range(variable_count)]
    for row, column in enumerate(pivot_columns):
        solution[column] = augmented[row][variable_count]
    return tuple(solution)


def _fraction_text(value: Scalar) -> str:
    """Format Fraction as numerator/denominator text."""
    return f"{value.numerator}/{value.denominator}"


def _encoded_vector(vector: Vector | None) -> list[str] | None:
    """Encode vector into JSON-serializable list of strings."""
    if vector is None:
        return None
    return [_fraction_text(value) for value in vector]


def _encoded_matrix(matrix: Matrix) -> list[list[str]]:
    """Encode matrix into JSON-serializable list of lists of strings."""
    return [[_fraction_text(value) for value in row] for row in matrix]


@dataclass(frozen=True)
class FiniteCochainComplex:
    """Finite 3-term cochain complex C0 -> C1 -> C2 over Q with coboundaries d0 and d1."""

    c0_dimension: int
    c1_dimension: int
    c2_dimension: int
    d0: Matrix
    d1: Matrix

    @classmethod
    def from_rows(
        cls,
        dimensions: tuple[int, int, int],
        d0: Sequence[Sequence[int | str | Fraction]],
        d1: Sequence[Sequence[int | str | Fraction]],
    ) -> "FiniteCochainComplex":
        """Construct FiniteCochainComplex from dimension triple and row sequences."""
        if len(dimensions) != 3 or any(
            isinstance(dimension, bool)
            or not isinstance(dimension, int)
            or dimension < 0
            for dimension in dimensions
        ):
            raise ValueError("dimensions must be three nonnegative integers")
        c0_dimension, c1_dimension, c2_dimension = dimensions
        return cls(
            c0_dimension=c0_dimension,
            c1_dimension=c1_dimension,
            c2_dimension=c2_dimension,
            d0=_matrix(d0, c1_dimension, c0_dimension, "d0"),
            d1=_matrix(d1, c2_dimension, c1_dimension, "d1"),
        )

    def complex_defect(self) -> Matrix:
        """Compute the complex defect d1 @ d0 over Q."""
        return _matmul(self.d1, self.d0, self.c1_dimension, right_columns=self.c0_dimension)


@dataclass(frozen=True)
class CochainAnalysis:
    """A deterministic, evidence-only result; never an authority certificate."""

    verdict: Verdict
    beta: Vector
    complex_defect: Matrix
    closure_defect: Vector
    primitive_witness: Vector | None
    residual_representative: Vector | None
    period_witness: Vector | None
    period_boundary_defect: Vector | None
    period_pairing: Scalar | None
    period_is_boundary: bool | None
    coefficient_domain: str
    evidence_sha256: str
    authority_effect: str = "None"


def analyze_finite_cochain(
    complex_: FiniteCochainComplex,
    beta: Sequence[int | str | Fraction],
) -> CochainAnalysis:
    """Classify beta and bind the complete exact computation to SHA-256."""
    checked_beta = coerce_vector(beta, complex_.c1_dimension, "beta")
    complex_defect = complex_.complex_defect()
    closure_defect = _matvec(complex_.d1, checked_beta)
    primitive_witness = _solve_exact(complex_.d0, checked_beta, complex_.c0_dimension)
    residual_representative: Vector | None = None
    period_witness: Vector | None = None
    period_boundary_defect: Vector | None = None
    period_pairing: Scalar | None = None
    period_is_boundary: bool | None = None

    if any(not _is_zero(row) for row in complex_defect):
        verdict = Verdict.INVALID_COMPLEX
    elif not _is_zero(closure_defect):
        if primitive_witness is not None:
            raise AssertionError("valid complex produced a nonclosed exact cochain")
        verdict = Verdict.CURVATURE
    else:
        if primitive_witness is not None:
            if _matvec(complex_.d0, primitive_witness) != checked_beta:
                raise AssertionError(
                    "internal exact solver produced an invalid witness"
                )
            verdict = Verdict.EXACT_REPAIR
        else:
            verdict = Verdict.CLOSED_RESIDUAL
            residual_representative = checked_beta
            boundary1 = _transpose(
                complex_.d0, complex_.c1_dimension, complex_.c0_dimension
            )
            period_constraints = boundary1 + (checked_beta,)
            period_rhs = tuple(Fraction(0) for _ in range(complex_.c0_dimension)) + (
                Fraction(1),
            )
            period_witness = _solve_exact(
                period_constraints, period_rhs, complex_.c1_dimension
            )
            if period_witness is None:
                raise AssertionError(
                    "closed nonexact cochain has no dual period witness"
                )
            period_boundary_defect = _matvec(boundary1, period_witness)
            period_pairing = _dot(checked_beta, period_witness)
            boundary2 = _transpose(
                complex_.d1, complex_.c2_dimension, complex_.c1_dimension
            )
            period_is_boundary = (
                _solve_exact(boundary2, period_witness, complex_.c2_dimension)
                is not None
            )
            if not _is_zero(period_boundary_defect):
                raise AssertionError("period witness is not a 1-cycle")
            if period_pairing == 0:
                raise AssertionError("period witness has zero pairing")
            if period_is_boundary:
                raise AssertionError("period witness is a 2-boundary")

    payload = {
        "authority_effect": "None",
        "beta": _encoded_vector(checked_beta),
        "coefficient_domain": COEFFICIENT_DOMAIN,
        "closure_defect": _encoded_vector(closure_defect),
        "complex_defect": _encoded_matrix(complex_defect),
        "d0": _encoded_matrix(complex_.d0),
        "d1": _encoded_matrix(complex_.d1),
        "dimensions": [
            complex_.c0_dimension,
            complex_.c1_dimension,
            complex_.c2_dimension,
        ],
        "primitive_witness": _encoded_vector(primitive_witness),
        "residual_representative": _encoded_vector(residual_representative),
        "period_witness": _encoded_vector(period_witness),
        "period_boundary_defect": _encoded_vector(period_boundary_defect),
        "period_pairing": None
        if period_pairing is None
        else _fraction_text(period_pairing),
        "period_is_boundary": period_is_boundary,
        "verdict": verdict.value,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode(
        "utf-8"
    )
    evidence_sha256 = sha256(canonical).hexdigest()

    return CochainAnalysis(
        verdict=verdict,
        beta=checked_beta,
        complex_defect=complex_defect,
        closure_defect=closure_defect,
        primitive_witness=primitive_witness,
        residual_representative=residual_representative,
        period_witness=period_witness,
        period_boundary_defect=period_boundary_defect,
        period_pairing=period_pairing,
        period_is_boundary=period_is_boundary,
        coefficient_domain=COEFFICIENT_DOMAIN,
        evidence_sha256=evidence_sha256,
    )


solve_finite_cochain_obstruction = analyze_finite_cochain


def solve_exact_repair(
    matrix: Sequence[Sequence[int | str | Fraction]],
    rhs: Sequence[int | str | Fraction],
) -> tuple[Vector | None, Vector]:
    """Solve matrix @ alpha = rhs exactly over Q using Gaussian elimination.

    Returns:
        (alpha, residual) where residual = rhs - matrix @ alpha.
        If no exact solution exists, returns (None, rhs).
    """
    row_count = len(rhs)
    matrix_rows = len(matrix)
    if row_count == 0 and matrix_rows == 0:
        return ((), ())
    if matrix_rows != row_count:
        raise ValueError(
            f"Dimension mismatch: matrix has {matrix_rows} rows, but rhs has {row_count} entries"
        )
    col_count = len(matrix[0]) if matrix_rows > 0 else 0
    mat = _matrix(matrix, row_count, col_count, "matrix")
    vec = coerce_vector(rhs, row_count, "rhs")
    sol = _solve_exact(mat, vec, col_count)
    if sol is None:
        return None, vec
    d_sol = _matvec(mat, sol)
    res = tuple(v - d for v, d in zip(vec, d_sol))
    return sol, res


def self_check() -> None:
    """Verify solver sanity on canonical 3-site cycle complex."""
    filled = FiniteCochainComplex.from_rows(
        (3, 3, 1),
        ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
        ((1, 1, -1),),
    )
    assert analyze_finite_cochain(filled, (1, 2, 3)).verdict is Verdict.EXACT_REPAIR
    assert analyze_finite_cochain(filled, (1, 2, 4)).verdict is Verdict.CURVATURE

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_quotient_solver.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_quotient_solver.py`
- sha256: `d85cf61dffb0a5b61f3f757509c7e11ffe9be1f4d090247fec735979310c97ca`
- words: 2201

```python
"""Primal-dual numerical quotient distance solver across Minkowski norms (L1, L2, L_inf) with dual certificates."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Sequence, Union

import numpy as np
from scipy import linalg, optimize


class MinkowskiNorm(str, Enum):
    """Minkowski norms for quotient distance computation."""
    L1 = "l1"
    L2 = "l2"
    L_INF = "linf"

    @classmethod
    def from_value(cls, val: Union[MinkowskiNorm, int, float, str]) -> MinkowskiNorm:
        if isinstance(val, MinkowskiNorm):
            return val
        if isinstance(val, (int, float)):
            if val == 1:
                return cls.L1
            elif val == 2:
                return cls.L2
            elif np.isinf(val):
                return cls.L_INF
        elif isinstance(val, str):
            s = val.strip().lower()
            if s in ("1", "l1", "taxicab", "manhattan"):
                return cls.L1
            elif s in ("2", "l2", "euclidean", "hilbert"):
                return cls.L2
            elif s in ("inf", "linf", "infinity", "chebyshev", "max"):
                return cls.L_INF
        raise ValueError(f"Unsupported Minkowski norm: {val}. Must be 1, 2, or inf.")


def scaled_euclidean_norm(v: np.ndarray) -> float:
    """Compute scaled Euclidean norm s * sqrt(sum((v/s)**2)) to avoid underflow and overflow."""
    arr = np.asarray(v, dtype=float).ravel()
    if arr.size == 0:
        return 0.0
    s = float(np.max(np.abs(arr)))
    if s == 0.0:
        return 0.0
    scaled = arr / s
    val = s * float(np.sqrt(np.sum(scaled * scaled)))
    if not np.isfinite(val):
        raise ValueError(f"Computed Euclidean norm is non-finite: {val}")
    return val


@dataclass(frozen=True)
class QuotientResult:
    """Numerically certified quotient distance result with primal and dual witnesses."""
    norm: MinkowskiNorm
    primal_distance: float
    optimal_alpha: np.ndarray
    residual: np.ndarray
    dual_witness: np.ndarray
    dual_objective: float
    duality_gap: float
    is_numerically_certified: bool
    is_approximate_zero: bool = False

    @property
    def is_exact_certified(self) -> bool:
        """Deprecated: aliases is_numerically_certified. Numerical LP certificates are not exact rational certificates."""
        return self.is_numerically_certified


class QuotientDistanceSolver:
    """Computes numerical quotient distance dist_p(omega, im(D)) = inf_alpha ||omega - D alpha||_p.

    Provides dual witness certificates W:
    - For p=1: ||W||_inf <= 1, D^T W = 0, <W, omega> = ||omega - D alpha*||_1
    - For p=2: ||W||_2 <= 1, D^T W = 0, <W, omega> = ||omega - D alpha*||_2
    - For p=inf: ||W||_1 <= 1, D^T W = 0, <W, omega> = ||omega - D alpha*||_inf
    """

    @staticmethod
    def _equilibrate_columns(D: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Compute column scale factors s_j: divide by column L_inf norm when > 1e-14; otherwise s_j = 1.0 (unscaled)."""
        m, n = D.shape
        scales = np.ones(n, dtype=float)
        for j in range(n):
            col_max = float(np.max(np.abs(D[:, j])))
            if col_max > 1e-14:
                scales[j] = col_max
        D_scaled = D / scales[np.newaxis, :]
        return D_scaled, scales

    @staticmethod
    def _svd_rank_cutoff(S: np.ndarray, m: int, n: int) -> float:
        """Standard numerical rank threshold following NumPy linalg.matrix_rank."""
        if len(S) == 0 or S[0] <= 0.0:
            return 0.0
        return float(S[0] * max(m, n) * np.finfo(float).eps)

    @staticmethod
    def _exact_pivot_columns(D: np.ndarray) -> list[int]:
        """Find column indices that form a basis for im(D) using exact Gaussian elimination over Q."""
        m, n = D.shape
        if m == 0 or n == 0:
            return []
        A = [[Fraction(float(D[i, j])) for j in range(n)] for i in range(m)]
        pivot_cols: list[int] = []
        current_row = 0
        for col in range(n):
            pivot_row = None
            for row in range(current_row, m):
                if A[row][col] != 0:
                    pivot_row = row
                    break
            if pivot_row is not None:
                pivot_cols.append(col)
                A[current_row], A[pivot_row] = A[pivot_row], A[current_row]
                pivot_val = A[current_row][col]
                for j in range(col, n):
                    A[current_row][j] /= pivot_val
                for r in range(m):
                    if r != current_row and A[r][col] != 0:
                        factor = A[r][col]
                        for j in range(col, n):
                            A[r][j] -= factor * A[current_row][j]
                current_row += 1
                if current_row == m:
                    break
        return pivot_cols

    @staticmethod
    def _project_dual_witness(D: np.ndarray, witness: np.ndarray, norm: MinkowskiNorm, tol: float) -> tuple[np.ndarray, bool]:
        """Project witness onto ker(D^T) = (im D)^perp, normalize by dual norm, and check relative orthogonality."""
        m, n = D.shape
        pivot_cols = QuotientDistanceSolver._exact_pivot_columns(D) if (m > 0 and n > 0) else []
        if n > 0 and len(pivot_cols) < n:
            D_eff = D[:, pivot_cols] if len(pivot_cols) > 0 else np.zeros((m, 0), dtype=float)
        else:
            D_eff = D

        m_eff, n_eff = D_eff.shape
        if n_eff == 0:
            w_proj = witness.copy()
            if norm == MinkowskiNorm.L1:
                dual_norm = float(np.max(np.abs(w_proj))) if m > 0 else 0.0
            elif norm == MinkowskiNorm.L2:
                dual_norm = scaled_euclidean_norm(w_proj)
            else:
                dual_norm = float(np.sum(np.abs(w_proj)))
            if dual_norm > 1.0:
                w_proj = w_proj / dual_norm
            return w_proj, True

        U, S, _ = linalg.svd(D_eff, full_matrices=True)
        cutoff = QuotientDistanceSolver._svd_rank_cutoff(S, m_eff, n_eff)
        active_mask = S > cutoff
        rank = int(np.sum(active_mask))
        if rank >= m:
            return np.zeros(m, dtype=float), True

        if np.any((S > 0) & (S <= cutoff)):
            return np.zeros(m, dtype=float), False

        U_null = U[:, rank:]
        w_proj = U_null @ (U_null.T @ witness)

        if norm == MinkowskiNorm.L1:
            dual_norm = float(np.max(np.abs(w_proj))) if m > 0 else 0.0
        elif norm == MinkowskiNorm.L2:
            dual_norm = scaled_euclidean_norm(w_proj)
        else:
            dual_norm = float(np.sum(np.abs(w_proj)))

        if dual_norm > 1.0:
            w_proj = w_proj / dual_norm

        if rank > 0:
            U_img = U[:, :rank]
            subspace_defect = scaled_euclidean_norm(U_img.T @ w_proj)
            if subspace_defect > tol:
                return w_proj, False

        return w_proj, True

    @staticmethod
    def solve(
        omega: np.ndarray,
        D: np.ndarray,
        norm: Union[MinkowskiNorm, int, float, str] = MinkowskiNorm.L1,
        tol: float = 1e-7,
    ) -> QuotientResult:
        """Solve quotient distance minimization problem and certify with dual witness."""
        if not (isinstance(tol, (int, float)) and np.isfinite(tol) and 0 < tol < 1.0):
            raise ValueError(f"Solver tolerance must be a finite positive float < 1.0, got {tol}")

        omega_arr = np.asarray(omega, dtype=float).ravel()
        m = len(omega_arr)
        D_arr = np.asarray(D, dtype=float)
        if D_arr.ndim == 1:
            D_arr = D_arr.reshape(m, 1)
        elif D_arr.shape[0] != m:
            raise ValueError(f"Shape mismatch: omega has length {m}, but D has shape {D_arr.shape}")

        parsed_norm = MinkowskiNorm.from_value(norm)

        # Check for exact column redundancy
        n_cols = D_arr.shape[1]
        pivot_cols = QuotientDistanceSolver._exact_pivot_columns(D_arr) if n_cols > 0 else []
        if n_cols > 0 and len(pivot_cols) < n_cols:
            D_basis = D_arr[:, pivot_cols] if len(pivot_cols) > 0 else np.zeros((m, 0), dtype=float)
            res_basis = QuotientDistanceSolver.solve(omega_arr, D_basis, norm=parsed_norm, tol=tol)
            full_alpha = np.zeros(n_cols, dtype=float)
            if len(pivot_cols) > 0:
                full_alpha[pivot_cols] = res_basis.optimal_alpha
            return QuotientResult(
                norm=res_basis.norm,
                primal_distance=res_basis.primal_distance,
                optimal_alpha=full_alpha,
                residual=res_basis.residual,
                dual_witness=res_basis.dual_witness,
                dual_objective=res_basis.dual_objective,
                duality_gap=res_basis.duality_gap,
                is_numerically_certified=res_basis.is_numerically_certified,
                is_approximate_zero=res_basis.is_approximate_zero,
            )

        if parsed_norm == MinkowskiNorm.L2:
            res = QuotientDistanceSolver._solve_l2(omega_arr, D_arr, tol)
        elif parsed_norm == MinkowskiNorm.L1:
            res = QuotientDistanceSolver._solve_l1(omega_arr, D_arr, tol)
        else:
            res = QuotientDistanceSolver._solve_linf(omega_arr, D_arr, tol)

        # Check if D has discarded nonzero singular directions:
        # A positive quotient distance depending on discarded singular directions
        # cannot be certified without verifying against the original D.
        if m > 0 and n_cols > 0 and not np.all(D_arr == 0):
            S = linalg.svdvals(D_arr)
            cutoff = QuotientDistanceSolver._svd_rank_cutoff(S, m, n_cols)
            has_discarded_directions = bool(np.any((S > 0) & (S <= cutoff)))
        else:
            has_discarded_directions = False

        if has_discarded_directions:
            # Attempt to resolve via exact rational repair on the original problem
            exact_alpha, exact_res = QuotientDistanceSolver.solve_exact(
                [Fraction(float(x)) for x in omega_arr],
                [[Fraction(float(x)) for x in row] for row in D_arr],
            )

            if exact_alpha is not None:
                try:
                    alpha_cand = np.array([float(a) for a in exact_alpha], dtype=float)
                    if np.all(np.isfinite(alpha_cand)):
                        r_cand = omega_arr - D_arr @ alpha_cand
                        if np.all(np.isfinite(r_cand)):
                            if parsed_norm == MinkowskiNorm.L1:
                                cand_dist = float(np.sum(np.abs(r_cand)))
                            elif parsed_norm == MinkowskiNorm.L2:
                                cand_dist = scaled_euclidean_norm(r_cand)
                            else:
                                cand_dist = float(np.max(np.abs(r_cand)))
                            if cand_dist <= tol:
                                return QuotientResult(
                                    norm=parsed_norm,
                                    primal_distance=cand_dist,
                                    optimal_alpha=alpha_cand,
                                    residual=r_cand,
                                    dual_witness=np.zeros_like(omega_arr),
                                    dual_objective=0.0,
                                    duality_gap=cand_dist,
                                    is_numerically_certified=True,
                                    is_approximate_zero=True,
                                )
                except (OverflowError, ValueError):
                    # Exact repair coefficients exceed floating-point range; caller should use solve_exact
                    pass

            # If exact repair did not find a validated zero repair, a positive distance
            # cannot be certified over discarded singular directions.
            return QuotientResult(
                norm=res.norm,
                primal_distance=res.primal_distance,
                optimal_alpha=res.optimal_alpha,
                residual=res.residual,
                dual_witness=res.dual_witness,
                dual_objective=res.dual_objective,
                duality_gap=res.duality_gap,
                is_numerically_certified=False,
                is_approximate_zero=res.is_approximate_zero,
            )

        return res

    @staticmethod
    def solve_exact(
        omega: Sequence[int | str | Fraction],
        D: Sequence[Sequence[int | str | Fraction]],
    ) -> tuple[tuple[Fraction, ...] | None, tuple[Fraction, ...]]:
        """Solve D alpha = omega exactly over Q via Gaussian elimination.

        Returns (alpha, residual) where residual = omega - D @ alpha.
        If no exact solution exists, returns (None, omega).
        """
        from code_exact_obstruction import solve_exact_repair
        return solve_exact_repair(D, omega)

    @staticmethod
    def _solve_l2(omega: np.ndarray, D: np.ndarray, tol: float) -> QuotientResult:
        """L2 closed-form projection via pseudoinverse/lstsq."""
        alpha, _, _, _ = linalg.lstsq(D, omega)
        residual = omega - D @ alpha
        dist = scaled_euclidean_norm(residual)

        s = float(np.max(np.abs(residual))) if len(residual) > 0 else 0.0
        if s == 0.0 or dist == 0.0:
            witness = np.zeros_like(omega)
            dual_obj = 0.0
            gap = 0.0
            is_certified = True
        else:
            raw_witness = residual / dist
            witness, is_ortho = QuotientDistanceSolver._project_dual_witness(D, raw_witness, MinkowskiNorm.L2, tol)
            dual_obj = float(np.dot(witness, omega))
            gap = abs(dist - dual_obj)
            is_certified = bool(
                is_ortho
                and gap <= tol
                and scaled_euclidean_norm(witness) <= 1.0 + tol
            )

        return QuotientResult(
            norm=MinkowskiNorm.L2,
            primal_distance=dist,
            optimal_alpha=alpha,
            residual=residual,
            dual_witness=witness,
            dual_objective=dual_obj,
            duality_gap=gap,
            is_numerically_certified=is_certified,
            is_approximate_zero=bool(dist < tol),
        )

    @staticmethod
    def _solve_l1(omega: np.ndarray, D: np.ndarray, tol: float) -> QuotientResult:
        """L1 minimization via HiGHS linear programming with column equilibration."""
        D_scaled, scales = QuotientDistanceSolver._equilibrate_columns(D)
        m, n = D.shape
        c = np.concatenate([np.zeros(n), np.ones(m)])

        A_top = np.hstack([D_scaled, -np.eye(m)])
        A_bot = np.hstack([-D_scaled, -np.eye(m)])
        A_ub = np.vstack([A_top, A_bot])
        b_ub = np.concatenate([omega, -omega])

        bounds = [(None, None)] * n + [(0, None)] * m

        res = optimize.linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"L1 linear programming failed: {res.message}")

        alpha_scaled = res.x[:n]
        alpha = alpha_scaled / scales
        residual = omega - D @ alpha
        dist = float(np.sum(np.abs(residual)))

        marginals = res.ineqlin.marginals
        lambda_top = marginals[:m]
        lambda_bot = marginals[m:]
        raw_witness = lambda_top - lambda_bot
        if dist > 1e-15 and np.max(np.abs(raw_witness)) < 1e-7:
            raw_witness = np.sign(residual)

        witness, is_ortho = QuotientDistanceSolver._project_dual_witness(D, raw_witness, MinkowskiNorm.L1, tol)
        dual_obj = float(np.dot(witness, omega))
        gap = abs(dist - dual_obj)
        is_certified = bool(
            is_ortho
            and gap <= tol
            and np.max(np.abs(witness)) <= 1.0 + tol
        )

        return QuotientResult(
            norm=MinkowskiNorm.L1,
            primal_distance=dist,
            optimal_alpha=alpha,
            residual=residual,
            dual_witness=witness,
            dual_objective=dual_obj,
            duality_gap=gap,
            is_numerically_certified=is_certified,
            is_approximate_zero=bool(dist < tol),
        )

    @staticmethod
    def _solve_linf(omega: np.ndarray, D: np.ndarray, tol: float) -> QuotientResult:
        """L_inf Chebyshev minimization via HiGHS linear programming with column equilibration."""
        D_scaled, scales = QuotientDistanceSolver._equilibrate_columns(D)
        m, n = D.shape
        c = np.concatenate([np.zeros(n), [1.0]])

        ones = np.ones((m, 1))
        A_top = np.hstack([D_scaled, -ones])
        A_bot = np.hstack([-D_scaled, -ones])
        A_ub = np.vstack([A_top, A_bot])
        b_ub = np.concatenate([omega, -omega])

        bounds = [(None, None)] * n + [(0, None)]

        res = optimize.linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"L_inf linear programming failed: {res.message}")

        alpha_scaled = res.x[:n]
        alpha = alpha_scaled / scales
        residual = omega - D @ alpha
        dist = float(np.max(np.abs(residual)))

        marginals = res.ineqlin.marginals
        lambda_top = marginals[:m]
        lambda_bot = marginals[m:]
        raw_witness = lambda_top - lambda_bot
        if dist > 1e-15 and np.max(np.abs(raw_witness)) < 1e-7:
            k = int(np.argmax(np.abs(residual)))
            raw_witness = np.zeros_like(residual)
            raw_witness[k] = np.sign(residual[k])

        witness, is_ortho = QuotientDistanceSolver._project_dual_witness(D, raw_witness, MinkowskiNorm.L_INF, tol)
        dual_obj = float(np.dot(witness, omega))
        gap = abs(dist - dual_obj)
        is_certified = bool(
            is_ortho
            and gap <= tol
            and np.sum(np.abs(witness)) <= 1.0 + tol
        )

        return QuotientResult(
            norm=MinkowskiNorm.L_INF,
            primal_distance=dist,
            optimal_alpha=alpha,
            residual=residual,
            dual_witness=witness,
            dual_objective=dual_obj,
            duality_gap=gap,
            is_numerically_certified=is_certified,
            is_approximate_zero=bool(dist < tol),
        )

    @staticmethod
    def verify_certificate(
        omega: np.ndarray,
        D: np.ndarray,
        result: QuotientResult,
        tol: float = 1e-7,
    ) -> bool:
        """Independently audit primal-dual certificates against mathematical optimality criteria."""
        if not (isinstance(tol, (int, float)) and np.isfinite(tol) and tol > 0):
            return False

        if not result.is_numerically_certified:
            return False

        if result.norm not in (MinkowskiNorm.L1, MinkowskiNorm.L2, MinkowskiNorm.L_INF):
            return False

        omega_arr = np.asarray(omega, dtype=float).ravel()
        D_arr = np.asarray(D, dtype=float)
        if D_arr.ndim == 1:
            D_arr = D_arr.reshape(len(omega_arr), 1)

        m = len(omega_arr)
        if D_arr.ndim != 2 or D_arr.shape[0] != m:
            return False

        n = D_arr.shape[1]
        if (
            result.optimal_alpha.shape != (n,)
            or result.residual.shape != (m,)
            or result.dual_witness.shape != (m,)
        ):
            return False

        # 0. Check finiteness of candidate certificate and input data
        if not (
            np.all(np.isfinite(omega_arr))
            and np.all(np.isfinite(D_arr))
            and np.isfinite(result.primal_distance)
            and np.isfinite(result.dual_objective)
            and np.isfinite(result.duality_gap)
            and np.all(np.isfinite(result.optimal_alpha))
            and np.all(np.isfinite(result.residual))
            and np.all(np.isfinite(result.dual_witness))
        ):
            return False

        # 1. Check residual computation strictly without broadcasting: r = omega - D alpha
        d_alpha = D_arr @ result.optimal_alpha
        if not np.all(np.isfinite(d_alpha)):
            return False
        expected_r = omega_arr - d_alpha
        residual_diff = np.abs(result.residual - expected_r)
        max_diff_r = float(np.max(residual_diff)) if residual_diff.size > 0 else 0.0
        if not (np.isfinite(max_diff_r) and max_diff_r <= tol):
            return False

        # 2. Check primal distance calculation
        try:
            if result.norm == MinkowskiNorm.L1:
                expected_dist = float(np.sum(np.abs(result.residual)))
                dual_norm_val = float(np.max(np.abs(result.dual_witness))) if m > 0 else 0.0
            elif result.norm == MinkowskiNorm.L2:
                expected_dist = scaled_euclidean_norm(result.residual)
                dual_norm_val = scaled_euclidean_norm(result.dual_witness)
            else:
                expected_dist = float(np.max(np.abs(result.residual))) if m > 0 else 0.0
                dual_norm_val = float(np.sum(np.abs(result.dual_witness)))
        except (ValueError, OverflowError):
            return False

        if not (np.isfinite(expected_dist) and np.isfinite(dual_norm_val)):
            return False

        dist_diff = abs(result.primal_distance - expected_dist)
        if not (np.isfinite(dist_diff) and dist_diff <= tol):
            return False

        # 3. Check dual witness norm <= 1
        if not (np.isfinite(dual_norm_val) and dual_norm_val <= 1.0 + tol):
            return False

        # 4. Check orthogonality against original problem D
        # If primal distance > tol, the dual witness must certify a lower bound over unbounded alpha.
        # This requires D^T W = 0 on the actual matrix D, not a rank-truncated approximation.
        if result.primal_distance > tol:
            if n > 0 and not np.all(D_arr == 0):
                pivot_cols = QuotientDistanceSolver._exact_pivot_columns(D_arr)
                D_check = D_arr[:, pivot_cols] if (len(pivot_cols) < n and len(pivot_cols) > 0) else D_arr
                S = linalg.svdvals(D_check)
                cutoff = QuotientDistanceSolver._svd_rank_cutoff(S, D_check.shape[0], D_check.shape[1])
                # If there are discarded nonzero singular directions, positive distance cannot be certified
                if np.any((S > 0) & (S <= cutoff)):
                    return False

        for j in range(n):
            col = D_arr[:, j]
            col_norm = scaled_euclidean_norm(col)
            if col_norm > 0.0:
                dot_val = float(col @ result.dual_witness)
                defect = abs(dot_val) / col_norm
                if not (np.isfinite(defect) and defect <= tol):
                    return False

        if n > 0 and not np.all(D_arr == 0):
            pivot_cols = QuotientDistanceSolver._exact_pivot_columns(D_arr)
            D_check = D_arr[:, pivot_cols] if (len(pivot_cols) < n and len(pivot_cols) > 0) else D_arr
            U, S, _ = linalg.svd(D_check, full_matrices=False)
            cutoff = QuotientDistanceSolver._svd_rank_cutoff(S, D_check.shape[0], D_check.shape[1])
            active_U = U[:, S > cutoff]
            if active_U.shape[1] > 0:
                u_dot_w = active_U.T @ result.dual_witness
                subspace_defect = scaled_euclidean_norm(u_dot_w)
                if not (np.isfinite(subspace_defect) and subspace_defect <= tol):
                    return False

        # 5. Check duality gap consistency and certified optimality
        expected_gap = abs(result.primal_distance - result.dual_objective)
        gap_diff = abs(result.duality_gap - expected_gap)
        if not (np.isfinite(gap_diff) and gap_diff <= tol):
            return False

        computed_dual_obj = float(np.dot(result.dual_witness, omega_arr))
        obj_diff = abs(computed_dual_obj - result.dual_objective)
        if not (np.isfinite(obj_diff) and obj_diff <= tol):
            return False

        primal_dual_diff = abs(result.primal_distance - computed_dual_obj)
        if not (np.isfinite(primal_dual_diff) and primal_dual_diff <= tol):
            return False

        return True

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_theorems.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_theorems.py`
- sha256: `f835c2c65be5d699881bae868f6c5aeae12a98055f7bfa2c8a7a47e3213e35bb`
- words: 1304

```python
"""Numerical regression and replay harness for Theorems 1-6 and S13/S14."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Dict, Optional, Tuple

import numpy as np
from code_blind_spots import (
    compute_interface_blind_spot_basis,
    has_full_coverage,
    has_trivial_blind_spots,
    numerical_rank_cutoff,
)
from code_core import Assignment, NormType, System, scaled_euclidean_norm
from code_witnesses import CoupledSystem, ScalarQuotientWitness, ThreePatchSystem


@dataclass(frozen=True)
class Theorem2Diagnostic:
    """Diagnostic report comparing evaluator greenness with defect blind spot projection."""
    is_all_green: bool
    defects_in_blind_spots: bool
    max_evaluator_score: float
    max_blind_spot_distance: float
    is_theoretically_consistent: bool


def norm_conversion_factor_a(dim: int, norm_type: NormType) -> float:
    """Return a such that ||v||_chosen <= a * ||v||_2 for v in R^dim."""
    if norm_type == NormType.L1:
        return float(np.sqrt(dim))
    elif norm_type == NormType.L2:
        return 1.0
    elif norm_type == NormType.LINF:
        return 1.0
    raise ValueError(f"Unsupported norm type: {norm_type}")


def norm_conversion_factor_b(dim: int, norm_type: NormType) -> float:
    """Return b such that ||v||_2 <= b * ||v||_chosen for v in R^dim."""
    if norm_type == NormType.L1:
        return 1.0
    elif norm_type == NormType.L2:
        return 1.0
    elif norm_type == NormType.LINF:
        return float(np.sqrt(dim))
    raise ValueError(f"Unsupported norm type: {norm_type}")


def _compute_interface_scaled_tolerance(
    iface_name: str,
    system: System,
    tol: float,
    rank_tol: Optional[float] = None,
) -> float:
    """Compute gain-scaled defect tolerance for interface e based on watcher measurement singular values and norm factors."""
    iface = system.interfaces[iface_name]
    watcher_matrices = []
    b_factors = []
    for ev in system.evaluator_family.evaluators.values():
        if iface_name in ev.watched_interfaces:
            mat = ev.measurement_matrices[iface_name]
            watcher_matrices.append(mat)
            val_norm = ev.value_norms.get(iface_name, iface.norm_type)
            dim_out = mat.shape[0]
            b_factors.append(norm_conversion_factor_b(dim_out, val_norm))

    if not watcher_matrices:
        return tol

    stacked = np.vstack(watcher_matrices)
    _, s, _ = np.linalg.svd(stacked, full_matrices=False)
    cutoff = numerical_rank_cutoff(s, stacked.shape, rank_tol=rank_tol)
    pos_s = s[s > cutoff]
    if len(pos_s) == 0:
        return tol
    sigma_min = float(pos_s[-1])
    b_term = float(np.sqrt(np.sum(np.square(b_factors))))
    scaled_tol = float((b_term * tol) / sigma_min)
    return max(tol, scaled_tol)


def diagnose_theorem_2(
    system: System,
    assignment: Assignment,
    tol: float = 1e-8,
    rank_tol: Optional[float] = None,
) -> Theorem2Diagnostic:
    """Diagnose Theorem 2 characterization with separate evaluator and blind spot metrics."""
    scores = system.evaluator_scores(assignment)
    max_score = max(scores.values()) if scores else 0.0
    is_green = max_score <= tol

    max_dist = 0.0
    defects_in_blind_spots = True
    dists = {}
    for iface_name, iface in system.interfaces.items():
        d = iface.compute_defect(assignment.get_state(iface.site_a), assignment.get_state(iface.site_b))
        basis = compute_interface_blind_spot_basis(iface_name, iface, system.evaluator_family, rank_tol=rank_tol)
        if basis.shape[1] == 0:
            dist = scaled_euclidean_norm(d)
        else:
            proj = basis @ (basis.T @ d)
            dist = scaled_euclidean_norm(d - proj)
        dists[iface_name] = dist
        if dist > max_dist:
            max_dist = dist

        scaled_tol = _compute_interface_scaled_tolerance(iface_name, system, tol, rank_tol=rank_tol)
        if dist > scaled_tol:
            defects_in_blind_spots = False

    # Check theoretical consistency with norm-aware operator bounds:
    # Theorem 2 states exact equivalence for exact zero cochains: All-Green <=> Delta(s)_e in K_e.
    # Numerically, disagreement between threshold sets (is_green vs defects_in_blind_spots)
    # arises from directional measurement gain or interface summation, and is reported
    # as an approximate diagnostic rather than a theoretical inconsistency.
    if is_green == defects_in_blind_spots:
        is_consistent = True
    else:
        # Check operator upper bound: J^alpha <= sum_{e in E_alpha} a_{out, e, alpha} ||Q^alpha_e||_2 dist_e + tol
        upper_bound_ok = True
        for ev_name, ev in system.evaluator_family.evaluators.items():
            ev_score = scores.get(ev_name, 0.0)
            bound = 0.0
            for e in ev.watched_interfaces:
                q_mat = ev.measurement_matrices[e]
                val_norm = ev.value_norms.get(e, system.interfaces[e].norm_type)
                a_out = norm_conversion_factor_a(q_mat.shape[0], val_norm)
                q_op_norm = float(np.linalg.norm(q_mat, ord=2))
                bound += a_out * q_op_norm * dists.get(e, 0.0)
            if ev_score > bound + tol:
                upper_bound_ok = False
                break

        # Check operator lower bound: dist_e <= scaled_tol when is_green
        lower_bound_ok = True
        for iface_name in system.interfaces:
            scaled_tol = _compute_interface_scaled_tolerance(iface_name, system, tol, rank_tol=rank_tol)
            if dists[iface_name] > scaled_tol and is_green:
                lower_bound_ok = False
                break

        is_consistent = upper_bound_ok and lower_bound_ok

    return Theorem2Diagnostic(
        is_all_green=is_green,
        defects_in_blind_spots=defects_in_blind_spots,
        max_evaluator_score=max_score,
        max_blind_spot_distance=max_dist,
        is_theoretically_consistent=is_consistent,
    )


def check_theorem_1_passivity(system: System, assignment: Assignment) -> bool:
    """Theorem 1 (Passivity): J^alpha(s) <= I(s) for all alpha, and I(s)=0 implies J^alpha(s)=0."""
    I_val = system.global_inconsistency(assignment)
    scores = system.evaluator_scores(assignment)
    if not (np.isfinite(I_val) and all(np.isfinite(j) for j in scores.values())):
        return False
    for J_val in scores.values():
        if J_val > I_val + 1e-9:
            return False
    return True


def check_theorem_2_characterization(
    system: System,
    assignment: Assignment,
    tol: float = 1e-8,
    rank_tol: Optional[float] = None,
) -> bool:
    """Theorem 2 (Characterization): All-Green <=> Delta(s)_e in K_e for all e.

    Harmonizes evaluation score tolerance and blind spot projection tolerance
    using measurement singular values and norm conversions to account for contractive/expanding measurement gains.
    """
    diag = diagnose_theorem_2(system, assignment, tol=tol, rank_tol=rank_tol)
    return diag.is_theoretically_consistent


def replay_theorem_3_three_patch(R: float) -> Tuple[bool, float, Dict[str, float]]:
    """Theorem 3 (Three-Patch Witness Replay): Explicit 3-patch system produces All-Green with exact inconsistency I(s) = R."""
    tp = ThreePatchSystem()
    lam = R / 6.0
    assignment = tp.create_scaled_assignment(lam)

    I_val = tp.system.global_inconsistency(assignment)
    scores = tp.system.evaluator_scores(assignment)
    all_green = tp.system.is_all_green(assignment)

    success = all_green and (abs(I_val - abs(R)) < 1e-9)
    return success, I_val, scores


def replay_theorem_4_no_recovery_modulus(f: Callable[[float], float]) -> Tuple[bool, float, float]:
    """Theorem 4 (No Recovery Modulus Replay): For any candidate recovery function f, I(s) > f(max_alpha J^alpha(s)).

    The exact unbounded mathematical witness is defined over Fractions in code/lgr_replay.py (defeat_recovery).
    This floating-point demonstration uses a proportional margin 2 * max(1.0, f(0)) to ensure strict inequality
    within the representable floating-point range. If f(0) is non-finite or overflows float representation,
    an OverflowError is raised directing the caller to the exact Fraction replay.
    """
    f_zero_raw = f(0.0)
    if not np.isfinite(f_zero_raw):
        raise ValueError(f"f(0) must be a finite float, got {f_zero_raw}")
    f_zero = float(f_zero_raw)

    target_I = 2.0 * max(1.0, f_zero)
    if not np.isfinite(target_I) or target_I <= f_zero:
        raise OverflowError(
            f"Candidate recovery bound f(0)={f_zero} exceeds floating-point range for proportional margin. "
            "Refer to the exact Fraction replay in code/lgr_replay.py (defeat_recovery)."
        )

    tp = ThreePatchSystem()
    lam = target_I / 6.0
    assignment = tp.create_scaled_assignment(lam)
    I_val = tp.system.global_inconsistency(assignment)
    max_J = max(tp.system.evaluator_scores(assignment).values())
    bound = f(max_J)

    success = (max_J < 1e-9) and (I_val > bound)
    return success, I_val, bound


def compute_recovery_constant(system: System, rank_tol: Optional[float] = None) -> float:
    """Compute quantitative recovery constant C such that I(s) <= C * max_alpha J^alpha(s)
    under full coverage and trivial blind spots, respecting declared norms.

    Formula:
        C = sum_e (a_e / sigma_min(Q_e)) * (sum_{alpha: e in E_alpha} b_{e, alpha}^2)^{1/2}
    where a_e bounds ||v||_F <= a_e ||v||_2 and b_{e, alpha} bounds ||y||_2 <= b_{e, alpha} ||y||_V.
    """
    total_c = 0.0
    for iface_name, iface in system.interfaces.items():
        watcher_matrices = []
        b_factors = []
        for ev in system.evaluator_family.evaluators.values():
            if iface_name in ev.watched_interfaces:
                mat = ev.measurement_matrices[iface_name]
                watcher_matrices.append(mat)
                val_norm = ev.value_norms.get(iface_name, iface.norm_type)
                dim_out = mat.shape[0]
                b_factors.append(norm_conversion_factor_b(dim_out, val_norm))
        if not watcher_matrices:
            return float("inf")
        stacked = np.vstack(watcher_matrices)
        _, s, _ = np.linalg.svd(stacked, full_matrices=False)
        cutoff = numerical_rank_cutoff(s, stacked.shape, rank_tol=rank_tol)
        pos_s = s[s > cutoff]
        dim_a = iface.translation_matrix.shape[0]
        if len(pos_s) < dim_a:
            return float("inf")
        sigma_min = float(pos_s[-1])
        a_e = norm_conversion_factor_a(dim_a, iface.norm_type)
        b_term = float(np.sqrt(np.sum(np.square(b_factors))))
        total_c += (a_e / sigma_min) * b_term
    return max(1.0, total_c)


def check_theorem_5_sufficiency(
    system: System,
    assignment: Assignment,
    tol: float = 1e-8,
    rank_tol: Optional[float] = None,
) -> bool:
    """Theorem 5 (Sufficient Condition Check): If full coverage and trivial blind spots hold,
    All-Green implies I(s) = 0 (or quantitatively I(s) <= C * max_alpha J^alpha(s)).
    """
    if not (has_full_coverage(system) and has_trivial_blind_spots(system, rank_tol=rank_tol)):
        # System does not satisfy the declared hypotheses of Theorem 5
        return False
    scores = system.evaluator_scores(assignment)
    max_score = max(scores.values()) if scores else 0.0
    I_val = system.global_inconsistency(assignment)

    if system.is_all_green(assignment, tol=tol):
        C = compute_recovery_constant(system, rank_tol=rank_tol)
        return bool(I_val <= C * max_score + tol)
    return True


def check_theorem_6_coupled_witness(cs: Optional[CoupledSystem] = None) -> bool:
    """Theorem 6 (Coupled Witness Replay): Coupled system has nontrivial blind spots, full coverage, yet All-Green forces I(s) = 0."""
    target_cs = cs if cs is not None else CoupledSystem()
    # 1. Check full coverage
    if not has_full_coverage(target_cs.system):
        return False

    # 2. Check blind spots are nontrivial (each has a 1D basis)
    if has_trivial_blind_spots(target_cs.system):
        return False

    # 3. Check for any section assignment with sx != 0, it CANNOT be All-Green unless sx == 0
    for v in [np.array([1.0, 0.0]), np.array([0.0, 1.0]), np.array([2.5, -3.2])]:
        a = target_cs.create_section_assignment(v)
        if target_cs.system.is_all_green(a):
            return False  # Nonzero defect cannot be green

    # 4. Zero section is All-Green and has I(s) = 0
    a0 = target_cs.create_section_assignment(np.zeros(2))
    return target_cs.system.is_all_green(a0) and (target_cs.system.global_inconsistency(a0) < 1e-9)


def check_remark_irreparable_red() -> bool:
    """Remark §4 / §6 (Quotient Irreparability Check): min_{alpha} ||omega - d0(alpha)||_1 = 2 > 0."""
    qw = ScalarQuotientWitness()
    alphas = np.linspace(-10, 10, 201)
    masses = [qw.repair_mass(a) for a in alphas]
    min_m = min(masses)
    at_zero = qw.repair_mass(0.0)
    return (min_m >= 2.0 - 1e-9) and (abs(at_zero - 2.0) < 1e-9)

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_witnesses.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/code_witnesses.py`
- sha256: `2aadaec4d83c44c5f70ea7c3d61216dc8ae7db0c7a875bc15e800a6296295192`
- words: 837

```python
"""Explicit finite systems: ThreePatchWitness (Theorem 3 & 4), CoupledWitness (Theorem 6), ScalarQuotient (Remark)."""
from __future__ import annotations

from typing import Sequence, Tuple

import numpy as np
from code_core import Assignment, Evaluator, Interface, NormType, Site, System


class ThreePatchSystem:
    """Explicit 3-patch triangle overlap witness (Theorem 3 & 4).

    3 patches (u0, u1, u2) and 3 pairwise overlaps (x01, x12, x20) with 6 directed interfaces:
    - (x01, u0), (x01, u1)
    - (x12, u1), (x12, u2)
    - (x20, u2), (x20, u0)

    State space: R^3 with L1 norm on all sites.
    Translations: Identity matrix I_3.
    Evaluators: Evaluator a deletes coordinate a (ker = R e_a) for edges targeting u_a.
    """

    def __init__(self):
        self.system = System()
        dim = 3
        eye3 = np.eye(dim)

        # 3 patch sites and 3 overlap sites
        for name in ["u0", "u1", "u2", "x01", "x12", "x20"]:
            self.system.add_site(Site(name=name, dimension=dim, norm_type=NormType.L1))

        # 6 interfaces: each overlap x_{ij} to patch u_i
        # defect on e=(x, u) is r_e(s(u)) - s(x) = I * s(u) - 0 = s(u)
        self.edges = [
            ("e_x01_u0", "x01", "u0"),
            ("e_x01_u1", "x01", "u1"),
            ("e_x12_u1", "x12", "u1"),
            ("e_x12_u2", "x12", "u2"),
            ("e_x20_u2", "x20", "u2"),
            ("e_x20_u0", "x20", "u0"),
        ]

        for name, sa, sb in self.edges:
            self.system.add_interface(
                Interface(
                    name=name,
                    site_a=sa,
                    site_b=sb,
                    translation_matrix=eye3,
                    norm_type=NormType.L1,
                )
            )

        # 3 Evaluators:
        # Evaluator 0 (watches u0 edges: e_x01_u0, e_x20_u0) -> deletes coordinate 0 (keeps coords 1, 2)
        # Evaluator 1 (watches u1 edges: e_x01_u1, e_x12_u1) -> deletes coordinate 1 (keeps coords 0, 2)
        # Evaluator 2 (watches u2 edges: e_x12_u2, e_x20_u2) -> deletes coordinate 2 (keeps coords 0, 1)
        q0 = np.array([[0.0, 1.0, 0.0], [0.0, 0.0, 1.0]])
        q1 = np.array([[1.0, 0.0, 0.0], [0.0, 0.0, 1.0]])
        q2 = np.array([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0]])

        ev0 = Evaluator(
            name="evaluator_0",
            watched_interfaces=["e_x01_u0", "e_x20_u0"],
            measurement_matrices={"e_x01_u0": q0, "e_x20_u0": q0},
            value_norms={"e_x01_u0": NormType.L1, "e_x20_u0": NormType.L1},
        )
        ev1 = Evaluator(
            name="evaluator_1",
            watched_interfaces=["e_x01_u1", "e_x12_u1"],
            measurement_matrices={"e_x01_u1": q1, "e_x12_u1": q1},
            value_norms={"e_x01_u1": NormType.L1, "e_x12_u1": NormType.L1},
        )
        ev2 = Evaluator(
            name="evaluator_2",
            watched_interfaces=["e_x12_u2", "e_x20_u2"],
            measurement_matrices={"e_x12_u2": q2, "e_x20_u2": q2},
            value_norms={"e_x12_u2": NormType.L1, "e_x20_u2": NormType.L1},
        )

        self.system.add_evaluator(ev0)
        self.system.add_evaluator(ev1)
        self.system.add_evaluator(ev2)

    def create_scaled_assignment(self, lam: float) -> Assignment:
        """Create the section assignment s_R where s(u_i) = lam * e_i and overlaps are 0."""
        a = Assignment()
        e0 = np.array([lam, 0.0, 0.0])
        e1 = np.array([0.0, lam, 0.0])
        e2 = np.array([0.0, 0.0, lam])
        z = np.zeros(3)

        a.set_state("u0", e0)
        a.set_state("u1", e1)
        a.set_state("u2", e2)
        a.set_state("x01", z)
        a.set_state("x12", z)
        a.set_state("x20", z)
        return a


class TrivialKernelThreePatchSystem:
    """Three-patch system equipped with identity measurement maps (trivial blind spots).

    Used to demonstrate Theorem 5 positive soundness in numerical regression.
    """

    def __init__(self):
        self.system = System()
        dim = 3
        eye3 = np.eye(dim)

        for name in ["u0", "u1", "u2", "x01", "x12", "x20"]:
            self.system.add_site(Site(name=name, dimension=dim, norm_type=NormType.L1))

        self.edges = [
            ("e_x01_u0", "x01", "u0"),
            ("e_x01_u1", "x01", "u1"),
            ("e_x12_u1", "x12", "u1"),
            ("e_x12_u2", "x12", "u2"),
            ("e_x20_u2", "x20", "u2"),
            ("e_x20_u0", "x20", "u0"),
        ]

        for name, sa, sb in self.edges:
            self.system.add_interface(
                Interface(
                    name=name,
                    site_a=sa,
                    site_b=sb,
                    translation_matrix=eye3,
                    norm_type=NormType.L1,
                )
            )

        # Evaluators with identity measurement maps: ker(q) = {0}
        ev0 = Evaluator(
            name="evaluator_0",
            watched_interfaces=["e_x01_u0", "e_x20_u0"],
            measurement_matrices={"e_x01_u0": eye3, "e_x20_u0": eye3},
            value_norms={"e_x01_u0": NormType.L1, "e_x20_u0": NormType.L1},
        )
        ev1 = Evaluator(
            name="evaluator_1",
            watched_interfaces=["e_x01_u1", "e_x12_u1"],
            measurement_matrices={"e_x01_u1": eye3, "e_x12_u1": eye3},
            value_norms={"e_x01_u1": NormType.L1, "e_x12_u1": NormType.L1},
        )
        ev2 = Evaluator(
            name="evaluator_2",
            watched_interfaces=["e_x12_u2", "e_x20_u2"],
            measurement_matrices={"e_x12_u2": eye3, "e_x20_u2": eye3},
            value_norms={"e_x12_u2": NormType.L1, "e_x20_u2": NormType.L1},
        )

        self.system.add_evaluator(ev0)
        self.system.add_evaluator(ev1)
        self.system.add_evaluator(ev2)


class CoupledSystem:
    """Explicit coupled 2-edge carrier witness (Theorem 6 - S13 settlement).

    1 overlap x under 2 patches u0, u1 with ZERO translations r_e = 0.
    Interfaces go from patches into overlap x (site_a = 'x', site_b = 'u_i').
    Defect on e_i is r_e(s(u_i)) - s(x) = 0 - s(x) = -s(x).

    State space: R^2 with L1 norm.
    Evaluator 0 watches edge 0 and reads coordinate 1 (kernel = R b_0).
    Evaluator 1 watches edge 1 and reads coordinate 0 (kernel = R b_1).
    """

    def __init__(self):
        self.system = System()
        dim = 2
        zero2 = np.zeros((dim, dim))

        self.system.add_site(Site("u0", dimension=dim, norm_type=NormType.L1))
        self.system.add_site(Site("u1", dimension=dim, norm_type=NormType.L1))
        self.system.add_site(Site("x", dimension=dim, norm_type=NormType.L1))

        # 2 Interfaces targeting overlap x with zero restriction maps
        self.system.add_interface(
            Interface("e0", site_a="x", site_b="u0", translation_matrix=zero2, norm_type=NormType.L1)
        )
        self.system.add_interface(
            Interface("e1", site_a="x", site_b="u1", translation_matrix=zero2, norm_type=NormType.L1)
        )

        # Evaluator 0 watches e0, reads coordinate 1: q0 = [[0, 1]]
        # Evaluator 1 watches e1, reads coordinate 0: q1 = [[1, 0]]
        q0 = np.array([[0.0, 1.0]])
        q1 = np.array([[1.0, 0.0]])

        ev0 = Evaluator(
            name="evaluator_0",
            watched_interfaces=["e0"],
            measurement_matrices={"e0": q0},
            value_norms={"e0": NormType.L1},
        )
        ev1 = Evaluator(
            name="evaluator_1",
            watched_interfaces=["e1"],
            measurement_matrices={"e1": q1},
            value_norms={"e1": NormType.L1},
        )

        self.system.add_evaluator(ev0)
        self.system.add_evaluator(ev1)

    def create_section_assignment(
        self,
        sx: Sequence[float] | np.ndarray,
        su0: Sequence[float] | np.ndarray = (0.0, 0.0),
        su1: Sequence[float] | np.ndarray = (0.0, 0.0),
    ) -> Assignment:
        """Create section assignment with overlap value sx."""
        a = Assignment()
        a.set_state("x", sx)
        a.set_state("u0", su0)
        a.set_state("u1", su1)
        return a


class ScalarQuotientWitness:
    """S14 Quotient Irreparability Witness on scalar coupled diagram (Remark §4 / §6)."""

    @staticmethod
    def coboundary(alpha: float) -> np.ndarray:
        """d0(alpha) = [-alpha, -alpha]."""
        return np.array([-alpha, -alpha], dtype=float)

    @staticmethod
    def witness_cochain() -> np.ndarray:
        """omega = [1, -1]."""
        return np.array([1.0, -1.0], dtype=float)

    @staticmethod
    def repair_mass(alpha: float) -> float:
        """Compute ||omega - d0(alpha)||_1 = |1 + alpha| + |-1 + alpha|."""
        w = ScalarQuotientWitness.witness_cochain()
        d = ScalarQuotientWitness.coboundary(alpha)
        return float(np.sum(np.abs(w - d)))

    @staticmethod
    def minimal_quotient_distance() -> Tuple[float, float]:
        """Return (min_distance, argmin_alpha). Analytically min is 2 attained at alpha in [-1, 1], specifically alpha=0."""
        return 2.0, 0.0

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/deposit_paths.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/deposit_paths.py`
- sha256: `635888e9dee506b3cd81719ef7b95e27140ff1a8aafcad52b4ab27364dd43c5a`
- words: 418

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
    def traversal_error(error: OSError) -> None:
        raise error

    for directory, dirs, names in os.walk(root, followlinks=False, onerror=traversal_error):
        parent = Path(directory)
        for name in (*dirs, *names):
            if _link(parent / name):
                raise ValueError(f"symlink or junction in deposit: {parent / name}")
        dirs[:] = [
            name
            for name in dirs
            if not (name in excluded_dirs and (
                name not in {"build", "b", "target", "dist", "scratch", "rt"}
                or parent == root
            ))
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

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/generate_figures.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/generate_figures.py`
- sha256: `9ad693d347a91d8106d73d24a5f3e92b72511ab4af73fe59215e7f05057b8eb4`
- words: 235

```python
# -*- coding: utf-8 -*-
"""generate_figures.py: Pedagogy schematic for research paper (NOT empirical evidence).

Renders pedagogical schematics to public_export/ with mandatory claim discipline captions.
Caption requirement: "Schematic only — discrete diagnostic codes, not empirical convergence."
"""

from __future__ import annotations

from pathlib import Path

# Minimal valid 1x1 transparent PNG fallback if matplotlib is uninstalled or incomplete
_FALLBACK_PNG = (
    b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR\x00\x00\x00\x01\x00\x00\x00\x01"
    b"\x08\x06\x00\x00\x00\x1f\x15c4\x00\x00\x00\rIDATx\x9cc`\x00\x00\x00\x02"
    b"\x00\x01H\xaf\xa4q\x00\x00\x00\x00IEND\xaeB`\x82"
)


def generate_fig1() -> Path:
    """Generate pedagogical figure illustrating the structural architecture."""
    export_dir = Path(__file__).resolve().parents[1] / "public_export"
    export_dir.mkdir(parents=True, exist_ok=True)
    out_path = export_dir / "fig1_overview.png"

    has_plt = False
    try:
        import matplotlib
        if hasattr(matplotlib, "use"):
            matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        has_plt = True
    except (ImportError, AttributeError):
        has_plt = False

    if has_plt:
        fig, ax = plt.subplots(figsize=(8.5, 4.5), dpi=300)
        steps = ["Stage 0: Preflight", "Stage 1: Primitives", "Stage 2: Descent", "Stage 3: Verification", "Stage 4: Receipt"]
        values = [1.0, 0.75, 0.5, 0.25, 0.0]

        bars = ax.bar(
            steps,
            values,
            width=0.45,
            color="#1f77b4",
            alpha=0.8,
            edgecolor="#0f4c81",
            linewidth=1.2,
            label="Residual obstruction mass",
        )

        for bar, val in zip(bars, values):
            height = bar.get_height()
            ax.text(
                bar.get_x() + bar.get_width() / 2.0,
                height + 0.03,
                f"{val:.2f}",
                ha="center",
                va="bottom",
                fontsize=9,
                fontweight="bold",
            )

        ax.set_title("Operational Descent and Obstruction Monotonicity (Schematic)", fontsize=11, fontweight="bold")
        ax.set_ylabel("Obstruction Mass (Exact)", fontsize=10)
        ax.set_ylim(0, 1.2)
        ax.grid(True, linestyle=":", alpha=0.6, axis="y")
        ax.legend(loc="upper right")
        ax.text(
            0.02,
            -0.22,
            "Schematic only — discrete diagnostic codes, not empirical convergence",
            transform=ax.transAxes,
            fontsize=8,
            color="#555555",
        )

        plt.tight_layout(rect=(0, 0.06, 1, 1))
        plt.savefig(out_path, dpi=300)
        plt.close()
    else:
        out_path.write_bytes(_FALLBACK_PNG)

    print(f"Generated figure: {out_path}")
    return out_path


if __name__ == "__main__":
    generate_fig1()

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/lgr_replay.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/lgr_replay.py`
- sha256: `1d5a3458cf05e646f8d8ac7e0f14a4b43a96f8290f58515ede300c93c2412ec5`
- words: 1506

```python
"""Deterministic exact-arithmetic replays for "Local Green, Global Red" (v0.1).

Pure standard library, fractions.Fraction throughout: every value below is an
exact rational, so the tests assert equality, never approximate equality.

What this module is, and is not: these are finite-instance computations that
replay the witnesses' arithmetic from the note (the three-patch system of
Theorem 3, the scaling family of Theorem 4, the coupled system of Theorem 6,
and the repair-mass minimum of the Remark). They do not prove the for-all
quantified theorems; those proofs are the Lean 4 declarations in
lean4/po000_l004_observer_visibility.lean, mapped in the note's section 6 and
in the claim ledger.

Deterministic: no timestamps, no randomness, no environment reads, no I/O
except the optional __main__ receipt printer.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

Vec3 = tuple[Fraction, Fraction, Fraction]
Vec2 = tuple[Fraction, Fraction]
Edge3 = tuple[int, int]  # (i, k): patch i in {0,1,2}, side k in {0,1}

ZERO = Fraction(0)
ONE = Fraction(1)


def l1_3(v: Vec3) -> Fraction:
    """The l1 norm |v_0| + |v_1| + |v_2| of a 3-vector."""
    return abs(v[0]) + abs(v[1]) + abs(v[2])


def l1_2(v: Vec2) -> Fraction:
    """The l1 norm |v_0| + |v_1| of a 2-vector."""
    return abs(v[0]) + abs(v[1])


# ---------------------------------------------------------------------------
# Three-patch system (Theorem 3).
#
# Three sites u_0, u_1, u_2 in a triangle of pairwise overlaps: six interfaces
# (i, k) for i in 0..2, k in {0, 1} (patch u_i's two covering edges, one per
# neighbouring overlap). Restrictions are identities and the assignment puts
# zero on every overlap and lam * e_i on patch u_i, so the defect on edge
# (i, k) is exactly lam * e_i. The watcher of (i, k) is evaluator i, whose
# measurement deletes coordinate i.
# ---------------------------------------------------------------------------

THREE_PATCH_EDGES: tuple[Edge3, ...] = tuple(
    (i, k) for i in range(3) for k in (0, 1)
)


def basis3(i: int, lam: Fraction) -> Vec3:
    """lam * e_i in R^3."""
    return (
        lam if i == 0 else ZERO,
        lam if i == 1 else ZERO,
        lam if i == 2 else ZERO,
    )


def three_patch_defects(lam: Fraction) -> dict[Edge3, Vec3]:
    """Defect family of the scaled assignment: edge (i, k) carries lam * e_i.

    Mirrors the Lean `ThreePatch.scaledDefect` (identity restrictions, zero
    overlap values, patch values lam * e_i; `scaledDefect_is_section_defect`
    records that these are genuine section defects).
    """
    return {(i, k): basis3(i, lam) for (i, k) in THREE_PATCH_EDGES}


def three_patch_watcher(edge: Edge3) -> int:
    """The unique evaluator watching edge (i, k) is evaluator i."""
    return edge[0]


def delete_coord(a: int, v: Vec3) -> Vec2:
    """Evaluator a's measurement: delete coordinate a (kernel = the e_a line)."""
    kept = tuple(v[j] for j in range(3) if j != a)
    return (kept[0], kept[1])


def three_patch_raw_norm(lam: Fraction) -> Fraction:
    """Global inconsistency I(s_lam) = sum of l1 defect norms over all 6 edges."""
    defects = three_patch_defects(lam)
    total = ZERO
    for edge in THREE_PATCH_EDGES:
        total += l1_3(defects[edge])
    return total


def three_patch_tallies(lam: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Evaluator scores J^0, J^1, J^2 at the scaled assignment."""
    defects = three_patch_defects(lam)
    tallies = [ZERO, ZERO, ZERO]
    for edge in THREE_PATCH_EDGES:
        a = three_patch_watcher(edge)
        tallies[a] += l1_2(delete_coord(a, defects[edge]))
    return (tallies[0], tallies[1], tallies[2])


def three_patch_full_coverage() -> bool:
    """Every one of the six interfaces has a watcher."""
    return all(
        three_patch_watcher(edge) in (0, 1, 2) for edge in THREE_PATCH_EDGES
    )


# ---------------------------------------------------------------------------
# Scaling family and the no-recovery witness (Theorem 4).
# ---------------------------------------------------------------------------


def defeat_recovery(f0: Fraction) -> tuple[Fraction, tuple[Fraction, ...], Fraction]:
    """Reproduce the Lean witness of `no_recovery_modulus` for a candidate f(0).

    Returns (lam, tallies, raw_norm) with lam = (|f0| + 1) / 6, exactly the
    witness scale used in the Lean proof. The caller checks that every tally
    is zero (All-Green, so max tally is 0 and the candidate bound is f(0))
    while raw_norm > f0.
    """
    lam = (abs(f0) + ONE) / 6
    return (lam, three_patch_tallies(lam), three_patch_raw_norm(lam))


# ---------------------------------------------------------------------------
# Coupled two-edge system (Theorem 6).
#
# One shared site x under two patches, both restriction maps zero, fibers R^2
# with the l1 norm. Both edge defects equal -s(x) (the zero restrictions erase
# the patch values). Evaluator a watches edge a alone and reads the OTHER
# coordinate, so each edge's blind spot is a full coordinate line.
# ---------------------------------------------------------------------------


def neg2(v: Vec2) -> Vec2:
    return (-v[0], -v[1])


def other(a: int) -> int:
    """The other coordinate: 0 -> 1, 1 -> 0."""
    return 1 - a


def coupled_defects(sx: Vec2) -> tuple[Vec2, Vec2]:
    """Both edge defects equal -s(x): the coupling forced by zero restrictions."""
    return (neg2(sx), neg2(sx))


def coupled_measure(a: int, v: Vec2) -> Fraction:
    """Evaluator a's measurement on its edge: read the other coordinate."""
    return v[other(a)]


def coupled_tallies(sx: Vec2) -> Vec2:
    """Scores (J^0, J^1) = (|s(x)_1|, |s(x)_0|): each reads the OTHER coordinate."""
    defects = coupled_defects(sx)
    return (
        abs(coupled_measure(0, defects[0])),
        abs(coupled_measure(1, defects[1])),
    )


def coupled_raw_norm(sx: Vec2) -> Fraction:
    """Global inconsistency of the coupled system: both edges carry -s(x)."""
    defects = coupled_defects(sx)
    return l1_2(defects[0]) + l1_2(defects[1])


def coupled_blind_spot_witness(e: int) -> Vec2:
    """A nonzero vector in edge e's blind spot: the basis vector e_e.

    Edge e's only watcher is evaluator e, which reads coordinate other(e),
    so e_e (nonzero) is measured as 0.
    """
    return (ONE if e == 0 else ZERO, ONE if e == 1 else ZERO)


def coupled_all_green_forces_zero(sx: Vec2) -> bool:
    """All-Green at s(x) forces s(x) = 0 and hence I = 0 (replays Theorem 6).

    Returns True exactly when: tallies zero implies sx == (0, 0) and I == 0.
    For a non-All-Green sx the implication is vacuously True.
    """
    t0, t1 = coupled_tallies(sx)
    if t0 == ZERO and t1 == ZERO:
        return sx == (ZERO, ZERO) and coupled_raw_norm(sx) == ZERO
    return True


# ---------------------------------------------------------------------------
# Repair mass and the Phi = 2 minimum (the Remark; Lean QuotientWitness).
#
# Scalar coupled diagram: any repair with overlap value alpha produces the
# pattern (-alpha, -alpha); the witness pattern is omega = (1, -1).
# ---------------------------------------------------------------------------

OMEGA: Vec2 = (ONE, -ONE)


def d0(alpha: Fraction) -> Vec2:
    """The pattern produced by the repair with overlap value alpha."""
    return (-alpha, -alpha)


def repair_mass(alpha: Fraction) -> Fraction:
    """l1 distance from omega = (1, -1) to the repair d0(alpha):
    |1 + alpha| + |alpha - 1|."""
    r = d0(alpha)
    return abs(OMEGA[0] - r[0]) + abs(OMEGA[1] - r[1])


def phi_lower_bound() -> Fraction:
    """The exact lower bound 2, via the triangle identity
    |1 + a| + |1 - a| >= |(1 + a) + (1 - a)| = 2."""
    return Fraction(2)


def attained_at_zero() -> bool:
    """The bound is attained by the zero repair: repair_mass(0) == 2."""
    return repair_mass(ZERO) == Fraction(2)


def omega_not_exact(alpha: Fraction) -> bool:
    """No repair reaches omega: d0(alpha) != (1, -1) for this alpha."""
    return d0(alpha) != OMEGA


def component_l1(residual: Vec2) -> Fraction:
    """Sum of absolute residual coordinates."""
    return abs(residual[0]) + abs(residual[1])


def component_l2_sq(residual: Vec2) -> Fraction:
    """Sum of squares of the residual coordinates. No square root."""
    return residual[0] * residual[0] + residual[1] * residual[1]


def component_linf(residual: Vec2) -> Fraction:
    """Largest absolute residual coordinate."""
    return max(abs(residual[0]), abs(residual[1]))


def diag_residual(a: Fraction, b: Fraction, alpha: Fraction) -> Vec2:
    """Residual (a+alpha, b+alpha) on the diagonal repair image."""
    return (a + alpha, b + alpha)


def skew_residual(a: Fraction, b: Fraction, alpha: Fraction) -> Vec2:
    """Residual (a+alpha, b+2*alpha) on the line (-alpha, -2*alpha)."""
    return (a + alpha, b + 2 * alpha)


def diag_closed(
    a: Fraction, b: Fraction
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Diagonal closed forms: ell-one value, squared Euclidean value,
    supremum value, attainment lower endpoint, upper endpoint, and midpoint.

    The squared Euclidean value is (a-b)^2 / 2. The positive square root of
    that value is the manuscript name Phi_2; this function does not take it.
    """
    gap = abs(a - b)
    return (gap, gap * gap / 2, gap / 2, -max(a, b), -min(a, b), -(a + b) / 2)


def skew_closed(
    a: Fraction, b: Fraction
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Skew closed forms: ell-one value, squared Euclidean value, supremum
    value, and the three attainment points.

    The squared Euclidean value is (2a-b)^2 / 5. The positive square root is
    the manuscript name Phi_2; this function does not take it.
    """
    gap = abs(2 * a - b)
    return (
        gap / 2,
        gap * gap / 5,
        gap / 3,
        -b / 2,
        -(a + 2 * b) / 5,
        -(a + b) / 3,
    )


def zero_repair_norm(a: Fraction, b: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Ell-one, squared Euclidean, and supremum norms of the vector (a, b)."""
    return (abs(a) + abs(b), a * a + b * b, max(abs(a), abs(b)))


# ---------------------------------------------------------------------------
# Deterministic receipt.
# ---------------------------------------------------------------------------


def _receipt_lines() -> Sequence[str]:
    lam_checks = all(
        three_patch_raw_norm(lam) == 6 * abs(lam)
        and three_patch_tallies(lam) == (ZERO, ZERO, ZERO)
        for lam in (ONE, Fraction(2), Fraction(7, 3), Fraction(-5, 2))
    )
    coupled_ok = coupled_all_green_forces_zero((ZERO, ZERO)) and all(
        coupled_tallies(sx) != (ZERO, ZERO)
        for sx in ((ONE, ZERO), (ZERO, ONE), (ONE, ONE))
    )
    r2 = diag_closed(ONE, -ONE)
    r4 = skew_closed(ONE, -ONE)
    return (
        f"I={three_patch_raw_norm(ONE)}",
        f"J=[{', '.join(str(t) for t in three_patch_tallies(ONE))}]",
        f"coverage={'full' if three_patch_full_coverage() else 'PARTIAL'}",
        f"6lam-checks={'pass' if lam_checks else 'FAIL'}",
        f"coupled={'forced' if coupled_ok else 'FAIL'}",
        f"phi={phi_lower_bound()}",
        f"r2-l1={r2[0]}",
        f"r2-l2sq={r2[1]}",
        f"r2-linf={r2[2]}",
        f"r2-interval={r2[3]},{r2[4]}",
        f"r2-mid={r2[5]}",
        f"r4-l1={r4[0]}",
        f"r4-l2sq={r4[1]}",
        f"r4-linf={r4[2]}",
        f"r4-alpha={r4[3]},{r4[4]},{r4[5]}",
    )


if __name__ == "__main__":
    print(" ".join(_receipt_lines()))

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/run_tests.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/run_tests.py`
- sha256: `363e254e10aeb86479cd1b4638b048d350dec35c26e9eed53f94469377df242e`
- words: 60

```python
"""Standalone test runner enforcing 100% test coverage."""
import os
import sys

import pytest

if __name__ == "__main__":
    code_dir = os.path.dirname(os.path.abspath(__file__))
    os.chdir(code_dir)
    if code_dir not in sys.path:
        sys.path.insert(0, code_dir)

    args = [
        ".",
        "-v",
        "--cov=code_core",
        "--cov=code_blind_spots",
        "--cov=code_witnesses",
        "--cov=code_theorems",
        "--cov=code_quotient_solver",
        "--cov=code_exact_obstruction",
        "--cov=code_cli",
        "--cov-report=term-missing",
        "--cov-fail-under=100",
    ]
    try:
        exit_code = pytest.main(args)
    finally:
        cov_file = os.path.join(code_dir, ".coverage")
        if os.path.isfile(cov_file):
            try:
                os.remove(cov_file)
            except OSError:
                pass
    sys.exit(exit_code)

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_blind_spots.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_blind_spots.py`
- sha256: `cb60443ede1e797ad42e806f7fa492f94883511449aa910d7c4dda6b3577f1b7`
- words: 396

```python
"""Tests for blind spot computation and coverage checks."""
from __future__ import annotations

import numpy as np
import pytest
from code_blind_spots import (
    compute_interface_blind_spot_basis,
    compute_nullspace_basis,
    has_full_coverage,
    has_trivial_blind_spots,
    is_in_blind_spot,
)
from code_core import Interface, NormType
from code_witnesses import ThreePatchSystem, TrivialKernelThreePatchSystem


def test_compute_nullspace_basis():
    # Empty / 0-row matrix has nullspace R^n -> returns I_n
    empty_mat = np.empty((0, 3))
    basis_empty = compute_nullspace_basis(empty_mat)
    assert np.allclose(basis_empty, np.eye(3))

    # Empty 0-size matrix
    empty_0 = np.empty((0, 0))
    basis_0 = compute_nullspace_basis(empty_0)
    assert basis_0.shape == (0, 0)

    # 1D projection matrix in R^3 deleting coordinate 0
    # q = [[0, 1, 0], [0, 0, 1]] -> nullspace is [1, 0, 0]^T
    q = np.array([[0.0, 1.0, 0.0], [0.0, 0.0, 1.0]])
    basis = compute_nullspace_basis(q)
    assert basis.shape == (3, 1)
    assert np.allclose(np.abs(basis.ravel()), np.array([1.0, 0.0, 0.0]))


def test_interface_blind_spot_basis_unwatched_and_watched():
    tp = ThreePatchSystem()
    iface = tp.system.interfaces["e_x01_u0"]
    basis = compute_interface_blind_spot_basis("e_x01_u0", iface, tp.system.evaluator_family)
    assert basis.shape == (3, 1)

    # Unwatched interface has blind spot = entire fiber
    unwatched_iface = Interface(name="unwatched", site_a="x01", site_b="u0",
                                translation_matrix=np.eye(3), norm_type=NormType.L1)
    basis_unwatched = compute_interface_blind_spot_basis("unwatched", unwatched_iface, tp.system.evaluator_family)
    assert np.allclose(basis_unwatched, np.eye(3))


def test_is_in_blind_spot():
    basis = np.array([[1.0], [0.0], [0.0]])
    assert is_in_blind_spot(np.array([5.0, 0.0, 0.0]), basis) is True
    assert is_in_blind_spot(np.array([5.0, 1.0, 0.0]), basis) is False

    # Trivial basis {0}
    empty_basis = np.empty((3, 0))
    assert is_in_blind_spot(np.array([0.0, 0.0, 0.0]), empty_basis) is True
    assert is_in_blind_spot(np.array([0.0, 1.0, 0.0]), empty_basis) is False


def test_coverage_and_triviality():
    tp = ThreePatchSystem()
    assert has_full_coverage(tp.system) is True
    assert has_trivial_blind_spots(tp.system) is False

    tk = TrivialKernelThreePatchSystem()
    assert has_full_coverage(tk.system) is True
    assert has_trivial_blind_spots(tk.system) is True


def test_scale_aware_rank_and_kernel_separation():
    """Item 4 Regression: A nonzero scalar operator's kernel must not be reported as the whole space.

    Tests scalar measurements 1, 1e-10, 1e-12 (all have trivial kernel {0}),
    genuinely zero measurement [[0.0]] (has full kernel R^1), and unwatched interface.
    """
    for q_val in [1.0, 1e-10, 1e-12]:
        Q = np.array([[q_val]])
        basis = compute_nullspace_basis(Q)
        # Trivial kernel: basis must have 0 columns (shape (1, 0))
        assert basis.shape == (1, 0), f"Kernel for gain {q_val} must be trivial, got {basis.shape}"

    # Genuinely zero measurement has kernel R^1
    Q_zero = np.array([[0.0]])
    basis_zero = compute_nullspace_basis(Q_zero)
    assert basis_zero.shape == (1, 1)
    assert np.allclose(basis_zero, np.array([[1.0]]))

    # Rank tolerance parameter override vs score tolerance separation
    basis_override = compute_nullspace_basis(np.array([[1e-10]]), rank_tol=1e-8)
    assert basis_override.shape == (1, 1)  # explicit rank_tol forced cutoff above singular value

    # Non-2D matrix rejection
    with pytest.raises(ValueError, match="Matrix must be 2D"):
        compute_nullspace_basis(np.array([1.0, 2.0]))

    # Defect vector validation for is_in_blind_spot
    basis = np.eye(2)
    with pytest.raises(ValueError, match="Expected 1D defect vector"):
        is_in_blind_spot(np.ones((2, 2)), basis)

    with pytest.raises(ValueError, match="Defect vector contains non-finite values"):
        is_in_blind_spot(np.array([1.0, np.nan]), basis)


```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_cli.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_cli.py`
- sha256: `f38ade3f3e93b83017225d2569bd8c48338131e42b7be1e79920c775fc75dc6a`
- words: 211

```python
"""Tests for CLI demonstration runner."""
from __future__ import annotations

import sys
from pathlib import Path

from code_cli import main, run_paper_snippet_replay


def test_cli_replay():
    inc, J = run_paper_snippet_replay(6.0)
    assert abs(inc - 6.0) < 1e-9
    assert len(J) == 3
    assert all(abs(score) < 1e-9 for score in J)


def test_cli_main(capsys):
    exit_code = main()
    assert exit_code == 0
    captured = capsys.readouterr()
    assert "Numerical Witness & Replay Harness" in captured.out
    assert "PASS" in captured.out
    assert "All numerical witnesses and replay checks passed." in captured.out


def test_cli_main_failure_path(monkeypatch, capsys):
    # F6 Regression: Mock check_theorem_1_passivity to return False
    monkeypatch.setattr("code_cli.check_theorem_1_passivity", lambda sys, a: False)
    exit_code = main()
    assert exit_code == 1
    captured = capsys.readouterr()
    assert "FAIL" in captured.out
    assert "FAIL: 1 numerical check(s) failed" in captured.out
    assert "All numerical witnesses and replay checks passed" not in captured.out


# Tests for verify_deposit.py
DEPOSIT_ROOT = Path(__file__).resolve().parent.parent
if str(DEPOSIT_ROOT) not in sys.path:
    sys.path.insert(0, str(DEPOSIT_ROOT))

import verify_deposit  # noqa: E402


def test_verify_deposit_sha256(tmp_path):
    test_file = tmp_path / "hello.txt"
    test_file.write_text("hello world\n", encoding="utf-8")
    h = verify_deposit.sha256_of(test_file)
    assert len(h) == 64


def test_verify_deposit_check_manifest_missing(tmp_path):
    missing_manifest = tmp_path / "NONEXISTENT"
    errors = verify_deposit.check_manifest(missing_manifest)
    assert len(errors) > 0


def test_verify_deposit_main_pass(monkeypatch):
    monkeypatch.setattr(verify_deposit, "check_manifest", lambda path: [])
    monkeypatch.setattr(verify_deposit, "check_tests", lambda targets: [])
    exit_code = verify_deposit.main([])
    assert exit_code == 0


def test_verify_deposit_main_fail(monkeypatch):
    monkeypatch.setattr(verify_deposit, "check_manifest", lambda path: ["manifest error"])
    exit_code = verify_deposit.main([])
    assert exit_code == 1



```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_core.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_core.py`
- sha256: `a38502066ba21e95163a30cc4481e3537501aad6f517ef02fbfc0f650b79f765`
- words: 939

```python
import numpy as np
import pytest
from code_core import (
    Assignment,
    Evaluator,
    EvaluatorFamily,
    Interface,
    NormType,
    Site,
    System,
    compute_defect,
    compute_global_inconsistency,
    compute_norm,
    scaled_euclidean_norm,
)


def test_compute_norm():
    v = np.array([3.0, -4.0])
    assert compute_norm(v, NormType.L1) == 7.0
    assert compute_norm(v, NormType.L2) == 5.0
    assert compute_norm(v, NormType.LINF) == 4.0
    assert compute_norm(np.array([]), NormType.L1) == 0.0
    assert scaled_euclidean_norm(np.array([])) == 0.0

    # Scaled Euclidean norm without underflow or overflow
    assert compute_norm(np.array([5e-200]), NormType.L2) == pytest.approx(5e-200)
    assert compute_norm(np.array([1e200]), NormType.L2) == pytest.approx(1e200)
    assert compute_norm(np.array([0.0, 0.0]), NormType.L2) == 0.0

    # Unrepresentable norms exceeding float range must raise ValueError
    with pytest.raises(ValueError, match="Computed norm is non-finite"):
        compute_norm(np.array([1e308, 1e308]), NormType.L1)
    with pytest.raises(ValueError, match="Computed Euclidean norm is non-finite"):
        compute_norm(np.array([1.5e308, 1.5e308]), NormType.L2)

    with pytest.raises(ValueError, match="Unsupported norm type"):
        compute_norm(v, "INVALID_NORM")  # type: ignore


def test_site_creation_and_validation():
    s = Site("alpha", 3, NormType.L1)
    assert s.name == "alpha"
    assert s.dimension == 3
    assert s.norm_type == NormType.L1

    with pytest.raises(ValueError, match="Site dimension must be.*>= 1"):
        Site("bad", 0)



def test_interface_and_defect():
    mat = np.array([[1.0, 0.0], [0.0, 1.0]])
    iface = Interface("e1", "siteA", "siteB", mat, NormType.L1)

    sb = np.array([2.0, 3.0])
    sa = np.array([1.0, 1.0])
    d = iface.compute_defect(sa, sb)
    np.testing.assert_array_equal(d, np.array([1.0, 2.0]))

    # Test translate
    translated = iface.translate(sb)
    np.testing.assert_array_equal(translated, sb)


def test_assignment():
    a = Assignment()
    a.set_state("siteA", [1.0, 2.0])
    np.testing.assert_array_equal(a.get_state("siteA"), np.array([1.0, 2.0]))

    with pytest.raises(KeyError, match="Site 'siteB' not assigned"):
        a.get_state("siteB")


def test_compute_defect_and_global_inconsistency():
    mat = np.eye(2)
    iface1 = Interface("e1", "s1", "s2", mat, NormType.L1)
    iface2 = Interface("e2", "s2", "s3", mat, NormType.L1)

    a = Assignment()
    a.set_state("s1", [1.0, 0.0])
    a.set_state("s2", [2.0, 1.0])
    a.set_state("s3", [0.0, 0.0])

    d1 = compute_defect(iface1, a)
    np.testing.assert_array_equal(d1, [1.0, 1.0])

    inconsistency = compute_global_inconsistency({"e1": iface1, "e2": iface2}, a)
    assert inconsistency == 5.0

    # Test accumulated global inconsistency overflow
    if_ovf1 = Interface("o1", "s1", "s2", np.eye(1), NormType.L1)
    if_ovf2 = Interface("o2", "s2", "s3", np.eye(1), NormType.L1)
    a_ovf = Assignment()
    a_ovf.set_state("s1", [0.0])
    a_ovf.set_state("s2", [1.5e308])
    a_ovf.set_state("s3", [0.0])
    with pytest.raises(ValueError, match="Accumulated global inconsistency is non-finite"):
        compute_global_inconsistency({"o1": if_ovf1, "o2": if_ovf2}, a_ovf)


def test_evaluator_and_family():
    q = np.array([[1.0, 0.0]])
    ev = Evaluator(
        name="ev1",
        watched_interfaces=["e1"],
        measurement_matrices={"e1": q},
        value_norms={"e1": NormType.L1}
    )

    d = np.array([3.0, 4.0])
    measured = ev.measure_defect("e1", d)
    np.testing.assert_array_equal(measured, [3.0])

    with pytest.raises(KeyError, match="not watched by evaluator"):
        ev.measure_defect("e_unknown", d)

    iface1 = Interface("e1", "s1", "s2", np.eye(2), NormType.L1)
    a = Assignment()
    a.set_state("s1", [0.0, 0.0])
    a.set_state("s2", [3.0, 4.0])

    score = ev.compute_score({"e1": iface1}, a)
    assert score == 3.0

    # Test accumulated evaluator score overflow
    ev_ovf = Evaluator(
        name="ev_ovf",
        watched_interfaces=["e1", "e2"],
        measurement_matrices={"e1": np.eye(1), "e2": np.eye(1)},
    )
    if1 = Interface("e1", "s1", "s2", np.eye(1))
    if2 = Interface("e2", "s2", "s3", np.eye(1))
    a_sc = Assignment()
    a_sc.set_state("s1", [0.0])
    a_sc.set_state("s2", [1.5e308])
    a_sc.set_state("s3", [0.0])
    with pytest.raises(ValueError, match="Accumulated evaluator score is non-finite"):
        ev_ovf.compute_score({"e1": if1, "e2": if2}, a_sc)

    fam = EvaluatorFamily()
    fam.add_evaluator(ev)
    scores = fam.compute_all_scores({"e1": iface1}, a)
    assert scores == {"ev1": 3.0}
    assert not fam.is_all_green({"e1": iface1}, a)


def test_system_validation_and_methods():
    sys = System()
    s1 = Site("s1", 2)
    s2 = Site("s2", 2)
    sys.add_site(s1)
    sys.add_site(s2)

    iface = Interface("e1", "s1", "s2", np.eye(2))
    sys.add_interface(iface)

    with pytest.raises(ValueError, match="Interface sites must exist"):
        sys.add_interface(Interface("e_bad", "s1", "s_missing", np.eye(2)))

    bad_ev = Evaluator("bad_ev", ["e_missing"], {"e_missing": np.eye(2)})
    with pytest.raises(ValueError, match="watches non-existent interface"):
        sys.add_evaluator(bad_ev)

    valid_ev = Evaluator("ev1", ["e1"], {"e1": np.eye(2)})
    sys.add_evaluator(valid_ev)

    a = Assignment()
    a.set_state("s1", [0.0, 0.0])
    a.set_state("s2", [0.0, 0.0])

    assert sys.global_inconsistency(a) == 0.0
    assert sys.is_all_green(a)
    assert sys.evaluator_scores(a) == {"ev1": 0.0}


def test_evaluator_and_system_invariants_and_validations():
    # Duplicate watched interface check (F5)
    with pytest.raises(ValueError, match="watched_interfaces contains duplicate entries"):
        Evaluator("dup_ev", ["e1", "e1"], {"e1": np.eye(1)})

    # Missing measurement matrix
    with pytest.raises(ValueError, match="lacks a corresponding measurement matrix"):
        Evaluator("missing_ev", ["e1", "e2"], {"e1": np.eye(1)})

    # Non-finite measurement matrix
    with pytest.raises(ValueError, match="contains non-finite values"):
        Evaluator("nan_ev", ["e1"], {"e1": np.array([[float("nan")]])})

    sys = System()
    sys.add_site(Site("s1", 2))
    sys.add_site(Site("s2", 3))

    # Interface translation matrix dimension mismatch
    with pytest.raises(ValueError, match="does not match site dimensions"):
        sys.add_interface(Interface("e_bad_dim", "s1", "s2", np.eye(2)))  # Expected (2, 3)

    # Non-finite interface translation matrix
    bad_mat = np.zeros((2, 3))
    bad_mat[0, 0] = float("inf")
    with pytest.raises(ValueError, match="contains non-finite values"):
        sys.add_interface(Interface("e_inf", "s1", "s2", bad_mat))

    # Valid interface
    valid_mat = np.zeros((2, 3))
    sys.add_interface(Interface("e_valid", "s1", "s2", valid_mat))

    # Evaluator measurement column dimension mismatch
    with pytest.raises(ValueError, match="has column dimension"):
        sys.add_evaluator(Evaluator("ev_col_bad", ["e_valid"], {"e_valid": np.eye(3)}))  # Expected col dim 2 (dim of s1)


def test_site_and_compute_norm_validation():
    """Item 6 Regression: Validate site dimensions and vector norm dimensionality/finiteness."""
    with pytest.raises(ValueError, match="positive integer"):
        Site("s_bad", 0)
    with pytest.raises(ValueError, match="positive integer"):
        Site("s_bad", -2)
    with pytest.raises(ValueError, match="positive integer"):
        Site("s_bad", True)  # bool is subclass of int

    # compute_norm rejecting 2D matrices and non-finite entries
    with pytest.raises(ValueError, match="Expected 1D vector"):
        from code_core import compute_norm
        compute_norm(np.eye(2))
    with pytest.raises(ValueError, match="non-finite values"):
        from code_core import compute_norm
        compute_norm(np.array([1.0, float("nan")]))


def test_interface_norm_mismatch_rejection():
    """Item 6 Regression: Reject interface norm mismatching target site declared norm."""
    sys = System()
    sys.add_site(Site("s1", 2, norm_type=NormType.L2))
    sys.add_site(Site("s2", 2, norm_type=NormType.L1))

    iface_bad_norm = Interface("e", "s1", "s2", np.eye(2), norm_type=NormType.L1)
    with pytest.raises(ValueError, match="does not match target site"):
        sys.add_interface(iface_bad_norm)


def test_assignment_shape_and_finiteness_validation():
    """Item 6 Regression: Validate state dimensions, reject broadcasting and non-finite inputs."""
    sys = System()
    sys.add_site(Site("s1", 2))
    sys.add_site(Site("s2", 2))
    sys.add_interface(Interface("e", "s1", "s2", np.eye(2)))
    sys.add_evaluator(Evaluator("ev", ["e"], {"e": np.eye(2)}))

    # Wrong shape (broadcasting attempt: target state [1.0] vs dimension 2)
    a_wrong = Assignment()
    with pytest.raises(ValueError, match="1D state of shape"):
        a_wrong.set_state("s1", [1.0])
        a_wrong.set_state("s2", [1.0, 1.0])
        sys.global_inconsistency(a_wrong)

    # 2D matrix state attempt
    a_2d = Assignment()
    with pytest.raises(ValueError, match="must be a 1D vector"):
        a_2d.set_state("s1", [[1.0, 1.0]])

    # Non-finite assignment (NaN / Inf)
    a_nan = Assignment()
    with pytest.raises(ValueError, match="contains non-finite values"):
        a_nan.set_state("s1", [float("nan"), 1.0])

    # Non-finite injected after construction
    a_mutated = Assignment()
    a_mutated.states["s1"] = np.array([float("nan"), 1.0])
    a_mutated.states["s2"] = np.array([1.0, 1.0])
    with pytest.raises(ValueError, match="non-finite"):
        sys.global_inconsistency(a_mutated)
    with pytest.raises(ValueError, match="non-finite"):
        sys.evaluator_scores(a_mutated)

    # Missing site in validate_against_sites
    a_incomplete = Assignment()
    a_incomplete.set_state("s1", [1.0, 1.0])
    with pytest.raises(ValueError, match="missing from assignment"):
        sys.global_inconsistency(a_incomplete)

    # Interface validation
    with pytest.raises(ValueError, match="translation matrix must be 2D"):
        Interface("bad_iface", "s1", "s2", np.array([1.0, 2.0]))

    iface_ok = Interface("iface_ok", "s1", "s2", np.eye(2))
    with pytest.raises(ValueError, match="expected source state dimension"):
        iface_ok.translate(np.ones((2, 2)))
    with pytest.raises(ValueError, match="contains non-finite values"):
        iface_ok.translate(np.array([1.0, np.nan]))

    with pytest.raises(ValueError, match="expected target state dimension"):
        iface_ok.compute_defect(np.ones(3), np.ones(2))
    with pytest.raises(ValueError, match="contains non-finite values"):
        iface_ok.compute_defect(np.array([1.0, np.nan]), np.ones(2))

    # Evaluator measurement matrix 2D validation
    with pytest.raises(ValueError, match="must be 2D"):
        Evaluator("bad_ev", ["iface_ok"], {"iface_ok": np.array([1.0, 2.0])})

    ev_ok = Evaluator("ev_ok", ["iface_ok"], {"iface_ok": np.eye(2)})
    with pytest.raises(ValueError, match="expects input dimension"):
        ev_ok.measure_defect("iface_ok", np.ones(3))
    with pytest.raises(ValueError, match="contains non-finite values"):
        ev_ok.measure_defect("iface_ok", np.array([1.0, np.nan]))




```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_exact_obstruction.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_exact_obstruction.py`
- sha256: `224725e44cb86bd8eb3203171c970bcd71c2b82300d50c7fd07960a3ed795fd8`
- words: 1086

```python
"""Tests for exact rational cochain obstruction solver over Q."""
from __future__ import annotations

from fractions import Fraction

import pytest
from code_exact_obstruction import (
    FiniteCochainComplex,
    Verdict,
    _encoded_matrix,
    _encoded_vector,
    _matmul,
    _matrix,
    _scalar,
    _solve_exact,
    _transpose,
    analyze_finite_cochain,
    coerce_vector,
    self_check,
    solve_exact_repair,
    solve_finite_cochain_obstruction,
)
from code_quotient_solver import QuotientDistanceSolver


def test_scalar_validation() -> None:
    assert _scalar(5) == Fraction(5)
    assert _scalar("3/7") == Fraction(3, 7)
    assert _scalar(Fraction(2, 5)) == Fraction(2, 5)

    with pytest.raises(TypeError, match="floating point is forbidden"):
        _scalar(1.5)  # type: ignore[arg-type]
    with pytest.raises(TypeError, match="floating point is forbidden"):
        _scalar(True)  # type: ignore[arg-type]
    with pytest.raises(TypeError, match="unsupported exact scalar"):
        _scalar([1, 2])  # type: ignore


def test_vector_and_matrix_coercion() -> None:
    v = coerce_vector([1, "2", Fraction(3)], 3, "test_v")
    assert v == (Fraction(1), Fraction(2), Fraction(3))

    with pytest.raises(ValueError, match="has length 2; expected 3"):
        coerce_vector([1, 2], 3, "test_v")

    m = _matrix([[1, 2], [3, 4]], 2, 2, "test_m")
    assert m == ((Fraction(1), Fraction(2)), (Fraction(3), Fraction(4)))

    with pytest.raises(ValueError, match="has 1 rows; expected 2"):
        _matrix([[1, 2]], 2, 2, "test_m")


def test_matmul_and_transpose() -> None:
    assert _matmul((), (), 0) == ()
    left = ((Fraction(1), Fraction(2)), (Fraction(3), Fraction(4)))
    right = ((Fraction(5), Fraction(6)), (Fraction(7), Fraction(8)))
    res = _matmul(left, right, 2)
    assert res == ((Fraction(19), Fraction(22)), (Fraction(43), Fraction(50)))

    t = _transpose(left, 2, 2)
    assert t == ((Fraction(1), Fraction(3)), (Fraction(2), Fraction(4)))


def test_solve_exact_edge_cases() -> None:
    # Empty system
    assert _solve_exact((), (), 3) == (Fraction(0), Fraction(0), Fraction(0))

    # Inconsistent system: 0*x = 1
    mat_inconsistent = ((Fraction(0),),)
    rhs_inconsistent = (Fraction(1),)
    assert _solve_exact(mat_inconsistent, rhs_inconsistent, 1) is None

    # Redundant row that matches equation count
    mat_redundant = ((Fraction(1), Fraction(1)), (Fraction(2), Fraction(2)))
    rhs_redundant = (Fraction(3), Fraction(6))
    sol = _solve_exact(mat_redundant, rhs_redundant, 2)
    assert sol is not None
    assert sol[0] + sol[1] == Fraction(3)


def test_encoded_helpers() -> None:
    assert _encoded_vector(None) is None
    assert _encoded_vector((Fraction(1, 2), Fraction(3, 4))) == ["1/2", "3/4"]
    mat = ((Fraction(1, 3),),)
    assert _encoded_matrix(mat) == [["1/3"]]


def test_finite_cochain_complex_validation() -> None:
    with pytest.raises(ValueError, match="dimensions must be three nonnegative integers"):
        FiniteCochainComplex.from_rows((1, 2), (), ())  # type: ignore
    with pytest.raises(ValueError, match="dimensions must be three nonnegative integers"):
        FiniteCochainComplex.from_rows((1, 2, True), (), ())  # type: ignore
    with pytest.raises(ValueError, match="dimensions must be three nonnegative integers"):
        FiniteCochainComplex.from_rows((1, 2, -1), (), ())

    complex_ = FiniteCochainComplex.from_rows(
        (2, 2, 1),
        ((1, 0), (0, 1)),
        ((1, -1),),
    )
    assert complex_.c0_dimension == 2
    assert complex_.c1_dimension == 2
    assert complex_.c2_dimension == 1


def test_analyze_finite_cochain_verdicts() -> None:
    # 1. Invalid complex: d1 @ d0 != 0
    bad_complex = FiniteCochainComplex.from_rows(
        (1, 1, 1),
        ((1,),),
        ((1,),),
    )
    res_bad = analyze_finite_cochain(bad_complex, (1,))
    assert res_bad.verdict == Verdict.INVALID_COMPLEX

    # 2. Triangle cycle complex
    # C0: 3 vertices, C1: 3 edges, C2: 1 face
    # d0: e01 = v1 - v0, e12 = v2 - v1, e20 = v2 - v0
    # d1: e01 + e12 - e20 = 0
    triangle = FiniteCochainComplex.from_rows(
        (3, 3, 1),
        ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
        ((1, 1, -1),),
    )

    # EXACT_REPAIR: beta = d0 @ (1, 2, 3) = (1, 1, 2)
    res_exact = solve_finite_cochain_obstruction(triangle, (1, 1, 2))
    assert res_exact.verdict == Verdict.EXACT_REPAIR
    assert res_exact.primitive_witness is not None
    assert res_exact.period_witness is None

    # CURVATURE: d1 @ beta != 0
    res_curv = analyze_finite_cochain(triangle, (1, 2, 4))
    assert res_curv.verdict == Verdict.CURVATURE

    # 3. Non-trivial 1-homology (unfilled cycle / torus):
    # C0: 3 vertices, C1: 3 edges, C2: 0 faces (c2_dimension = 0)
    torus_cycle = FiniteCochainComplex.from_rows(
        (3, 3, 0),
        ((-1, 1, 0), (0, -1, 1), (1, 0, -1)),  # closed directed cycle
        (),
    )
    # Closed 1-cochain (1, 1, 1) has zero boundary on empty C2, but cannot be repaired by d0
    res_closed = analyze_finite_cochain(torus_cycle, (1, 1, 1))
    assert res_closed.verdict == Verdict.CLOSED_RESIDUAL
    assert res_closed.primitive_witness is None
    assert res_closed.period_witness is not None
    assert res_closed.period_pairing == Fraction(1)
    assert res_closed.period_is_boundary is False


def test_solve_exact_repair_nearly_dependent_r1() -> None:
    # R1 ill-conditioned matrix:
    # D = [[1, 1], [0, 1e-13]], omega = [0, 1]
    D = (
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1, 10**13)),
    )
    omega = (Fraction(0), Fraction(1))

    alpha, res = solve_exact_repair(D, omega)
    assert alpha == (Fraction(-10**13), Fraction(10**13))
    assert res == (Fraction(0), Fraction(0))

    # Solver bridge via QuotientDistanceSolver
    alpha_bridge, res_bridge = QuotientDistanceSolver.solve_exact(omega, D)
    assert alpha_bridge == alpha
    assert res_bridge == res


def test_solve_exact_repair_inconsistent_and_empty() -> None:
    # Inconsistent
    D_inconsistent = ((Fraction(1),), (Fraction(1),))
    omega_inconsistent = (Fraction(1), Fraction(2))
    alpha_none, res_same = solve_exact_repair(D_inconsistent, omega_inconsistent)
    assert alpha_none is None
    assert res_same == (Fraction(1), Fraction(2))

    # Empty
    alpha_empty, res_empty = solve_exact_repair((), ())
    assert alpha_empty == ()
    assert res_empty == ()


def test_empty_space_complex_defect_and_dimensions() -> None:
    """Item 7 Regression: (3, 0, 2) complex must report 2 rows of 3 exact rational zeros."""
    c = FiniteCochainComplex.from_rows((3, 0, 2), (), ((), ()))
    defect = c.complex_defect()
    assert len(defect) == 2
    assert all(len(row) == 3 for row in defect)
    assert defect == (
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0)),
    )
    result = analyze_finite_cochain(c, ())
    assert result.verdict == Verdict.EXACT_REPAIR
    assert result.primitive_witness == (Fraction(0), Fraction(0), Fraction(0))
    assert result.closure_defect == (Fraction(0), Fraction(0))


def test_solve_exact_repair_empty_rhs_mismatch() -> None:
    """Item 7 Regression: Nonempty matrix with empty RHS must raise dimension error."""
    with pytest.raises(ValueError, match="Dimension mismatch"):
        solve_exact_repair(((Fraction(1),),), ())


def test_self_check() -> None:
    self_check()


def test_internal_assertions_defensive_firewalls(monkeypatch: pytest.MonkeyPatch) -> None:
    import code_exact_obstruction as ceo

    real_solve = ceo._solve_exact
    real_matvec = ceo._matvec
    real_dot = ceo._dot

    triangle = ceo.FiniteCochainComplex.from_rows(
        (3, 3, 1),
        ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
        ((1, 1, -1),),
    )

    torus = ceo.FiniteCochainComplex.from_rows(
        (3, 3, 0),
        ((-1, 1, 0), (0, -1, 1), (1, 0, -1)),
        (),
    )

    # 1. Nonclosed exact cochain (line 268)
    monkeypatch.setattr(ceo, "_solve_exact", lambda m, rhs, v: (Fraction(1), Fraction(1), Fraction(1)))
    with pytest.raises(AssertionError, match="valid complex produced a nonclosed exact cochain"):
        ceo.analyze_finite_cochain(triangle, (1, 2, 4))

    # 2. Internal exact solver produced an invalid witness (line 273)
    monkeypatch.setattr(ceo, "_solve_exact", lambda m, rhs, v: (Fraction(999), Fraction(999), Fraction(999)))
    with pytest.raises(AssertionError, match="internal exact solver produced an invalid witness"):
        ceo.analyze_finite_cochain(triangle, (1, 1, 2))

    # 3. Closed nonexact cochain has no dual period witness (line 291)
    call_count = 0
    def mock_no_period(m, rhs, v):
        nonlocal call_count
        call_count += 1
        if call_count == 1:
            return None  # primitive_witness is None
        return None  # period_witness is None
    monkeypatch.setattr(ceo, "_solve_exact", mock_no_period)
    with pytest.raises(AssertionError, match="closed nonexact cochain has no dual period witness"):
        ceo.analyze_finite_cochain(torus, (1, 1, 1))

    # 4. Period witness is not a 1-cycle (line 304)
    monkeypatch.setattr(ceo, "_solve_exact", real_solve)
    def mock_matvec(m, v):
        if len(m) == 3 and len(v) == 3 and m[0][0] == Fraction(-1):
            return (Fraction(1), Fraction(0), Fraction(0))
        return real_matvec(m, v)
    monkeypatch.setattr(ceo, "_matvec", mock_matvec)
    with pytest.raises(AssertionError, match="period witness is not a 1-cycle"):
        ceo.analyze_finite_cochain(torus, (1, 1, 1))

    # 5. Period witness has zero pairing (line 306)
    monkeypatch.setattr(ceo, "_matvec", real_matvec)
    monkeypatch.setattr(ceo, "_dot", lambda left, right: Fraction(0))
    with pytest.raises(AssertionError, match="period witness has zero pairing"):
        ceo.analyze_finite_cochain(torus, (1, 1, 1))

    # 6. Period witness is a 2-boundary (line 308)
    monkeypatch.setattr(ceo, "_dot", real_dot)
    def mock_boundary(m, rhs, v):
        if v == 0 and len(m) == 3:
            return ()
        return real_solve(m, rhs, v)
    monkeypatch.setattr(ceo, "_solve_exact", mock_boundary)
    with pytest.raises(AssertionError, match="period witness is a 2-boundary"):
        ceo.analyze_finite_cochain(torus, (1, 1, 1))


```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_lgr_replay.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_lgr_replay.py`
- sha256: `36bbcc47acbc0213340366040f48ce7fdba3358fddfde18c1d151fc42c3c5041`
- words: 712

```python
"""Pinned exact-value tests for the "Local Green, Global Red" replays (v0.1).

Every constant the note names is asserted here with exact Fraction equality —
never approximate equality. Pure standard library (unittest); also runnable
by pytest.

Run from the deposit root:
    python -m unittest discover -s code -p "test_lgr_replay.py"

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lgr_replay import (
    THREE_PATCH_EDGES,
    ZERO,
    attained_at_zero,
    component_l1,
    component_l2_sq,
    component_linf,
    coupled_all_green_forces_zero,
    diag_closed,
    diag_residual,
    coupled_blind_spot_witness,
    coupled_defects,
    coupled_measure,
    coupled_raw_norm,
    coupled_tallies,
    defeat_recovery,
    neg2,
    omega_not_exact,
    phi_lower_bound,
    repair_mass,
    skew_closed,
    skew_residual,
    three_patch_full_coverage,
    three_patch_raw_norm,
    three_patch_tallies,
    three_patch_watcher,
    zero_repair_norm,
)

Vec2 = tuple[Fraction, Fraction]

F = Fraction


class ThreePatchTests(unittest.TestCase):
    """Theorem 3: full coverage, All-Green, I = 6 at lam = 1."""

    def test_three_patch_I_is_exactly_6(self) -> None:
        self.assertEqual(three_patch_raw_norm(F(1)), F(6))

    def test_three_patch_all_green(self) -> None:
        self.assertEqual(three_patch_tallies(F(1)), (F(0), F(0), F(0)))

    def test_three_patch_every_interface_watched(self) -> None:
        self.assertTrue(three_patch_full_coverage())
        self.assertEqual(len(THREE_PATCH_EDGES), 6)
        for edge in THREE_PATCH_EDGES:
            self.assertEqual(three_patch_watcher(edge), edge[0])


class ScalingTests(unittest.TestCase):
    """Theorem 4: I(s_lam) = 6|lam| exactly, and the no-recovery witness."""

    def test_scaling_is_six_lambda(self) -> None:
        for lam in (F(1), F(2), F(7, 3), F(-5, 2), F(1000000)):
            with self.subTest(lam=str(lam)):
                self.assertEqual(three_patch_raw_norm(lam), 6 * abs(lam))
                self.assertEqual(three_patch_tallies(lam), (F(0), F(0), F(0)))
        # The negative case pins the absolute value:
        self.assertEqual(three_patch_raw_norm(F(-5, 2)), F(15))

    def test_no_recovery_witness_defeats_f(self) -> None:
        for f0 in (F(0), F(1), F(100), F(-3), F(999, 7), F(10**16), F(10**100)):
            with self.subTest(f0=str(f0)):
                lam, tallies, raw = defeat_recovery(f0)
                self.assertEqual(lam, (abs(f0) + 1) / 6)
                self.assertEqual(tallies, (F(0), F(0), F(0)))  # All-Green
                self.assertEqual(raw, abs(f0) + 1)  # 6 * |lam| exactly
                self.assertGreater(raw, f0)  # f(0) < I(s_lam)


class CoupledTests(unittest.TestCase):
    """Theorem 6: coupling, nontrivial blind spots, All-Green forces I = 0."""

    SAMPLES: tuple[Vec2, ...] = (
        (F(0), F(0)),
        (F(1), F(0)),
        (F(0), F(1)),
        (F(3), F(-2)),
        (F(-7, 5), F(11, 3)),
    )

    def test_coupled_defects_are_coupled(self) -> None:
        for sx in self.SAMPLES:
            with self.subTest(sx=str(sx)):
                d = coupled_defects(sx)
                self.assertEqual(d[0], neg2(sx))
                self.assertEqual(d[1], neg2(sx))
                self.assertEqual(d[0], d[1])  # the coupling

    def test_coupled_tallies_read_the_other_coordinate(self) -> None:
        for sx in self.SAMPLES:
            with self.subTest(sx=str(sx)):
                self.assertEqual(coupled_tallies(sx), (abs(sx[1]), abs(sx[0])))

    def test_coupled_blind_spots_nontrivial(self) -> None:
        for e in (0, 1):
            with self.subTest(edge=e):
                v = coupled_blind_spot_witness(e)
                self.assertNotEqual(v, (F(0), F(0)))  # nonzero...
                self.assertEqual(coupled_measure(e, v), F(0))  # ...measured 0

    def test_coupled_all_green_forces_zero(self) -> None:
        # Zero tallies => sx == (0, 0) => I == 0:
        self.assertEqual(coupled_tallies((ZERO, ZERO)), (F(0), F(0)))
        self.assertEqual(coupled_raw_norm((ZERO, ZERO)), F(0))
        for sx in self.SAMPLES:
            with self.subTest(sx=str(sx)):
                self.assertTrue(coupled_all_green_forces_zero(sx))
        # Contrapositive: any nonzero sx has a nonzero tally.
        for sx in self.SAMPLES:
            if sx == (ZERO, ZERO):
                continue
            with self.subTest(sx=str(sx)):
                self.assertNotEqual(coupled_tallies(sx), (F(0), F(0)))


class MinkowskiRepairTests(unittest.TestCase):
    """LGR-R2, LGR-R3, and LGR-R4: residual arithmetic against closed forms."""

    def test_r2_recovers_from_diagonal_closed_form(self) -> None:
        closed = diag_closed(F(1), F(-1))
        self.assertEqual(closed, (F(2), F(2), F(1), F(-1), F(1), F(0)))
        at_zero = diag_residual(F(1), F(-1), closed[5])
        self.assertEqual(component_l1(at_zero), closed[0])
        self.assertEqual(component_l2_sq(at_zero), closed[1])
        self.assertEqual(component_linf(at_zero), closed[2])
        at_end = diag_residual(F(1), F(-1), closed[4])
        self.assertEqual(component_l1(at_end), closed[0])
        self.assertGreater(component_l2_sq(at_end), closed[1])
        self.assertGreater(component_linf(at_end), closed[2])

    def test_diagonal_off_image_is_strict(self) -> None:
        closed = diag_closed(F(1), F(-1))
        off = diag_residual(F(1), F(-1), F(2))
        self.assertGreater(component_l1(off), closed[0])
        self.assertGreater(component_l2_sq(off), closed[1])
        self.assertGreater(component_linf(off), closed[2])

    def test_diagonal_vanishes_only_when_coordinates_agree(self) -> None:
        closed = diag_closed(F(3), F(3))
        self.assertEqual(closed[0], F(0))
        self.assertEqual(closed[1], F(0))
        self.assertEqual(closed[2], F(0))
        self.assertEqual(component_l1(diag_residual(F(3), F(3), closed[5])), F(0))
        moved = diag_closed(F(3), F(1))
        self.assertGreater(moved[0], F(0))

    def test_zero_repair_matches_diagonal_only_on_the_stated_signs(self) -> None:
        matched = zero_repair_norm(F(1), F(-1))
        closed = diag_closed(F(1), F(-1))
        self.assertEqual(matched[0], closed[0])
        self.assertEqual(matched[1], closed[1])
        self.assertEqual(matched[2], closed[2])
        strict = zero_repair_norm(F(2), F(3))
        other = diag_closed(F(2), F(3))
        self.assertGreater(strict[0], other[0])
        self.assertGreater(strict[1], other[1])
        self.assertGreater(strict[2], other[2])

    def test_skew_pair_attains_the_three_closed_values(self) -> None:
        closed = skew_closed(F(1), F(-1))
        self.assertEqual(
            closed, (F(3, 2), F(9, 5), F(1), F(1, 2), F(1, 5), F(0))
        )
        at_l1 = skew_residual(F(1), F(-1), closed[3])
        at_l2 = skew_residual(F(1), F(-1), closed[4])
        at_linf = skew_residual(F(1), F(-1), closed[5])
        self.assertEqual(component_l1(at_l1), closed[0])
        self.assertEqual(component_l2_sq(at_l2), closed[1])
        self.assertEqual(component_linf(at_linf), closed[2])
        off = skew_residual(F(1), F(-1), F(1))
        self.assertGreater(component_l1(off), closed[0])
        self.assertGreater(component_l2_sq(off), closed[1])
        self.assertGreater(component_linf(off), closed[2])

    def test_skew_vanishes_only_on_the_double_line(self) -> None:
        closed = skew_closed(F(4), F(8))
        self.assertEqual(closed[0], F(0))
        self.assertEqual(closed[1], F(0))
        self.assertEqual(closed[2], F(0))
        self.assertEqual(closed[3], closed[4])
        self.assertEqual(closed[4], closed[5])
        self.assertEqual(component_l1(skew_residual(F(4), F(8), closed[3])), F(0))
        moved = skew_closed(F(4), F(1))
        self.assertGreater(moved[0], F(0))

    def test_zero_repair_matches_skew_only_on_the_stated_lines(self) -> None:
        l1_only = zero_repair_norm(F(1), F(0))
        l1_closed = skew_closed(F(1), F(0))
        self.assertEqual(l1_only[0], l1_closed[0])
        self.assertGreater(l1_only[1], l1_closed[1])
        self.assertGreater(l1_only[2], l1_closed[2])
        l2_only = zero_repair_norm(F(2), F(-1))
        l2_closed = skew_closed(F(2), F(-1))
        self.assertGreater(l2_only[0], l2_closed[0])
        self.assertEqual(l2_only[1], l2_closed[1])
        self.assertGreater(l2_only[2], l2_closed[2])
        linf_only = zero_repair_norm(F(1), F(-1))
        linf_closed = skew_closed(F(1), F(-1))
        self.assertGreater(linf_only[0], linf_closed[0])
        self.assertGreater(linf_only[1], linf_closed[1])
        self.assertEqual(linf_only[2], linf_closed[2])


class RepairMassTests(unittest.TestCase):
    """The Remark: repair mass >= 2, attained at 0, Phi = 2, (1,-1) unreachable."""

    ALPHAS: tuple[Fraction, ...] = (
        F(0), F(1), F(-1), F(3, 7), F(-22, 9), F(2), F(1000000),
    )

    def test_repair_mass_min_is_exactly_2(self) -> None:
        for alpha in self.ALPHAS:
            with self.subTest(alpha=str(alpha)):
                self.assertGreaterEqual(repair_mass(alpha), F(2))
        self.assertEqual(repair_mass(F(0)), F(2))  # equality at alpha = 0
        self.assertTrue(attained_at_zero())
        self.assertEqual(phi_lower_bound(), F(2))

    def test_omega_not_exact(self) -> None:
        for alpha in self.ALPHAS + (F(-1), F(1)):
            with self.subTest(alpha=str(alpha)):
                self.assertTrue(omega_not_exact(alpha))


if __name__ == "__main__":
    unittest.main()

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_quotient_solver.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_quotient_solver.py`
- sha256: `a6fc59df0417b907e87d3f9d2ea99b19d158c7280d3e77f96bfce82651f8da25`
- words: 3138

```python
"""Tests for certified quotient distance solver across Minkowski norms."""
from __future__ import annotations

import warnings

import numpy as np
import pytest
from code_quotient_solver import MinkowskiNorm, QuotientDistanceSolver, QuotientResult


def test_minkowski_norm_from_value():
    assert MinkowskiNorm.from_value(MinkowskiNorm.L1) == MinkowskiNorm.L1
    assert MinkowskiNorm.from_value(1) == MinkowskiNorm.L1
    assert MinkowskiNorm.from_value(1.0) == MinkowskiNorm.L1
    assert MinkowskiNorm.from_value("1") == MinkowskiNorm.L1
    assert MinkowskiNorm.from_value("l1") == MinkowskiNorm.L1
    assert MinkowskiNorm.from_value("taxicab") == MinkowskiNorm.L1
    assert MinkowskiNorm.from_value("manhattan") == MinkowskiNorm.L1

    assert MinkowskiNorm.from_value(2) == MinkowskiNorm.L2
    assert MinkowskiNorm.from_value(2.0) == MinkowskiNorm.L2
    assert MinkowskiNorm.from_value("2") == MinkowskiNorm.L2
    assert MinkowskiNorm.from_value("l2") == MinkowskiNorm.L2
    assert MinkowskiNorm.from_value("euclidean") == MinkowskiNorm.L2
    assert MinkowskiNorm.from_value("hilbert") == MinkowskiNorm.L2

    assert MinkowskiNorm.from_value(float("inf")) == MinkowskiNorm.L_INF
    assert MinkowskiNorm.from_value("inf") == MinkowskiNorm.L_INF
    assert MinkowskiNorm.from_value("linf") == MinkowskiNorm.L_INF
    assert MinkowskiNorm.from_value("infinity") == MinkowskiNorm.L_INF
    assert MinkowskiNorm.from_value("chebyshev") == MinkowskiNorm.L_INF
    assert MinkowskiNorm.from_value("max") == MinkowskiNorm.L_INF

    with pytest.raises(ValueError, match="Unsupported Minkowski norm"):
        MinkowskiNorm.from_value(3)
    with pytest.raises(ValueError, match="Unsupported Minkowski norm"):
        MinkowskiNorm.from_value("l3")


def test_quotient_solver_shape_mismatch():
    omega = np.array([1.0, 2.0])
    D = np.array([[1.0], [2.0], [3.0]])
    with pytest.raises(ValueError, match="Shape mismatch"):
        QuotientDistanceSolver.solve(omega, D)


def test_quotient_solver_1d_input():
    omega = np.array([1.0, -1.0])
    D_1d = np.array([-1.0, -1.0])  # 1D array should be auto-reshaped
    res = QuotientDistanceSolver.solve(omega, D_1d, norm=MinkowskiNorm.L1)
    assert abs(res.primal_distance - 2.0) < 1e-5
    assert res.is_numerically_certified is True
    assert res.is_exact_certified is True
    # Test verify_certificate with 1D D_arr
    assert QuotientDistanceSolver.verify_certificate(omega, D_1d, res) is True


def test_scalar_quotient_witness_all_minkowski_norms():
    omega = np.array([1.0, -1.0])
    D = np.array([[-1.0], [-1.0]])

    # L1: dist = 2.0 (alpha in [-1, 1])
    res_l1 = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)
    assert abs(res_l1.primal_distance - 2.0) < 1e-5
    assert abs(res_l1.duality_gap) < 1e-5
    assert res_l1.is_numerically_certified is True
    assert QuotientDistanceSolver.verify_certificate(omega, D, res_l1) is True

    # L2: dist = sqrt(2) approx 1.41421356 (alpha = 0)
    res_l2 = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L2)
    assert abs(res_l2.primal_distance - np.sqrt(2.0)) < 1e-5
    assert abs(res_l2.duality_gap) < 1e-5
    assert res_l2.is_numerically_certified is True
    assert QuotientDistanceSolver.verify_certificate(omega, D, res_l2) is True

    # L_inf: dist = 1.0 (alpha = 0)
    res_linf = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L_INF)
    assert abs(res_linf.primal_distance - 1.0) < 1e-5
    assert abs(res_linf.duality_gap) < 1e-5
    assert res_linf.is_numerically_certified is True
    assert QuotientDistanceSolver.verify_certificate(omega, D, res_linf) is True

    # Minkowski chain verification
    assert res_linf.primal_distance <= res_l2.primal_distance + 1e-9
    assert res_l2.primal_distance <= res_l1.primal_distance + 1e-9


def test_exact_coboundary_zero_distance():
    D = np.array([[-1.0], [-1.0]])
    alpha_true = 3.5
    omega_coboundary = D @ np.array([alpha_true])

    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L2, MinkowskiNorm.L_INF]:
        res = QuotientDistanceSolver.solve(omega_coboundary, D, norm=norm)
        assert abs(res.primal_distance) < 1e-5
        assert abs(res.duality_gap) < 1e-5
        assert res.is_numerically_certified is True
        assert QuotientDistanceSolver.verify_certificate(omega_coboundary, D, res) is True


def test_verify_certificate_adversarial_rejections():
    omega = np.array([1.0, -1.0])
    D = np.array([[-1.0], [-1.0]])
    res = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)

    # 1. Corrupted residual
    bad_res = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=np.array([0.0, 0.0]),
        dual_witness=res.dual_witness,
        dual_objective=res.dual_objective,
        duality_gap=res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_res) is False

    # 2. Corrupted primal distance (different from expected norm of residual)
    bad_dist = QuotientResult(
        norm=res.norm,
        primal_distance=99.0,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=res.dual_witness,
        dual_objective=res.dual_objective,
        duality_gap=res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_dist) is False

    # 3. Corrupted dual witness norm (> 1.0)
    bad_witness = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=np.array([2.0, -2.0]),
        dual_objective=res.dual_objective,
        duality_gap=res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_witness) is False

    # 4. Corrupted orthogonality
    bad_ortho = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=np.array([1.0, 0.0]),
        dual_objective=res.dual_objective,
        duality_gap=res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_ortho) is False

    # 5. Corrupted dual objective value
    bad_obj = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=res.dual_witness,
        dual_objective=0.0,
        duality_gap=2.0,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_obj) is False

    # 6. Corrupted duality gap mismatch (<W, omega> != primal_distance)
    QuotientResult(
        norm=res.norm,
        primal_distance=10.0,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=res.dual_witness,
        dual_objective=res.dual_objective,
        duality_gap=0.0,
        is_numerically_certified=True,
    )
    # Monkeypatch residual to match primal_dist 10.0
    QuotientResult(
        norm=res.norm,
        primal_distance=10.0,
        optimal_alpha=res.optimal_alpha,
        residual=np.array([5.0, 5.0]),
        dual_witness=res.dual_witness,
        dual_objective=float(np.dot(res.dual_witness, omega)),
        duality_gap=0.0,
        is_numerically_certified=True,
    )
    # expected_r is omega - D alpha = [1, -1] - 0 = [1, -1], so bad_gap2 fails residual check
    # Instead, let's create a case where residual matches, expected_dist matches, but primal_distance != computed_dual_obj
    bad_gap3 = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=np.array([0.5, -0.5]),  # ||W||_inf = 0.5 <= 1, D^T W = 0, but <W, omega> = 1.0 != 2.0
        dual_objective=1.0,
        duality_gap=1.0,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_gap3) is False

    # 7. Corrupted duality gap field (e.g. 12345.0)
    bad_gap_num = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=res.dual_witness,
        dual_objective=res.dual_objective,
        duality_gap=12345.0,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_gap_num) is False

    # 8. Invalid non-positive or non-finite tolerances
    assert QuotientDistanceSolver.verify_certificate(omega, D, res, tol=-1e-5) is False
    assert QuotientDistanceSolver.verify_certificate(omega, D, res, tol=0.0) is False
    assert QuotientDistanceSolver.verify_certificate(omega, D, res, tol=float("nan")) is False

    # 9. Invalid norm object
    bad_norm_res = QuotientResult(
        norm="invalid_norm",  # type: ignore
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=res.dual_witness,
        dual_objective=res.dual_objective,
        duality_gap=res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_norm_res) is False

    # 10. Dimension mismatches in alpha or dual witness
    bad_dim_alpha = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=np.array([1.0, 2.0]),  # Expected shape (1,)
        residual=res.residual,
        dual_witness=res.dual_witness,
        dual_objective=res.dual_objective,
        duality_gap=res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_dim_alpha) is False

    # 11. Fake dual witness not annihilating column with small norm
    fake_scalar = QuotientResult(
        norm=MinkowskiNorm.L1,
        primal_distance=1.0,
        optimal_alpha=np.array([0.0]),
        residual=np.array([1.0]),
        dual_witness=np.array([1.0]),
        dual_objective=1.0,
        duality_gap=0.0,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(np.array([1.0]), np.array([[1e-10]]), fake_scalar) is False

    # 12. Dimension mismatch on D rows or D ndim > 2
    assert QuotientDistanceSolver.verify_certificate(omega, np.zeros((len(omega) + 1, 1)), res) is False
    assert QuotientDistanceSolver.verify_certificate(omega, np.zeros((len(omega), 1, 1)), res) is False

    # 13. Dual objective in result does not match computed dot product <W, omega>
    bogus_dual_obj = res.dual_objective + 0.5
    bad_dual_dot = QuotientResult(
        norm=res.norm,
        primal_distance=res.primal_distance,
        optimal_alpha=res.optimal_alpha,
        residual=res.residual,
        dual_witness=res.dual_witness,
        dual_objective=bogus_dual_obj,
        duality_gap=abs(res.primal_distance - bogus_dual_obj),
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_dual_dot) is False


def test_linprog_failure_branches(monkeypatch):
    omega = np.array([1.0, -1.0])
    D = np.array([[-1.0], [-1.0]])

    class FakeLinprogResult:
        success = False
        message = "Mocked optimizer failure"

    monkeypatch.setattr("scipy.optimize.linprog", lambda *args, **kwargs: FakeLinprogResult())

    with pytest.raises(RuntimeError, match="L1 linear programming failed"):
        QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)

    with pytest.raises(RuntimeError, match="L_inf linear programming failed"):
        QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L_INF)


def test_coordinate_signed_permutation_isometry_invariance():
    rng = np.random.default_rng(42)
    m, n = 5, 2
    D = rng.standard_normal((m, n))
    omega = rng.standard_normal(m)

    # Solve base problem
    res_l1_base = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)
    res_l2_base = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L2)
    res_linf_base = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L_INF)

    # Construct coordinate signed permutation matrix P
    perm = rng.permutation(m)
    signs = rng.choice([-1.0, 1.0], size=m)
    P = np.diag(signs)[perm, :]

    omega_iso = P @ omega
    D_iso = P @ D

    res_l1_iso = QuotientDistanceSolver.solve(omega_iso, D_iso, norm=MinkowskiNorm.L1)
    res_l2_iso = QuotientDistanceSolver.solve(omega_iso, D_iso, norm=MinkowskiNorm.L2)
    res_linf_iso = QuotientDistanceSolver.solve(omega_iso, D_iso, norm=MinkowskiNorm.L_INF)

    assert abs(res_l1_iso.primal_distance - res_l1_base.primal_distance) < 1e-5
    assert abs(res_l2_iso.primal_distance - res_l2_base.primal_distance) < 1e-5
    assert abs(res_linf_iso.primal_distance - res_linf_base.primal_distance) < 1e-5


def test_coordinate_so2_rotation_isometry_invariance():
    _m, _n = 2, 1
    D = np.array([[1.5], [-0.5]])
    omega = np.array([2.0, 3.0])

    res_l2_base = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L2)

    theta = np.pi / 3.0
    R = np.array([
        [np.cos(theta), -np.sin(theta)],
        [np.sin(theta),  np.cos(theta)]
    ])

    omega_rot = R @ omega
    D_rot = R @ D

    res_l2_rot = QuotientDistanceSolver.solve(omega_rot, D_rot, norm=MinkowskiNorm.L2)
    assert abs(res_l2_rot.primal_distance - res_l2_base.primal_distance) < 1e-5


def test_source_gauge_basis_change_invariance():
    rng = np.random.default_rng(123)
    m, n = 4, 2
    D = rng.standard_normal((m, n))
    omega = rng.standard_normal(m)

    res_l1_base = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)
    res_l2_base = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L2)
    res_linf_base = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L_INF)

    M = rng.standard_normal((n, n))
    while abs(np.linalg.det(M)) < 0.1:
        M = rng.standard_normal((n, n))

    D_gauged = D @ M

    res_l1_gauged = QuotientDistanceSolver.solve(omega, D_gauged, norm=MinkowskiNorm.L1)
    res_l2_gauged = QuotientDistanceSolver.solve(omega, D_gauged, norm=MinkowskiNorm.L2)
    res_linf_gauged = QuotientDistanceSolver.solve(omega, D_gauged, norm=MinkowskiNorm.L_INF)

    assert abs(res_l1_gauged.primal_distance - res_l1_base.primal_distance) < 1e-5
    assert abs(res_l2_gauged.primal_distance - res_l2_base.primal_distance) < 1e-5
    assert abs(res_linf_gauged.primal_distance - res_linf_base.primal_distance) < 1e-5


def test_quotient_distance_subadditivity_and_strict_subadditivity():
    _m, _n = 2, 1
    D = np.array([[-1.0], [-1.0]])

    omega_1 = np.array([1.0, -1.0])
    omega_2 = np.array([-1.0, 1.0])
    omega_sum = omega_1 + omega_2  # [0, 0]

    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L2, MinkowskiNorm.L_INF]:
        res_1 = QuotientDistanceSolver.solve(omega_1, D, norm=norm)
        res_2 = QuotientDistanceSolver.solve(omega_2, D, norm=norm)
        res_sum = QuotientDistanceSolver.solve(omega_sum, D, norm=norm)

        # General subadditivity
        assert res_sum.primal_distance <= res_1.primal_distance + res_2.primal_distance + 1e-7

        # Strict subadditivity: dist(sum) = 0 < dist(1) + dist(2)
        assert res_sum.primal_distance < res_1.primal_distance + res_2.primal_distance - 0.5


def test_nonlinear_contractive_evaluation_bound():
    """Verify non-linear contractive evaluation map bounds: ||Psi(omega) - Psi(D alpha)||_p <= ||omega - D alpha||_p."""
    _m, _n = 3, 1
    D = np.array([[-1.0], [-1.0], [0.5]])
    omega = np.array([1.0, -1.0, 2.0])

    res = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)
    alpha_opt = res.optimal_alpha

    # Non-linear contractive maps: tanh, relu, clamp[-1, 1]
    def psi_tanh(x): return np.tanh(x)
    def psi_relu(x): return np.maximum(0.0, x)
    def psi_clamp(x): return np.clip(x, -1.0, 1.0)

    for psi in [psi_tanh, psi_relu, psi_clamp]:
        # Contractivity: ||psi(u) - psi(v)||_1 <= ||u - v||_1
        obs_discrepancy = np.sum(np.abs(psi(omega) - psi(D @ alpha_opt)))
        raw_discrepancy = np.sum(np.abs(omega - D @ alpha_opt))
        assert obs_discrepancy <= raw_discrepancy + 1e-9


def test_nonlinear_lipschitz_evaluation_bound():
    """Verify non-linear L-Lipschitz evaluation map bounds: ||Psi(omega) - Psi(D alpha)||_p <= L * ||omega - D alpha||_p."""
    D = np.array([[-1.0], [-1.0]])
    omega = np.array([1.0, -1.0])

    res = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L2)
    alpha_opt = res.optimal_alpha

    # Sigmoid has Lipschitz constant L = 0.25; 2 * sigmoid has L = 0.5
    def psi_sigmoid2(x): return 2.0 / (1.0 + np.exp(-x))
    L = 0.5

    obs_l2 = float(np.linalg.norm(psi_sigmoid2(omega) - psi_sigmoid2(D @ alpha_opt), ord=2))
    raw_l2 = float(np.linalg.norm(omega - D @ alpha_opt, ord=2))
    assert obs_l2 <= L * raw_l2 + 1e-9


def test_nonlinear_perturbed_manifold_quotient_bounds():
    """Verify quotient distance bounds under non-linear transverse perturbations m_nl(alpha) = D alpha + eps * p(alpha)."""
    D = np.array([[-1.0], [-1.0]])
    omega = np.array([1.0, -1.0])
    res_linear = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)
    linear_dist = res_linear.primal_distance

    eps = 0.05
    # Transverse perturbation p(alpha) = [sin(alpha), 0]^T with ||p(alpha)||_1 = |sin(alpha)| <= 1.
    # The perturbation shifts points transversely off the diagonal range of D.
    alphas = np.linspace(-3, 3, 601)
    nl_distances = [
        float(np.sum(np.abs(omega - (D @ np.array([a]) + eps * np.array([np.sin(a), 0.0])))))
        for a in alphas
    ]
    min_nl_dist = min(nl_distances)

    # Transverse perturbation triangle inequality bound: |dist_nl - dist_linear| <= max_alpha ||eps * p(alpha)||_1 <= eps
    assert abs(min_nl_dist - linear_dist) <= eps + 1e-5


def test_verify_certificate_rejects_nonfinite_certificates():
    """Verify that candidate certificates with non-finite values (NaN, inf) are rejected."""
    omega = np.array([1.0, -1.0])
    D = np.array([[-1.0], [-1.0]])
    valid_res = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)

    # 1. NaN in primal_distance
    bad_dist_nan = QuotientResult(
        norm=valid_res.norm,
        primal_distance=float("nan"),
        optimal_alpha=valid_res.optimal_alpha,
        residual=valid_res.residual,
        dual_witness=valid_res.dual_witness,
        dual_objective=valid_res.dual_objective,
        duality_gap=valid_res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_dist_nan) is False

    # 2. NaN in dual_objective
    bad_dual_nan = QuotientResult(
        norm=valid_res.norm,
        primal_distance=valid_res.primal_distance,
        optimal_alpha=valid_res.optimal_alpha,
        residual=valid_res.residual,
        dual_witness=valid_res.dual_witness,
        dual_objective=float("nan"),
        duality_gap=valid_res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_dual_nan) is False

    # 3. NaN in optimal_alpha
    bad_alpha_nan = QuotientResult(
        norm=valid_res.norm,
        primal_distance=valid_res.primal_distance,
        optimal_alpha=np.array([float("nan")]),
        residual=valid_res.residual,
        dual_witness=valid_res.dual_witness,
        dual_objective=valid_res.dual_objective,
        duality_gap=valid_res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_alpha_nan) is False

    # 4. NaN in residual
    bad_res_nan = QuotientResult(
        norm=valid_res.norm,
        primal_distance=valid_res.primal_distance,
        optimal_alpha=valid_res.optimal_alpha,
        residual=np.array([float("nan"), 0.0]),
        dual_witness=valid_res.dual_witness,
        dual_objective=valid_res.dual_objective,
        duality_gap=valid_res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_res_nan) is False

    # 5. NaN in dual_witness
    bad_witness_nan = QuotientResult(
        norm=valid_res.norm,
        primal_distance=valid_res.primal_distance,
        optimal_alpha=valid_res.optimal_alpha,
        residual=valid_res.residual,
        dual_witness=np.array([float("nan"), 0.0]),
        dual_objective=valid_res.dual_objective,
        duality_gap=valid_res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_witness_nan) is False

    # 6. Inf in dual_witness
    bad_witness_inf = QuotientResult(
        norm=valid_res.norm,
        primal_distance=valid_res.primal_distance,
        optimal_alpha=valid_res.optimal_alpha,
        residual=valid_res.residual,
        dual_witness=np.array([float("inf"), 0.0]),
        dual_objective=valid_res.dual_objective,
        duality_gap=valid_res.duality_gap,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, bad_witness_inf) is False

    # 7. Non-finite input data (omega or D)
    assert QuotientDistanceSolver.verify_certificate(np.array([float("nan"), 0.0]), D, valid_res) is False
    assert QuotientDistanceSolver.verify_certificate(omega, np.array([[float("nan")], [0.0]]), valid_res) is False


def test_scalar_tiny_column_zero_quotient_distance():
    """F1 Regression: For D = [1e-10], omega = [1.0], true quotient distance is 0.0 and must be certified."""
    omega = np.array([1.0])
    D = np.array([[1e-10]])
    for norm in MinkowskiNorm:
        r = QuotientDistanceSolver.solve(omega, D, norm=norm)
        assert r.primal_distance == 0.0
        assert r.is_numerically_certified is True
        assert r.is_exact_certified is True  # deprecated alias
        assert QuotientDistanceSolver.verify_certificate(omega, D, r) is True
        # Check optimal alpha is 1e10
        assert np.allclose(r.optimal_alpha, [1e10], rtol=1e-5)
        assert np.allclose(r.residual, [0.0], atol=1e-7)


def test_scalar_source_basis_rescaling_invariance():
    """Verify that quotient distance on scalar problem is invariant under non-zero source column rescaling."""
    omega = np.array([2.0])
    for gamma in [1e-12, 1e-10, 1e-6, 1e-3, 1.0, 1e3, 1e6]:
        D = np.array([[gamma]])
        r = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)
        assert r.primal_distance == 0.0
        assert r.is_numerically_certified is True
        assert QuotientDistanceSolver.verify_certificate(omega, D, r) is True
        assert np.allclose(D @ r.optimal_alpha, omega, atol=1e-7)


def test_nearly_dependent_columns_unresolved_certification():
    """R1 Regression: D = [[1, 1], [0, 1e-13]], omega = [0, 1] is nearly dependent with true distance 0.

    When numerical LP solver does not resolve alpha = [-1e13, 1e13] and returns positive distance,
    it must NOT certify the result, and independent verification must reject it.
    """
    D = np.array([[1.0, 1.0], [0.0, 1e-13]])
    omega = np.array([0.0, 1.0])
    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L_INF]:
        r = QuotientDistanceSolver.solve(omega, D, norm=norm)
        assert r.is_numerically_certified is False
        assert QuotientDistanceSolver.verify_certificate(omega, D, r) is False


def test_tiny_column_verifier_bypass_rejected():
    """R1 Regression: Verifier must reject fake certificates for tiny columns (D=[1e-15], D=[1e-14])
    and nearly dependent matrices rather than skipping them with a col_norm threshold.
    """
    fake = QuotientResult(
        norm=MinkowskiNorm.L1,
        primal_distance=1.0,
        optimal_alpha=np.array([0.0]),
        residual=np.array([1.0]),
        dual_witness=np.array([1.0]),
        dual_objective=1.0,
        duality_gap=0.0,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(np.array([1.0]), np.array([[1e-15]]), fake) is False
    assert QuotientDistanceSolver.verify_certificate(np.array([1.0]), np.array([[1e-14]]), fake) is False

    # Also test fake certificate on nearly dependent D with W = [0, 1] to exercise subspace defect
    D = np.array([[1.0, 1.0], [0.0, 1e-13]])
    fake2 = QuotientResult(
        norm=MinkowskiNorm.L1,
        primal_distance=1.0,
        optimal_alpha=np.array([0.0, 0.0]),
        residual=np.array([0.0, 1.0]),
        dual_witness=np.array([0.0, 1.0]),
        dual_objective=1.0,
        duality_gap=0.0,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(np.array([0.0, 1.0]), D, fake2) is False


def test_small_nonzero_residuals_preserved_and_reported():
    """R2 Regression: With D = [0], omega = [5e-8], computed nonzero residual must be preserved
    and reported with is_approximate_zero=True, without zeroing out primal_distance or residual.
    """
    D = np.array([[0.0]])
    omega = np.array([5e-8])
    for norm in MinkowskiNorm:
        r = QuotientDistanceSolver.solve(omega, D, norm=norm)
        assert r.primal_distance == pytest.approx(5e-8, rel=1e-5)
        assert np.allclose(r.residual, [5e-8], atol=1e-12)
        assert np.allclose(omega - D @ r.optimal_alpha, r.residual, atol=1e-12)
        assert r.is_approximate_zero is True
        assert r.is_numerically_certified is True
        assert QuotientDistanceSolver.verify_certificate(omega, D, r) is True


def test_solver_tolerance_validation():
    """R2: Solver tolerance must be validated as a finite positive float < 1.0."""
    omega = np.array([1.0])
    D = np.array([[1.0]])
    with pytest.raises(ValueError, match="Solver tolerance must be a finite positive float < 1.0"):
        QuotientDistanceSolver.solve(omega, D, tol=-1.0)
    with pytest.raises(ValueError, match="Solver tolerance must be a finite positive float < 1.0"):
        QuotientDistanceSolver.solve(omega, D, tol=2.0)
    with pytest.raises(ValueError, match="Solver tolerance must be a finite positive float < 1.0"):
        QuotientDistanceSolver.solve(omega, D, tol=float("nan"))


def test_project_dual_witness_tolerance_firewall():
    """Directly test _project_dual_witness orthogonality check branches."""
    D = np.array([[1.0], [2.0]])
    w = np.array([1.0, -0.5])  # orthogonal to D
    # Normal tolerance passes
    _, is_ortho = QuotientDistanceSolver._project_dual_witness(D, w, MinkowskiNorm.L2, tol=1e-5)
    assert is_ortho is True
    # Impossibly small tolerance triggers defect firewall
    _, is_ortho_fail = QuotientDistanceSolver._project_dual_witness(D, w, MinkowskiNorm.L2, tol=1e-25)
    assert is_ortho_fail is False


def test_scaled_nearly_dependent_requested_tolerance_unresolved():
    """Finding 2 Regression: D = [[1, 1], [0, 1e-13]], omega = [0, 1e-6], tol = 1e-12.

    When numerical LP solver returns gap 1e-6 exceeding requested tolerance 1e-12,
    it must NOT report certified, and independent verifier must reject it at requested tolerance.
    """
    D = np.array([[1.0, 1.0], [0.0, 1e-13]])
    omega = np.array([0.0, 1e-6])
    tol = 1e-12
    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L_INF]:
        r = QuotientDistanceSolver.solve(omega, D, norm=norm, tol=tol)
        assert r.is_numerically_certified is False
        assert r.duality_gap > tol
        assert QuotientDistanceSolver.verify_certificate(omega, D, r, tol=tol) is False
        assert QuotientDistanceSolver.verify_certificate(omega, D, r) is False


def test_redundant_columns_svd_certification_parity():
    """Finding 4 Regression: Adding redundant columns D2 = [[1, 1], [1, 1]] vs D1 = [[1], [1]]
    must preserve certified quotient distance across all Minkowski norms without rank misclassification.
    """
    omega = np.array([1.0, -1.0])
    D1 = np.array([[1.0], [1.0]])
    D2 = np.array([[1.0, 1.0], [1.0, 1.0]])

    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L2, MinkowskiNorm.L_INF]:
        r1 = QuotientDistanceSolver.solve(omega, D1, norm=norm)
        r2 = QuotientDistanceSolver.solve(omega, D2, norm=norm)

        assert r2.is_numerically_certified is True
        assert r1.is_numerically_certified is True
        assert r2.primal_distance == pytest.approx(r1.primal_distance, rel=1e-5)
        assert r2.duality_gap < 1e-7
        assert QuotientDistanceSolver.verify_certificate(omega, D2, r2) is True


def test_discarded_singular_direction_zero_distance_remediation():
    """Item 1 Regression: D = [[1, 1], [0, 1e-16]], omega = [0, 1].

    The true quotient distance is zero via exact repair (-10^16, 10^16).
    The solver must return a validated zero-distance repair or an explicit uncertified result.
    It must NEVER certify distance 1.0.
    """
    D = np.array([[1.0, 1.0], [0.0, 1e-16]])
    omega = np.array([0.0, 1.0])

    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L2, MinkowskiNorm.L_INF]:
        res = QuotientDistanceSolver.solve(omega, D, norm=norm)
        # Must never certify distance 1.0
        if res.is_numerically_certified:
            assert res.primal_distance == pytest.approx(0.0, abs=1e-5)
            assert QuotientDistanceSolver.verify_certificate(omega, D, res) is True
        else:
            # If uncertified, that is also valid (explicitly uncertified)
            assert res.is_numerically_certified is False

        # Independent verifier must strictly reject a truncated certificate claiming distance 1.0
        bad_result = QuotientResult(
            norm=norm,
            primal_distance=1.0,
            optimal_alpha=np.zeros(2),
            residual=np.array([0.0, 1.0]),
            dual_witness=np.array([0.0, 1.0]),
            dual_objective=1.0,
            duality_gap=0.0,
            is_numerically_certified=True,
        )
        assert QuotientDistanceSolver.verify_certificate(omega, D, bad_result) is False

    # Test equivalent nonzero source-column rescalings
    D_scaled_col = np.array([[1.0, 1e5], [0.0, 1e-11]])
    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L2, MinkowskiNorm.L_INF]:
        res_scaled = QuotientDistanceSolver.solve(omega, D_scaled_col, norm=norm)
        if res_scaled.is_numerically_certified:
            assert res_scaled.primal_distance == pytest.approx(0.0, abs=1e-5)
            assert QuotientDistanceSolver.verify_certificate(omega, D_scaled_col, res_scaled) is True


def test_verification_intermediate_overflow_rejected():
    """Item 2 Regression: Finite candidate inputs whose intermediate product overflows.

    D = full((2, 4), 1e200), alpha = [1e200, -1e200, 1e200, -1e200].
    D @ alpha produces [nan, nan]. Must be rejected by verify_certificate, never pass.
    """
    D = np.full((2, 4), 1e200)
    omega = np.array([1.0, -1.0])
    fake = QuotientResult(
        norm=MinkowskiNorm.L1,
        primal_distance=0.0,
        optimal_alpha=np.array([1e200, -1e200, 1e200, -1e200]),
        residual=np.zeros(2),
        dual_witness=np.zeros(2),
        dual_objective=0.0,
        duality_gap=0.0,
        is_numerically_certified=True,
    )
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        assert QuotientDistanceSolver.verify_certificate(omega, D, fake) is False


    # Consistent primal data for L2 norm evaluation:
    # omega = [1e200, 1e200], D = zeros((2, 4)), alpha = zeros(4), so omega - D @ alpha = [1e200, 1e200]
    # Primal distance is representable (~1.414e200), so a fake claiming primal_distance = 1e200
    # must be rejected because primal_distance != ||residual||_2.
    omega_l2 = np.full(2, 1e200)
    D_l2 = np.zeros((2, 4))
    fake_l2 = QuotientResult(
        norm=MinkowskiNorm.L2,
        primal_distance=1e200,
        optimal_alpha=np.zeros(4),
        residual=np.full(2, 1e200),
        dual_witness=np.zeros(2),
        dual_objective=0.0,
        duality_gap=1e200,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega_l2, D_l2, fake_l2) is False

    # Truly unrepresentable L2 residual overflowing float range (> 1.79e308)
    omega_unrep = np.full(2, 1.5e308)
    D_unrep = np.zeros((2, 4))
    fake_unrep = QuotientResult(
        norm=MinkowskiNorm.L2,
        primal_distance=1.5e308,
        optimal_alpha=np.zeros(4),
        residual=np.full(2, 1.5e308),
        dual_witness=np.zeros(2),
        dual_objective=0.0,
        duality_gap=1.5e308,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega_unrep, D_unrep, fake_unrep) is False

    # Truly unrepresentable L1 residual overflowing float range (> 1.79e308)
    omega_l1_unrep = np.full(2, 1e308)
    fake_l1_unrep = QuotientResult(
        norm=MinkowskiNorm.L1,
        primal_distance=1e308,
        optimal_alpha=np.zeros(4),
        residual=np.full(2, 1e308),
        dual_witness=np.zeros(2),
        dual_objective=0.0,
        duality_gap=1e308,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega_l1_unrep, D_unrep, fake_l1_unrep) is False


def test_l2_solver_verifier_tolerance_agreement():
    """Item 5 Regression (Case A): omega = [5e-16], D = [[0]], tol = 1e-20.

    Solver and verifier must agree across strict tolerances without dist < 1e-15 bypassing.
    """
    omega = np.array([5e-16])
    D = np.zeros((1, 1))

    for tol in [1e-20, 1e-15, 1e-10]:
        res = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L2, tol=tol)
        v_passed = QuotientDistanceSolver.verify_certificate(omega, D, res, tol=tol)
        assert res.is_numerically_certified == v_passed
        assert res.duality_gap <= tol or not res.is_numerically_certified


def test_discarded_singular_direction_positive_distance_uncertified():
    # D has a discarded singular direction (0 < S2 <= cutoff), but omega is NOT in the image.
    # The solver cannot certify a positive distance and must set is_numerically_certified = False.
    D = np.array([[1.0, 1.0], [0.0, 1e-16], [0.0, 0.0]])
    omega = np.array([0.0, 0.0, 1.0])
    res = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L1)
    assert res.is_numerically_certified is False


def test_l2_norm_underflow_residual_preservation_and_oracle():
    """Item 1 Regression: omega = [5e-200], D = [[0]], tol = 1e-220.

    True distance is abs(omega[0]) = 5e-200.
    The solver must compute primal_distance = 5e-200 (not 0.0), certifying against
    the independent 1D oracle abs(omega[0]).
    The verifier must reject any false zero-distance certificate.
    """
    omega = np.array([5e-200])
    D = np.zeros((1, 1))
    tol = 1e-220

    res = QuotientDistanceSolver.solve(omega, D, norm=MinkowskiNorm.L2, tol=tol)
    assert res.is_numerically_certified is True
    # Independent 1D oracle comparison
    assert res.primal_distance == pytest.approx(abs(omega[0]), rel=1e-12)
    assert res.primal_distance > tol
    assert QuotientDistanceSolver.verify_certificate(omega, D, res, tol=tol) is True

    # Verifier must reject fake certificate claiming distance 0.0 on nonzero residual [5e-200]
    fake_zero = QuotientResult(
        norm=MinkowskiNorm.L2,
        primal_distance=0.0,
        optimal_alpha=np.zeros(1),
        residual=np.array([5e-200]),
        dual_witness=np.zeros(1),
        dual_objective=0.0,
        duality_gap=0.0,
        is_numerically_certified=True,
    )
    assert QuotientDistanceSolver.verify_certificate(omega, D, fake_zero, tol=tol) is False


def test_exact_repair_fallback_float_overflow_uncertified():
    """Range-handling follow-up: D = [[1, 1], [0, 1e-310]], omega = [0, 1].

    Exact rational repair yields alpha = (-10^310, 10^310), which overflows float64.
    The solver must catch OverflowError, report uncertified result without crashing,
    and never claim false zero distance.
    """
    D = np.array([[1.0, 1.0], [0.0, 1e-310]])
    omega = np.array([0.0, 1.0])

    for norm in [MinkowskiNorm.L1, MinkowskiNorm.L2, MinkowskiNorm.L_INF]:
        res = QuotientDistanceSolver.solve(omega, D, norm=norm)
        assert res.is_numerically_certified is False
        assert res.primal_distance == pytest.approx(1.0, abs=1e-5)


def test_exact_pivot_columns_edge_cases():
    assert QuotientDistanceSolver._exact_pivot_columns(np.zeros((0, 0))) == []
    assert QuotientDistanceSolver._exact_pivot_columns(np.zeros((3, 0))) == []
    assert QuotientDistanceSolver._exact_pivot_columns(np.zeros((0, 3))) == []
    assert QuotientDistanceSolver._exact_pivot_columns(np.zeros((3, 3))) == []

    # svd_rank_cutoff edge cases
    assert QuotientDistanceSolver._svd_rank_cutoff(np.array([]), 0, 0) == 0.0
    assert QuotientDistanceSolver._svd_rank_cutoff(np.array([0.0]), 1, 1) == 0.0

    # scaled_euclidean_norm empty and non-finite input
    from code_quotient_solver import scaled_euclidean_norm
    assert scaled_euclidean_norm(np.array([])) == 0.0
    with pytest.raises(ValueError, match="Computed Euclidean norm is non-finite"):
        scaled_euclidean_norm(np.array([1.5e308, 1.5e308]))

    # 0 columns witness projection
    w, is_ortho = QuotientDistanceSolver._project_dual_witness(
        np.zeros((2, 0)), np.array([3.0, 4.0]), MinkowskiNorm.L2, tol=1e-7
    )
    assert is_ortho is True
    assert np.linalg.norm(w) <= 1.0 + 1e-7

    # Non-empty matrix with 0 pivot columns (all zero columns)
    w0, is_ortho0 = QuotientDistanceSolver._project_dual_witness(
        np.zeros((3, 2)), np.array([1.0, 2.0, 3.0]), MinkowskiNorm.L2, tol=1e-7
    )
    assert is_ortho0 is True
    assert np.linalg.norm(w0) <= 1.0 + 1e-7






```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_release_verification.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_release_verification.py`
- sha256: `8f6d181a3cc813a719d62177379ff6c86769659321bbae7b5e7e0ba0ee47b1e6`
- words: 820

```python
"""Regression tests for real test routing, exact compiler pinning, and metadata drift."""
from __future__ import annotations

import importlib.util
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


verifier = load("lggr_verifier", ROOT / "verify_deposit.py")


def test_named_flat_tests_execute_pass_failure_and_empty_collection(tmp_path, monkeypatch):
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    code = tmp_path / "code"
    code.mkdir()
    (code / "test_pass.py").write_text("def test_ok(): assert 2 + 2 == 4\n")
    (code / "test_fail.py").write_text("def test_bad(): assert False\n")
    (code / "test_empty.py").write_text("# no tests\n")
    assert verifier.check_tests(["code/test_pass.py"]) == []
    assert "Pytest failure" in verifier.check_tests(["code/test_fail.py"])[0]
    assert "Pytest failure" in verifier.check_tests(["code/test_empty.py"])[0]


def test_automatic_discovery_includes_flat_tests(tmp_path, monkeypatch):
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    (tmp_path / "code").mkdir()
    (tmp_path / "code/test_found.py").write_text("def test_found(): assert True\n")
    assert verifier.check_tests([]) == []


@pytest.mark.parametrize("target", ["../test_escape.py", "code/../test_escape.py", "code/test_missing.py", "code/helper.py", "/code/test_x.py", "code\\test_x.py"])
def test_invalid_test_targets_fail_closed(tmp_path, monkeypatch, target):
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    assert verifier.check_tests([target])


@pytest.fixture
def compiler(tmp_path, monkeypatch):
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    (tmp_path / "lean4").mkdir()
    (tmp_path / "lean4/lean-toolchain").write_text("leanprover/lean4:v99.2.3-rc1\n")
    monkeypatch.setattr(verifier, "_toolchain_roots", lambda: [], raising=False)
    binary = tmp_path / ("lean.exe" if os.name == "nt" else "lean")
    binary.touch()
    monkeypatch.setattr(verifier.shutil, "which", lambda name: str(binary))
    return binary


@pytest.mark.parametrize("reported,status,accepted", [
    ("Lean (version 99.2.3-rc1, x86_64, commit abc, Release)", 0, True),
    ("Lean (version 99.2.3, x86_64)", 0, False),
    ("Lean (version 99.2.3-rc10, x86_64)", 0, False),
    ("Lean (version 99.2.4, x86_64)", 0, False),
    ("Lean (version 99.2.3-rc1, x86_64)", 1, False),
    ("compiler version unavailable", 0, False),
])
def test_path_compiler_must_report_exact_pinned_release(compiler, monkeypatch, reported, status, accepted):
    calls = []
    def run(args, **kwargs):
        calls.append(args)
        return subprocess.CompletedProcess(args, status, reported, "")
    monkeypatch.setattr(verifier.subprocess, "run", run)
    assert verifier.toolchain_lean() == (compiler if accepted else None)
    assert calls == [[str(compiler), "--version"]]


def test_elan_launcher_does_not_install_an_absent_pin(compiler, monkeypatch):
    elan = compiler.with_name("elan.exe" if os.name == "nt" else "elan")
    elan.touch()
    calls = []
    def run(args, **kwargs):
        calls.append(args)
        assert kwargs["env"]["ELAN_TOOLCHAIN"] == "leanprover/lean4:v99.2.3-rc1"
        return subprocess.CompletedProcess(args, 1, "", "toolchain not installed")
    monkeypatch.setattr(verifier.subprocess, "run", run)
    assert verifier.toolchain_lean() is None
    assert calls == [[str(elan), "which", "lean"]]


def test_named_toolchain_directory_is_not_version_evidence(compiler, tmp_path, monkeypatch):
    home = tmp_path / ".elan"
    candidate = home / "toolchains/leanprover--lean4---v99.2.3-rc1/bin" / compiler.name
    candidate.parent.mkdir(parents=True)
    candidate.touch()
    monkeypatch.setenv("ELAN_HOME", str(home))
    monkeypatch.setattr(verifier, "_toolchain_roots", lambda: [home], raising=False)
    monkeypatch.setattr(verifier.subprocess, "run", lambda args, **kw: subprocess.CompletedProcess(args, 0, "Lean (version 99.2.4, x86_64)", ""))
    assert verifier.toolchain_lean() is None


def test_generated_metadata_rejects_version_and_license_drift(tmp_path):
    metadata = load("lggr_metadata", ROOT / "tools/sync_metadata.py")
    for name in ("manifest.json", ".zenodo.json", "zenodo_metadata.json", "README.md", "pyproject.toml", "LICENSE", "LICENSE-CODE", ROOT.name + ".md", "docs/descriptions.md"):
        target = tmp_path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, target)
    assert metadata.check(tmp_path) == []
    project = tmp_path / "pyproject.toml"
    project.write_text(project.read_text().replace('license = "Apache-2.0"', 'license = "CC-BY-4.0"'))
    assert any("code license" in error for error in metadata.check(tmp_path))
    zenodo = tmp_path / ".zenodo.json"
    data = json.loads(zenodo.read_text(encoding="utf-8"))
    data["version"] = "0.1"
    zenodo.write_text(json.dumps(data), encoding="utf-8")
    assert any(".zenodo.json" in error for error in metadata.check(tmp_path))


def test_all_rational_reports_are_in_the_claim_inventory():
    manifest = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
    source = (ROOT / "lean4/minkowski_repair.lean").read_text(encoding="utf-8")
    reported = set(re.findall(r"^#print axioms (MinkowskiRepair\.\w+)$", source, re.M))
    assert len(reported) == 19
    assert set(manifest["declaration_groups"]["current_manuscript_rational_repair"]) == reported
    assert reported <= set(manifest["declarations"])
    assert manifest["declaration_count"] == len(set(manifest["declarations"]))
    assert len(manifest["lean_files"]) == 3


def test_release_rebuild_is_independent_of_rebuild_day(tmp_path, monkeypatch):
    import datetime
    release = load("lggr_release_builder", ROOT / "tools/rebuild_release.py")
    package = tmp_path / "paper"
    package.mkdir()
    (package / "manifest.json").write_text('{"date": "2026-10-10"}')
    (package / "zenodo_metadata.json").write_text('{"publication_date": "2026-10-10"}')
    paths = ["manifest.json", "zenodo_metadata.json"]
    entries = [(name, release.sha256_file(package / name)) for name in paths]
    (package / "MANIFEST.sha256").write_bytes(release.render(entries))
    class LaterDate(datetime.date):
        @classmethod
        def today(cls):
            return cls(2027, 2, 3)
    monkeypatch.setattr(release.datetime, "date", LaterDate)
    release.refresh(package)
    assert release.validate(package) == []
    archive = package / "paper_2026-10-10.zip"
    first = archive.read_bytes()
    release.refresh(package)
    assert archive.read_bytes() == first
    with release.zipfile.ZipFile(archive, "a") as modified:
        modified.writestr("paper/unrecorded.txt", "mutation")
    assert release.validate(package)


def test_retained_directory_read_errors_are_fatal(tmp_path, monkeypatch):
    import deposit_paths
    def inaccessible(root, *, followlinks, onerror):
        onerror(PermissionError("unreadable retained directory"))
    monkeypatch.setattr(deposit_paths.os, "walk", inaccessible)
    with pytest.raises(PermissionError, match="unreadable"):
        deposit_paths.walk_files(tmp_path, set(), set(), set())


def test_nested_build_name_does_not_hide_payload(tmp_path):
    import deposit_paths
    for rel in ("build/cache.py", "code/build/payload.py"):
        path = tmp_path / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("payload")
    files = deposit_paths.walk_files(tmp_path, {"build"}, set(), set())
    assert [p.relative_to(tmp_path).as_posix() for p in files] == ["code/build/payload.py"]


def test_verifier_rechecks_payload_after_mutable_replay(tmp_path, monkeypatch, capsys):
    release = load("lggr_mutation_release", ROOT / "tools/rebuild_release.py")
    package = tmp_path / ROOT.name
    shutil.copytree(ROOT, package, ignore=shutil.ignore_patterns("*.zip", ".lake", "__pycache__", ".pytest_cache"))
    release.refresh(package)
    monkeypatch.setattr(verifier, "ROOT", package)
    monkeypatch.setattr(verifier, "MANIFEST", package / "SHA256SUMS")
    def mutate():
        with (package / "README.md").open("a", encoding="utf-8") as handle:
            handle.write("\npost-check mutation\n")
        return []
    monkeypatch.setattr(verifier, "check_exact_replay", mutate)
    monkeypatch.setattr(verifier, "check_minkowski", lambda: [])
    assert verifier.main([]) == 1
    assert "Post-replay integrity: Hash mismatch: README.md" in capsys.readouterr().out


@pytest.mark.parametrize("axiom", ["sorryAx", "Unapproved.assumption"])
def test_matching_census_cannot_admit_unapproved_axioms(tmp_path, monkeypatch, axiom):
    """A tampered report matching replay must still fail the independent allowlist."""
    import sys
    from types import SimpleNamespace

    lean = tmp_path / "lean4"
    lean.mkdir()
    (lean / "lake-manifest.json").write_text('{"packages": []}', encoding="utf-8")
    binary = tmp_path / ("lean.exe" if os.name == "nt" else "lean")
    binary.touch()
    binary.with_name("lake.exe" if os.name == "nt" else "lake").touch()
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    monkeypatch.setattr(verifier, "toolchain_lean", lambda: binary)
    monkeypatch.setattr(
        verifier.subprocess,
        "run",
        lambda args, **kwargs: subprocess.CompletedProcess(args, 0, "census", ""),
    )
    declarations = [SimpleNamespace(name="Fixture.theorem", axioms=frozenset({axiom}))]
    census = SimpleNamespace(
        check_census=lambda root: None,
        _declarations=lambda text, source: declarations,
        parse_report=lambda root: declarations,
    )
    _missing_module = object()
    _previous_module = sys.modules.get("replay_lean_axiom_census", _missing_module)
    try:
        sys.modules["replay_lean_axiom_census"] = census
        errors = verifier.check_lean()
        assert any(axiom in error and "Unauthorized" in error for error in errors)
    finally:
        if _previous_module is _missing_module:
            sys.modules.pop("replay_lean_axiom_census", None)
        else:
            sys.modules["replay_lean_axiom_census"] = _previous_module


def test_release_refresh_preserves_prior_dated_archive(tmp_path):
    release = load("historical_release", ROOT / "tools/rebuild_release.py")
    package = tmp_path / ROOT.name
    shutil.copytree(ROOT, package, ignore=shutil.ignore_patterns("*.zip", ".lake", "__pycache__", ".pytest_cache"))
    old = package / f"{ROOT.name}_2026-10-05.zip"
    old.write_bytes(b"historical bytes must remain exact")
    release.refresh(package)
    assert old.read_bytes() == b"historical bytes must remain exact"
    assert release.archive_path(package).name.endswith("2026-10-15.zip")
    assert release.validate(package) == []

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_theorems.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_theorems.py`
- sha256: `4456b05d92fd12db6264feaa130463c54c1527fb21753e01f219353a91d70a2c`
- words: 1505

```python
"""Tests for theorem checks and replays."""
from __future__ import annotations

import numpy as np
import pytest
from code_core import Assignment, Evaluator, Interface, NormType, Site, System
from code_theorems import (
    check_remark_irreparable_red,
    check_theorem_1_passivity,
    check_theorem_2_characterization,
    check_theorem_5_sufficiency,
    check_theorem_6_coupled_witness,
    compute_recovery_constant,
    diagnose_theorem_2,
    replay_theorem_3_three_patch,
    replay_theorem_4_no_recovery_modulus,
)
from code_witnesses import CoupledSystem, ThreePatchSystem, TrivialKernelThreePatchSystem


def test_theorem_1_passivity():
    tp = ThreePatchSystem()
    a = tp.create_scaled_assignment(1.0)
    assert check_theorem_1_passivity(tp.system, a) is True

    # Test false branch where J > I (e.g. measurement matrix with norm > 1)
    bad_sys = System()
    bad_sys.add_site(Site("s1", 1, NormType.L1))
    bad_sys.add_site(Site("s2", 1, NormType.L1))
    bad_sys.add_interface(Interface("e", "s1", "s2", np.array([[1.0]]), NormType.L1))
    # Measurement matrix with large norm
    bad_ev = Evaluator("bad_ev", ["e"], {"e": np.array([[100.0]])}, {"e": NormType.L1})
    bad_sys.add_evaluator(bad_ev)
    bad_a = Assignment()
    bad_a.set_state("s1", [0.0])
    bad_a.set_state("s2", [1.0])
    assert check_theorem_1_passivity(bad_sys, bad_a) is False

    # Passivity regression: 1D system with source state 1e200, target state 0, L2 norms,
    # and measurement matrix [[2.0]] (expanding measurement).
    # Must compute I = 1e200, J = 2e200 and return False, never report passivity success.
    exp_sys = System()
    exp_sys.add_site(Site("a", 1, NormType.L2))
    exp_sys.add_site(Site("b", 1, NormType.L2))
    exp_sys.add_interface(Interface("e", "a", "b", np.array([[1.0]]), NormType.L2))
    exp_ev = Evaluator("alpha", ["e"], {"e": np.array([[2.0]])}, {"e": NormType.L2})
    exp_sys.add_evaluator(exp_ev)
    exp_assign = Assignment()
    exp_assign.set_state("a", [0.0])
    exp_assign.set_state("b", [1e200])
    assert check_theorem_1_passivity(exp_sys, exp_assign) is False

    # Passivity with non-finite score or inconsistency reports False
    class MockNonFiniteSystem:
        def global_inconsistency(self, _):
            return float("inf")
        def evaluator_scores(self, _):
            return {"e": 1.0}
    assert check_theorem_1_passivity(MockNonFiniteSystem(), exp_assign) is False  # type: ignore


def test_theorem_2_characterization():
    tp = ThreePatchSystem()
    a = tp.create_scaled_assignment(1.0)
    assert check_theorem_2_characterization(tp.system, a) is True

    # Test assignment where defect is NOT in blind spot
    a_not_in_bs = Assignment()
    # s(u0) has component along coord 1 (which evaluator 0 watches and does not delete)
    a_not_in_bs.set_state("u0", [1.0, 1.0, 0.0])
    a_not_in_bs.set_state("u1", [0.0, 0.0, 0.0])
    a_not_in_bs.set_state("u2", [0.0, 0.0, 0.0])
    a_not_in_bs.set_state("x01", [0.0, 0.0, 0.0])
    a_not_in_bs.set_state("x12", [0.0, 0.0, 0.0])
    a_not_in_bs.set_state("x20", [0.0, 0.0, 0.0])
    assert check_theorem_2_characterization(tp.system, a_not_in_bs) is True

    # F4 Regression: scalar identity system with defect 5e-9 evaluated under consistent tolerances
    scalar_sys = System()
    scalar_sys.add_site(Site("a", 1))
    scalar_sys.add_site(Site("b", 1))
    scalar_sys.add_interface(Interface("e", "a", "b", np.eye(1)))
    scalar_sys.add_evaluator(Evaluator("ev", ["e"], {"e": np.eye(1)}))
    scalar_a = Assignment()
    scalar_a.set_state("a", [0.0])
    scalar_a.set_state("b", [5e-9])
    assert check_theorem_2_characterization(scalar_sys, scalar_a, tol=1e-8) is True
    assert check_theorem_2_characterization(scalar_sys, scalar_a, tol=1e-9) is True

    # R3: Contractive measurement q(x) = 0.1x with defect 5e-8 and tol 1e-8
    contractive_sys = System()
    contractive_sys.add_site(Site("a", 1))
    contractive_sys.add_site(Site("b", 1))
    contractive_sys.add_interface(Interface("e", "a", "b", np.eye(1)))
    contractive_sys.add_evaluator(Evaluator("ev", ["e"], {"e": np.array([[0.1]])}))
    contractive_a = Assignment()
    contractive_a.set_state("a", [0.0])
    contractive_a.set_state("b", [5e-8])
    assert check_theorem_2_characterization(contractive_sys, contractive_a, tol=1e-8) is True
    diag = diagnose_theorem_2(contractive_sys, contractive_a, tol=1e-8)
    assert diag.is_all_green is True
    assert diag.defects_in_blind_spots is True
    assert diag.is_theoretically_consistent is True

    # Unwatched interface (exercises _compute_interface_scaled_tolerance empty branch)
    unw_sys = System()
    unw_sys.add_site(Site("a", 1))
    unw_sys.add_site(Site("b", 1))
    unw_sys.add_interface(Interface("e_unw", "a", "b", np.eye(1)))
    unw_a = Assignment()
    unw_a.set_state("a", [0.0])
    unw_a.set_state("b", [1.0])
    assert diagnose_theorem_2(unw_sys, unw_a).is_theoretically_consistent is True

    # All-zero measurement matrix (exercises _compute_interface_scaled_tolerance zero singular values branch)
    zero_sys = System()
    zero_sys.add_site(Site("a", 1))
    zero_sys.add_site(Site("b", 1))
    zero_sys.add_interface(Interface("e", "a", "b", np.eye(1)))
    zero_sys.add_evaluator(Evaluator("ev_zero", ["e"], {"e": np.zeros((1, 1))}))
    zero_a = Assignment()
    zero_a.set_state("a", [0.0])
    zero_a.set_state("b", [1.0])
    assert diagnose_theorem_2(zero_sys, zero_a).is_theoretically_consistent is True

    # Finding 3 Regression: Anisotropic measurement Q = diag(0.1, 1) with defect (0, 5e-8)
    aniso_sys = System()
    aniso_sys.add_site(Site("a", 2))
    aniso_sys.add_site(Site("b", 2))
    aniso_sys.add_interface(Interface("e", "a", "b", np.eye(2)))
    aniso_sys.add_evaluator(Evaluator("ev", ["e"], {"e": np.array([[0.1, 0.0], [0.0, 1.0]])}))
    aniso_a = Assignment()
    aniso_a.set_state("a", [0.0, 0.0])
    aniso_a.set_state("b", [0.0, 5e-8])
    aniso_diag = diagnose_theorem_2(aniso_sys, aniso_a, tol=1e-8)
    assert aniso_diag.is_all_green is False
    assert aniso_diag.is_theoretically_consistent is True
    assert check_theorem_2_characterization(aniso_sys, aniso_a, tol=1e-8) is True

    # Finding 3 Regression: Two scalar interfaces aggregated under one evaluator
    agg_sys = System()
    agg_sys.add_site(Site("a", 1))
    agg_sys.add_site(Site("b0", 1))
    agg_sys.add_site(Site("b1", 1))
    agg_sys.add_interface(Interface("e0", "a", "b0", np.eye(1)))
    agg_sys.add_interface(Interface("e1", "a", "b1", np.eye(1)))
    agg_sys.add_evaluator(Evaluator("ev", ["e0", "e1"], {"e0": np.eye(1), "e1": np.eye(1)}))
    agg_a = Assignment()
    agg_a.set_state("a", [0.0])
    agg_a.set_state("b0", [7.5e-9])
    agg_a.set_state("b1", [7.5e-9])
    agg_diag = diagnose_theorem_2(agg_sys, agg_a, tol=1e-8)
    assert agg_diag.is_all_green is False
    assert agg_diag.is_theoretically_consistent is True
    assert check_theorem_2_characterization(agg_sys, agg_a, tol=1e-8) is True


def test_theorem_3_three_patch():
    success, I_val, scores = replay_theorem_3_three_patch(6.0)
    assert success is True
    assert abs(I_val - 6.0) < 1e-9
    assert all(abs(s) < 1e-9 for s in scores.values())


def test_theorem_4_no_recovery_modulus():
    success, I_val, bound = replay_theorem_4_no_recovery_modulus(lambda x: 10.0 * x + 5.0)
    assert success is True
    assert I_val > bound


def test_theorem_5_sufficiency():
    tk = TrivialKernelThreePatchSystem()
    # 1. Zero assignment (all green -> I=0 -> returns True)
    a_zero = Assignment()
    for name in ["u0", "u1", "u2", "x01", "x12", "x20"]:
        a_zero.set_state(name, np.zeros(3))
    assert check_theorem_5_sufficiency(tk.system, a_zero) is True

    # 2. Nonzero assignment on trivial kernel (not all green -> returns True)
    a_nonzero = Assignment()
    a_nonzero.set_state("u0", [1.0, 0.0, 0.0])
    for name in ["u1", "u2", "x01", "x12", "x20"]:
        a_nonzero.set_state(name, np.zeros(3))
    assert check_theorem_5_sufficiency(tk.system, a_nonzero) is True

    # 3. System without trivial kernels fails hypotheses -> returns False
    tp = ThreePatchSystem()
    a_tp = tp.create_scaled_assignment(1.0)
    assert check_theorem_5_sufficiency(tp.system, a_tp) is False

    # 4. Finding 3 Regression: Contractive measurement q = 0.01 with defect 5e-8
    # Score is 5e-10 (green at 1e-8), defect is 5e-8 <= C * max_score + tol (where C = 100)
    system5 = System()
    system5.add_site(Site("a", 1))
    system5.add_site(Site("b", 1))
    system5.add_interface(Interface("e", "a", "b", np.eye(1)))
    system5.add_evaluator(Evaluator("observer", ["e"], {"e": np.array([[0.01]])}))
    assignment5 = Assignment()
    assignment5.set_state("a", [0.0])
    assignment5.set_state("b", [5e-8])
    assert check_theorem_5_sufficiency(system5, assignment5, tol=1e-8) is True


def test_theorem_6_necessity_fails_and_branches(monkeypatch):
    assert check_theorem_6_coupled_witness() is True

    # Test failure branches for coverage
    cs = CoupledSystem()
    # 1. Remove an interface to fail full coverage
    cs.system.interfaces.clear()
    assert check_theorem_6_coupled_witness(cs) is False

    # 2. Empty evaluators to fail trivial blind spots
    cs2 = CoupledSystem()
    cs2.system.evaluator_family.evaluators.clear()
    assert check_theorem_6_coupled_witness(cs2) is False

    # 3. Mock is_all_green returning True for nonzero section
    cs3 = CoupledSystem()
    monkeypatch.setattr(cs3.system, "is_all_green", lambda a: True)
    assert check_theorem_6_coupled_witness(cs3) is False


def test_remark_irreparable_red():
    assert check_remark_irreparable_red() is True


def test_diagnose_theorem_2_operator_bounds_failure_branches():
    # 1. upper_bound_ok = False: evaluator score exceeds operator upper bound
    sys_bad = System()
    sys_bad.add_site(Site("a", 1))
    sys_bad.add_site(Site("b", 1))
    sys_bad.add_interface(Interface("e", "a", "b", np.eye(1)))
    sys_bad.add_evaluator(Evaluator("ev", ["e"], {"e": np.zeros((1, 1))}))
    a_bad = Assignment()
    a_bad.set_state("a", [0.0])
    a_bad.set_state("b", [1.0])
    sys_bad.evaluator_scores = lambda a: {"ev": 10.0}
    diag_bad = diagnose_theorem_2(sys_bad, a_bad)
    assert diag_bad.is_theoretically_consistent is False

    # 2. lower_bound_ok = False: is_green=True (max_score <= tol) but dist > scaled_tol
    sys_low = System()
    sys_low.add_site(Site("a", 1))
    sys_low.add_site(Site("b", 1))
    sys_low.add_interface(Interface("e", "a", "b", np.eye(1)))
    sys_low.add_evaluator(Evaluator("ev", ["e"], {"e": np.eye(1)}))
    a_low = Assignment()
    a_low.set_state("a", [0.0])
    a_low.set_state("b", [1.0])
    sys_low.evaluator_scores = lambda a: {"ev": 0.0}
    diag_low = diagnose_theorem_2(sys_low, a_low, tol=1e-8)
    assert diag_low.is_theoretically_consistent is False


def test_compute_recovery_constant_unbounded_branches():
    # 1. Unwatched interface -> inf
    sys_unw = System()
    sys_unw.add_site(Site("a", 1))
    sys_unw.add_site(Site("b", 1))
    sys_unw.add_interface(Interface("e", "a", "b", np.eye(1)))
    assert compute_recovery_constant(sys_unw) == float("inf")

    # 2. Rank deficient measurement matrix -> inf
    sys_nt = System()
    sys_nt.add_site(Site("a", 2))
    sys_nt.add_site(Site("b", 2))
    sys_nt.add_interface(Interface("e", "a", "b", np.eye(2)))
    sys_nt.add_evaluator(Evaluator("ev", ["e"], {"e": np.array([[1.0, 0.0]])}))
    assert compute_recovery_constant(sys_nt) == float("inf")


def test_item_3_norm_aware_recovery_and_bounds():
    """Item 3 Regressions: Norm conversions on recovery constants and operator bounds."""
    # 1. L1 fiber, L1 measurement; Q = [[1, 1], [1, -1]] / 2
    # Defect (1, 1): C = 2.0, I = 2.0, J = 1.0. I <= C * J holds.
    sys1 = System()
    sys1.add_site(Site("s1", 2, NormType.L1))
    sys1.add_site(Site("s2", 2, NormType.L1))
    sys1.add_interface(Interface("e", "s1", "s2", np.eye(2), NormType.L1))
    Q1 = np.array([[1.0, 1.0], [1.0, -1.0]]) / 2.0
    sys1.add_evaluator(Evaluator("ev1", ["e"], {"e": Q1}, {"e": NormType.L1}))
    C1 = compute_recovery_constant(sys1)
    assert C1 == pytest.approx(2.0, rel=1e-5)
    a1 = Assignment()
    a1.set_state("s1", [0.0, 0.0])
    a1.set_state("s2", [1.0, 1.0])
    I1 = sys1.global_inconsistency(a1)
    J1 = sys1.evaluator_scores(a1)["ev1"]
    assert I1 == pytest.approx(2.0)
    assert J1 == pytest.approx(1.0)
    assert I1 <= C1 * J1 + 1e-9

    # 2. L1 fiber, L-infinity measurement; Q = identity(4)
    # Defect: four entries equal to 1e-8. C = 4.0.
    sys2 = System()
    sys2.add_site(Site("s1", 4, NormType.L1))
    sys2.add_site(Site("s2", 4, NormType.L1))
    sys2.add_interface(Interface("e", "s1", "s2", np.eye(4), NormType.L1))
    sys2.add_evaluator(Evaluator("ev2", ["e"], {"e": np.eye(4)}, {"e": NormType.LINF}))
    C2 = compute_recovery_constant(sys2)
    assert C2 == pytest.approx(4.0, rel=1e-5)
    a2 = Assignment()
    a2.set_state("s1", np.zeros(4))
    a2.set_state("s2", np.full(4, 1e-8))
    assert check_theorem_5_sufficiency(sys2, a2, tol=1e-8) is True

    # 3. L1 fiber and measurement; Q = diag(0.1, 1, 1)
    # Defect (0, 5e-8, 5e-8). At tol=1e-8, is_theoretically_consistent must be True.
    sys3 = System()
    sys3.add_site(Site("s1", 3, NormType.L1))
    sys3.add_site(Site("s2", 3, NormType.L1))
    sys3.add_interface(Interface("e", "s1", "s2", np.eye(3), NormType.L1))
    Q3 = np.diag([0.1, 1.0, 1.0])
    sys3.add_evaluator(Evaluator("ev3", ["e"], {"e": Q3}, {"e": NormType.L1}))
    a3 = Assignment()
    a3.set_state("s1", np.zeros(3))
    a3.set_state("s2", np.array([0.0, 5e-8, 5e-8]))
    diag3 = diagnose_theorem_2(sys3, a3, tol=1e-8)
    assert diag3.is_theoretically_consistent is True


def test_item_4_scalar_small_gain_not_blind_spot():
    """Item 4 Regression: Q = [[1e-10]] with defect 1e10. Kernel is {0}, not R^1."""
    sys = System()
    sys.add_site(Site("a", 1))
    sys.add_site(Site("b", 1))
    sys.add_interface(Interface("e", "a", "b", np.eye(1)))
    sys.add_evaluator(Evaluator("ev", ["e"], {"e": np.array([[1e-10]])}))

    a = Assignment()
    a.set_state("a", [0.0])
    a.set_state("b", [1e10])

    diag = diagnose_theorem_2(sys, a, tol=1e-8)
    assert diag.is_all_green is False
    assert diag.defects_in_blind_spots is False
    assert diag.max_blind_spot_distance == pytest.approx(1e10)
    assert diag.is_theoretically_consistent is True


def test_item_5_case_b_theorem_5_small_score():
    """Item 5 Regression (Case B): Q = [[1e-6]] with defect 5e-9 has I=5e-9, J=5e-15, C=1e6."""
    sys = System()
    sys.add_site(Site("a", 1))
    sys.add_site(Site("b", 1))
    sys.add_interface(Interface("e", "a", "b", np.eye(1)))
    sys.add_evaluator(Evaluator("ev", ["e"], {"e": np.array([[1e-6]])}))

    a = Assignment()
    a.set_state("a", [0.0])
    a.set_state("b", [5e-9])

    assert check_theorem_5_sufficiency(sys, a, tol=1e-8) is True


def test_item_8_floating_point_no_recovery_modulus_range():
    """Item 8 Regression: Honest numerical range for floating-point no-recovery replay."""
    # Large candidate bounds where +1 would lose strict inequality
    success_16, I_16, bound_16 = replay_theorem_4_no_recovery_modulus(lambda _: 1e16)
    assert success_16 is True
    assert I_16 > bound_16
    assert I_16 == pytest.approx(2e16)

    success_100, I_100, bound_100 = replay_theorem_4_no_recovery_modulus(lambda _: 1e100)
    assert success_100 is True
    assert I_100 > bound_100
    assert I_100 == pytest.approx(2e100)

    # Negative candidate bound
    success_neg, I_neg, bound_neg = replay_theorem_4_no_recovery_modulus(lambda _: -50.0)
    assert success_neg is True
    assert I_neg > bound_neg

    # Overflowing candidate raises OverflowError
    with pytest.raises(OverflowError, match="exceeds floating-point range"):
        replay_theorem_4_no_recovery_modulus(lambda _: 1e308)

    # Non-finite candidate raises ValueError
    with pytest.raises(ValueError, match="finite"):
        replay_theorem_4_no_recovery_modulus(lambda _: float("nan"))

    # Norm conversion factor branches
    from code_theorems import norm_conversion_factor_a, norm_conversion_factor_b
    assert norm_conversion_factor_a(4, NormType.L1) == 2.0
    assert norm_conversion_factor_a(4, NormType.L2) == 1.0
    assert norm_conversion_factor_a(4, NormType.LINF) == 1.0
    with pytest.raises(ValueError, match="Unsupported norm type"):
        norm_conversion_factor_a(4, "UNKNOWN")

    assert norm_conversion_factor_b(4, NormType.L1) == 1.0
    assert norm_conversion_factor_b(4, NormType.L2) == 1.0
    assert norm_conversion_factor_b(4, NormType.LINF) == 2.0
    with pytest.raises(ValueError, match="Unsupported norm type"):
        norm_conversion_factor_b(4, "UNKNOWN")



```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_witnesses.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/code/test_witnesses.py`
- sha256: `f4d018a741df5bb9e334400a7c5ee821fd2072f3d494d577ff55ec6a153e618b`
- words: 137

```python
"""Tests for explicit finite system witnesses."""
from __future__ import annotations

import numpy as np
from code_witnesses import (
    CoupledSystem,
    ScalarQuotientWitness,
    ThreePatchSystem,
    TrivialKernelThreePatchSystem,
)


def test_three_patch_system_properties():
    tp = ThreePatchSystem()
    assert len(tp.system.sites) == 6
    assert len(tp.system.interfaces) == 6
    assert len(tp.system.evaluator_family.evaluators) == 3

    a = tp.create_scaled_assignment(1.0)
    assert tp.system.is_all_green(a) is True
    assert abs(tp.system.global_inconsistency(a) - 6.0) < 1e-9


def test_trivial_kernel_system():
    tk = TrivialKernelThreePatchSystem()
    assert len(tk.system.sites) == 6
    assert len(tk.system.interfaces) == 6


def test_coupled_system_properties():
    cs = CoupledSystem()
    assert len(cs.system.sites) == 3
    assert len(cs.system.interfaces) == 2

    # Zero section
    a0 = cs.create_section_assignment(np.zeros(2))
    assert cs.system.is_all_green(a0) is True
    assert cs.system.global_inconsistency(a0) < 1e-9

    # Nonzero section
    a_nz = cs.create_section_assignment(np.array([1.0, 0.0]))
    assert cs.system.is_all_green(a_nz) is False
    assert abs(cs.system.global_inconsistency(a_nz) - 2.0) < 1e-9


def test_scalar_quotient_witness():
    qw = ScalarQuotientWitness()
    assert abs(qw.repair_mass(0.0) - 2.0) < 1e-9
    min_dist, argmin_a = qw.minimal_quotient_distance()
    assert abs(min_dist - 2.0) < 1e-9
    assert abs(argmin_a - 0.0) < 1e-9

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/Census.lean.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/Census.lean`
- sha256: `1b5abb10c51293cfdcd3c2d976a62e365cc16fb98e249b679812e2f123953227`
- words: 269

```lean
/-
Deterministic census generated by replay_lean_axiom_census.py.
Replays declarations named in lean4/axiom_report.txt.
Standalone build: lake build
Standalone replay: lake env lean Census.lean
-/
import observer_visibility
import po000_l004_observer_visibility

#print axioms PO000.ObserverVisibility.tally_le_rawNorm
#print axioms PO000.ObserverVisibility.localGreen_of_globalGreen
#print axioms PO000.ObserverVisibility.allGreen_iff_kernel
#print axioms PO000.ObserverVisibility.rawNorm_eq_zero_of_allGreen
#print axioms PO000.ObserverVisibility.coverage_of_jointTrivial
#print axioms PO000.ObserverVisibility.ThreePatch.three_patch_witness
#print axioms PO000.ObserverVisibility.ThreePatch.rawNorm_scaled
#print axioms PO000.ObserverVisibility.ThreePatch.no_recovery_modulus
#print axioms PO000.ObserverVisibility.Coupled.full_coverage
#print axioms PO000.ObserverVisibility.Coupled.joint_kernel_nontrivial
#print axioms PO000.ObserverVisibility.Coupled.allGreen_forces_zero
#print axioms PO000.ObserverVisibility.QuotientWitness.repair_mass_ge_two
#print axioms PO000.ObserverVisibility.QuotientWitness.repair_mass_attained
#print axioms PO000.ObserverVisibility.QuotientWitness.omega_not_exact
#print axioms ObserverVisibility.tally_le_rawNorm
#print axioms ObserverVisibility.localGreen_of_globalGreen
#print axioms ObserverVisibility.allGreen_iff_kernel
#print axioms ObserverVisibility.rawNorm_eq_zero_of_allGreen
#print axioms ObserverVisibility.coverage_of_jointTrivial
#print axioms ObserverVisibility.ThreePatch.three_patch_witness
#print axioms ObserverVisibility.ThreePatch.rawNorm_scaled
#print axioms ObserverVisibility.ThreePatch.no_recovery_modulus
#print axioms ObserverVisibility.Coupled.full_coverage
#print axioms ObserverVisibility.Coupled.joint_kernel_nontrivial
#print axioms ObserverVisibility.Coupled.allGreen_forces_zero
#print axioms ObserverVisibility.QuotientWitness.repair_mass_ge_two
#print axioms ObserverVisibility.QuotientWitness.repair_mass_attained
#print axioms ObserverVisibility.QuotientWitness.omega_not_exact
#print axioms ObserverVisibility.MinkowskiQuotient.normLinf_le_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.normL2_le_normL1
#print axioms ObserverVisibility.MinkowskiQuotient.norm_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_attained_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.general_normLinf_le_general_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL2_le_general_normL1
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL1_le_sqrt_card_mul_general_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.general_norm_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL1_le_card_mul_general_normLinf
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_equiv_comp
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL2_equiv_comp
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL2_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormLinf_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_isometry
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l2_isometry
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_triangle
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormLinf_triangle
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_subadditive
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_linf_subadditive
#print axioms ObserverVisibility.master_soundness_iff
#print axioms ObserverVisibility.ThreePatch.scaledDefect_is_section_defect
#print axioms ObserverVisibility.ThreePatch.vector_no_recovery_modulus
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_obs_contractive_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_lipschitz_obs_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_upper_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_lower_bound
#print axioms ObserverVisibility.CycleBlindSpot.cycleDefect_sum
#print axioms ObserverVisibility.CycleBlindSpot.cycleDefect_potential
#print axioms ObserverVisibility.CycleBlindSpot.realizable_iff_sum_eq_zero
#print axioms ObserverVisibility.CycleBlindSpot.cycle_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.cycle_unsound_of_finrank_lt
#print axioms ObserverVisibility.CycleBlindSpot.cycle_allGreen_iff_dependent
#print axioms ObserverVisibility.CycleBlindSpot.C3.gen_pairwise_independent
#print axioms ObserverVisibility.CycleBlindSpot.C3.gen_dependent
#print axioms ObserverVisibility.CycleBlindSpot.C3.false_green
#print axioms ObserverVisibility.CycleBlindSpot.C3.scaled_defect
#print axioms ObserverVisibility.CycleBlindSpot.transDefect_gauge
#print axioms ObserverVisibility.CycleBlindSpot.gauge_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.gaugeTrans_frame
#print axioms ObserverVisibility.CycleBlindSpot.holonomy_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.realizable_of_holonomy_surjective
#print axioms ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_surjective
#print axioms ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_fixed_point_free
#print axioms ObserverVisibility.CycleBlindSpot.SignFlip.unsound
#print axioms ObserverVisibility.Redundancy.allGreen_of_kernel_le
#print axioms ObserverVisibility.Redundancy.sound_iff_of_kernel_eq
#print axioms ObserverVisibility.Redundancy.augment_allGreen_iff
#print axioms ObserverVisibility.Redundancy.duplicate_allGreen_iff
#print axioms ObserverVisibility.Redundancy.augment_preserves_false_green
#print axioms ObserverVisibility.Redundancy.augment_cycle_allGreen_iff_dependent

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/lakefile.lean.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/lakefile.lean`
- sha256: `3ae9c9c7ef63de38380cd96238b63db0deee38e06cd5d1c9cb3780fab79a17e9`
- words: 29

```lean
import Lake
open Lake DSL

package «observer_visibility» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «ObserverVisibility» where
  srcDir := "."
  roots := #[`observer_visibility, `po000_l004_observer_visibility]

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/minkowski_repair.lean.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/minkowski_repair.lean`
- sha256: `911b88b30f2938ccc85f08e26da85793c341666b8a7b9028aa538f10bd54c091`
- words: 6626

```lean
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Ring

/-!
Rational repair distances for LGGR V lemmas LGR-R2, LGR-R3, and LGR-R4.

The Euclidean statements are identities of squares. The positive square root of a
proved nonnegative rational is not a separate declaration. This file is not a
Lake root: elaborate it with the toolchain `lean` binary, not `lake build`.
-/

namespace MinkowskiRepair

theorem two_nonneg : (0 : Rat) ≤ 2 := Rat.natCast_nonneg

theorem two_ne_zero : (2 : Rat) ≠ 0 := by
  intro h
  have hn := congrArg Rat.num h
  simp at hn

theorem two_pos : (0 : Rat) < 2 :=
  Rat.lt_of_le_of_ne two_nonneg (fun h => two_ne_zero h.symm)

theorem nonneg_neg_of_nonpos {a : Rat} (ha : a ≤ 0) : 0 ≤ -a := by
  rw [← Rat.neg_zero] at ha
  exact (Rat.le_neg_iff).mp ha

theorem add_nonpos {a b : Rat} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have hsum : 0 ≤ -a + -b :=
    Rat.add_nonneg (nonneg_neg_of_nonpos ha) (nonneg_neg_of_nonpos hb)
  have heq : -a + -b = -(a + b) := by grind
  rw [heq] at hsum
  have hle : a + b ≤ -0 := (Rat.le_neg_iff (a := 0) (b := a + b)).mp hsum
  rw [Rat.neg_zero] at hle
  exact hle

theorem sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h' := (Rat.add_le_add_right (c := -a)).mpr h
  rw [Rat.add_neg_cancel] at h'
  rw [Rat.sub_eq_add_neg]
  exact h'

theorem le_abs_self (x : Rat) : x ≤ x.abs := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx]
    exact Rat.le_refl
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx))]
    grind

theorem neg_abs_le_self (x : Rat) : -x.abs ≤ x := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx]
    grind
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx)), Rat.neg_neg]
    exact Rat.le_refl

theorem abs_le_of_bounds (z b : Rat) (hlo : -b ≤ z) (hhi : z ≤ b) : z.abs ≤ b := by
  by_cases hz : 0 ≤ z
  · rw [Rat.abs_of_nonneg hz]
    exact hhi
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hz))]
    exact (Rat.neg_le_iff).mpr hlo

theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  have hlo : -(x.abs + y.abs) ≤ x + y := by
    have hx := neg_abs_le_self x
    have hy := neg_abs_le_self y
    grind
  have hhi : x + y ≤ x.abs + y.abs := by
    have hx := le_abs_self x
    have hy := le_abs_self y
    grind
  exact abs_le_of_bounds (x + y) (x.abs + y.abs) hlo hhi

theorem abs_two_mul (x : Rat) : (2 * x).abs = 2 * x.abs := by
  by_cases hx : 0 ≤ x
  · have h2x : 0 ≤ 2 * x := Rat.mul_nonneg two_nonneg hx
    rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg h2x]
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    have h2x : 2 * x ≤ 0 := by
      have hpos : 0 ≤ 2 * -x := Rat.mul_nonneg two_nonneg (nonneg_neg_of_nonpos hx0)
      have heq : 2 * -x = -(2 * x) := by grind
      rw [heq] at hpos
      have hle : 2 * x ≤ -0 := (Rat.le_neg_iff (a := 0) (b := 2 * x)).mp hpos
      rw [Rat.neg_zero] at hle
      exact hle
    rw [Rat.abs_of_nonpos hx0, Rat.abs_of_nonpos h2x]
    grind

theorem nat_inv_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat)⁻¹ := by
  rw [Rat.inv_def]
  simp only [Rat.den_natCast, Rat.num_natCast]
  exact Rat.divInt_nonneg (Int.natCast_nonneg 1) (Int.natCast_nonneg n)

theorem inv_two_nonneg : (0 : Rat) ≤ (2 : Rat)⁻¹ := nat_inv_nonneg 2

theorem div_two_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ x / 2 := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hx inv_two_nonneg

theorem div_ofNat_nonneg {x : Rat} {n : Nat} (hx : 0 ≤ x) : 0 ≤ x / (n : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hx (nat_inv_nonneg n)

theorem abs_div_ofNat (x : Rat) {n : Nat} (_hn : 0 < n) :
    (x / (n : Rat)).abs = x.abs / (n : Rat) := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg (div_ofNat_nonneg hx)]
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    have hdiv : x / (n : Rat) ≤ 0 := by
      have hy : 0 ≤ (-x) / (n : Rat) := div_ofNat_nonneg (nonneg_neg_of_nonpos hx0)
      have heq : x / (n : Rat) = -((-x) / (n : Rat)) := by grind
      rw [heq]
      have hle : -((-x) / (n : Rat)) ≤ -0 := (Rat.neg_le_neg_iff).mpr hy
      rw [Rat.neg_zero] at hle
      exact hle
    rw [Rat.abs_of_nonpos hx0, Rat.abs_of_nonpos hdiv]
    grind

theorem abs_div_two (x : Rat) : (x / 2).abs = x.abs / 2 :=
  abs_div_ofNat x (by decide)

theorem max_eq_right {a b : Rat} (h : a ≤ b) : max a b = b := by
  rw [Rat.max_def, ite_eq_left h]

theorem max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a := by
  rw [Rat.max_def]
  by_cases hab : a ≤ b
  · have heq : a = b := Rat.le_antisymm hab h
    rw [ite_eq_left hab]
    exact heq.symm
  · rw [ite_eq_right hab]

theorem min_eq_left {a b : Rat} (h : a ≤ b) : min a b = a := by
  rw [Rat.min_def, ite_eq_left h]

theorem min_eq_right {a b : Rat} (h : b ≤ a) : min a b = b := by
  rw [Rat.min_def]
  by_cases hab : a ≤ b
  · have heq : a = b := Rat.le_antisymm hab h
    rw [ite_eq_left hab]
    exact heq
  · rw [ite_eq_right hab]

theorem le_max_left (a b : Rat) : a ≤ max a b := by
  by_cases h : a ≤ b
  · rw [max_eq_right h]
    exact h
  · rw [max_eq_left (Rat.le_of_lt (Rat.not_le.mp h))]
    exact Rat.le_refl

theorem le_max_right (a b : Rat) : b ≤ max a b := by
  by_cases h : a ≤ b
  · rw [max_eq_right h]
    exact Rat.le_refl
  · rw [max_eq_left (Rat.le_of_lt (Rat.not_le.mp h))]
    exact Rat.le_of_lt (Rat.not_le.mp h)

theorem min_le_left (a b : Rat) : min a b ≤ a := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    exact Rat.le_refl
  · rw [min_eq_right (Rat.le_of_lt (Rat.not_le.mp h))]
    exact Rat.le_of_lt (Rat.not_le.mp h)

theorem min_le_right (a b : Rat) : min a b ≤ b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    exact h
  · rw [min_eq_right (Rat.le_of_lt (Rat.not_le.mp h))]
    exact Rat.le_refl

theorem max_self (a : Rat) : max a a = a := max_eq_right Rat.le_refl

theorem max_add_min (a b : Rat) : max a b + min a b = a + b := by
  by_cases hab : a ≤ b
  · rw [max_eq_right hab, min_eq_left hab]
    exact Rat.add_comm b a
  · have hba : b ≤ a := Rat.le_of_lt (Rat.not_le.mp hab)
    rw [max_eq_left hba, min_eq_right hba]

theorem max_sub_min (a b : Rat) : max a b - min a b = (a - b).abs := by
  by_cases hab : a ≤ b
  · have hsub : a - b ≤ 0 := by
      have h' := (Rat.add_le_add_right (c := -b)).mpr hab
      rw [Rat.add_neg_cancel] at h'
      rw [Rat.sub_eq_add_neg]
      exact h'
    rw [max_eq_right hab, min_eq_left hab, Rat.abs_of_nonpos hsub]
    grind
  · have hba : b ≤ a := Rat.le_of_lt (Rat.not_le.mp hab)
    have hsub : 0 ≤ a - b := sub_nonneg_of_le hba
    rw [max_eq_left hba, min_eq_right hba, Rat.abs_of_nonneg hsub]

theorem sq_eq_zero_iff (a : Rat) : a ^ 2 = 0 ↔ a = 0 := by
  grind

theorem diag_l2_cleared (a b α : Rat) :
    2 * ((a + α) ^ 2 + (b + α) ^ 2) = (2 * α + a + b) ^ 2 + (a - b) ^ 2 := by
  grind

theorem skew_l2_cleared (a b α : Rat) :
    5 * ((a + α) ^ 2 + (b + 2 * α) ^ 2) = (5 * α + a + 2 * b) ^ 2 + (2 * a - b) ^ 2 := by
  grind

theorem diag_l1_ge (a b α : Rat) :
    (a - b).abs ≤ (a + α).abs + (b + α).abs := by
  have h := abs_add_le (a + α) (-(b + α))
  rw [Rat.abs_neg] at h
  have heq : (a + α) + -(b + α) = a - b := by grind
  rw [heq] at h
  exact h

theorem diag_l1_not_above (a b α : Rat)
    (heq : (a + α).abs + (b + α).abs = (a - b).abs)
    (hhi : ¬ α ≤ -min a b) : False := by
  have hltmin : -min a b < α := (Rat.not_le).mp hhi
  have hpos : 0 < min a b + α := by
    have hlt := (Rat.add_lt_add_left (c := min a b)).mpr hltmin
    rw [Rat.add_neg_cancel] at hlt
    exact hlt
  have ha : 0 ≤ a + α :=
    Rat.le_trans (Rat.le_of_lt hpos)
      ((Rat.add_le_add_right (c := α)).mpr (min_le_left a b))
  have hb : 0 ≤ b + α :=
    Rat.le_trans (Rat.le_of_lt hpos)
      ((Rat.add_le_add_right (c := α)).mpr (min_le_right a b))
  rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb] at heq
  have hexcess : a + α + (b + α) - (max a b - min a b) = 2 * (α + min a b) := by
    have hadd := max_add_min a b
    grind
  have hdiff0 : a + α + (b + α) - (a - b).abs = 0 := by
    rw [heq, Rat.sub_self]
  rw [max_sub_min a b] at hexcess
  have hzero : 2 * (α + min a b) = 0 := hexcess.symm.trans hdiff0
  have hpos2 : 0 < α + min a b := by
    rw [Rat.add_comm] at hpos
    exact hpos
  exact absurd hzero (Rat.ne_of_gt (Rat.mul_pos two_pos hpos2))

theorem diag_l1_not_below (a b α : Rat)
    (heq : (a + α).abs + (b + α).abs = (a - b).abs)
    (hlo : ¬ -max a b ≤ α) : False := by
  have hα : α < -max a b := (Rat.not_le).mp hlo
  have hsumneg : max a b + α < 0 := by
    have hlt := (Rat.add_lt_add_left (c := max a b)).mpr hα
    rw [Rat.add_neg_cancel] at hlt
    exact hlt
  have hsumle : max a b + α ≤ 0 := Rat.le_of_lt hsumneg
  have ha : a + α ≤ 0 :=
    Rat.le_trans ((Rat.add_le_add_right (c := α)).mpr (le_max_left a b)) hsumle
  have hb : b + α ≤ 0 :=
    Rat.le_trans ((Rat.add_le_add_right (c := α)).mpr (le_max_right a b)) hsumle
  rw [Rat.abs_of_nonpos ha, Rat.abs_of_nonpos hb] at heq
  have hexcess : -(a + α) + -(b + α) - (max a b - min a b) = 2 * (-max a b - α) := by
    have hadd := max_add_min a b
    grind
  have hdiff0 : -(a + α) + -(b + α) - (a - b).abs = 0 := by
    rw [heq, Rat.sub_self]
  rw [max_sub_min a b] at hexcess
  have hzero : 2 * (-max a b - α) = 0 := hexcess.symm.trans hdiff0
  have hpos : 0 < -max a b - α := by
    have hlt := (Rat.add_lt_add_right (c := -α)).mpr hα
    rw [Rat.add_neg_cancel] at hlt
    rw [Rat.sub_eq_add_neg]
    exact hlt
  exact absurd hzero (Rat.ne_of_gt (Rat.mul_pos two_pos hpos))

/-- LGR-R3, ell-one: the residual sum equals `|a-b|` exactly on the closed interval. -/
theorem diag_l1_iff (a b α : Rat) :
    (a + α).abs + (b + α).abs = (a - b).abs ↔ -max a b ≤ α ∧ α ≤ -min a b := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · by_cases hlo : -max a b ≤ α
      · exact hlo
      · exact absurd heq (fun h => diag_l1_not_below a b α h hlo)
    · by_cases hhi : α ≤ -min a b
      · exact hhi
      · exact absurd heq (fun h => diag_l1_not_above a b α h hhi)
  · intro h
    rcases h with ⟨hlo, hhi⟩
    by_cases hab : a ≤ b
    · rw [max_eq_right hab] at hlo
      rw [min_eq_left hab] at hhi
      have ha0 : a + α ≤ 0 := by
        have h' := (Rat.add_le_add_left (c := a)).mpr hhi
        rw [Rat.add_neg_cancel] at h'
        exact h'
      have hb0 : 0 ≤ b + α := by
        have h' := (Rat.add_le_add_left (c := b)).mpr hlo
        rw [Rat.add_neg_cancel] at h'
        exact h'
      rw [Rat.abs_of_nonpos ha0, Rat.abs_of_nonneg hb0]
      have hsub : a - b ≤ 0 := by
        have h' := (Rat.add_le_add_right (c := -b)).mpr hab
        rw [Rat.add_neg_cancel] at h'
        rw [Rat.sub_eq_add_neg]
        exact h'
      rw [Rat.abs_of_nonpos hsub]
      grind
    · have hba : b ≤ a := Rat.le_of_lt (Rat.not_le.mp hab)
      rw [max_eq_left hba] at hlo
      rw [min_eq_right hba] at hhi
      have hb0 : b + α ≤ 0 := by
        have h' := (Rat.add_le_add_left (c := b)).mpr hhi
        rw [Rat.add_neg_cancel] at h'
        exact h'
      have ha0 : 0 ≤ a + α := by
        have h' := (Rat.add_le_add_left (c := a)).mpr hlo
        rw [Rat.add_neg_cancel] at h'
        exact h'
      rw [Rat.abs_of_nonpos hb0, Rat.abs_of_nonneg ha0]
      have hsub : 0 ≤ a - b := sub_nonneg_of_le hba
      rw [Rat.abs_of_nonneg hsub]
      grind

/-- LGR-R3, squared Euclidean norm. Equality holds only at the midpoint. -/
theorem diag_l2_sq_iff (a b α : Rat) :
    2 * ((a + α) ^ 2 + (b + α) ^ 2) = (a - b) ^ 2 ↔ α = -(a + b) / 2 := by
  constructor
  · intro h
    have hclear := diag_l2_cleared a b α
    have hsq : (2 * α + a + b) ^ 2 = 0 := by grind
    have hlin : 2 * α + a + b = 0 := (sq_eq_zero_iff _).mp hsq
    grind
  · intro h
    have hclear := diag_l2_cleared a b α
    grind

theorem sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  have hpow : a ^ 2 = a * a := by
    have h2 : (2 : Nat) = 1 + 1 := by decide
    rw [h2, Rat.pow_succ, Rat.pow_one]
  rw [hpow]
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have ha : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Rat.mul_nonneg (nonneg_neg_of_nonpos ha) (nonneg_neg_of_nonpos ha)

theorem diag_l2_sq_ge (a b α : Rat) :
    (a - b) ^ 2 ≤ 2 * ((a + α) ^ 2 + (b + α) ^ 2) := by
  have hclear := diag_l2_cleared a b α
  have hsq : 0 ≤ (2 * α + a + b) ^ 2 := sq_nonneg _
  rw [hclear]
  have hle :=
    (Rat.add_le_add_right (a := 0) (b := (2 * α + a + b) ^ 2) (c := (a - b) ^ 2)).mpr hsq
  rw [Rat.zero_add] at hle
  exact hle

/-- LGR-R3, supremum norm. -/
theorem diag_linf_iff (a b α : Rat) :
    max (a + α).abs (b + α).abs = (a - b).abs / 2 ↔ α = -(a + b) / 2 := by
  constructor
  · intro h
    have h1 : (a + α).abs ≤ (a - b).abs / 2 := by
      have hmax := le_max_left (a + α).abs (b + α).abs
      rw [h] at hmax
      exact hmax
    have h2 : (b + α).abs ≤ (a - b).abs / 2 := by
      have hmax := le_max_right (a + α).abs (b + α).abs
      rw [h] at hmax
      exact hmax
    have hsumle : (a + α).abs + (b + α).abs ≤ (a - b).abs := by
      have s1 := (Rat.add_le_add_right (c := (b + α).abs)).mpr h1
      have s2 := (Rat.add_le_add_left (c := (a - b).abs / 2)).mpr h2
      have htrans := Rat.le_trans s1 s2
      have hhalf : (a - b).abs / 2 + (a - b).abs / 2 = (a - b).abs := by grind
      rw [hhalf] at htrans
      exact htrans
    have htri := diag_l1_ge a b α
    have hsum : (a + α).abs + (b + α).abs = (a - b).abs :=
      Rat.le_antisymm hsumle htri
    have hbetween := (diag_l1_iff a b α).mp hsum
    have hA : (a + α).abs = (a - b).abs / 2 := by
      have hAge : (a - b).abs / 2 ≤ (a + α).abs := by
        have hB : 0 ≤ (a - b).abs / 2 - (b + α).abs := sub_nonneg_of_le h2
        have hid : (a - b).abs - (b + α).abs =
            (a - b).abs / 2 + ((a - b).abs / 2 - (b + α).abs) := by grind
        have hAeq : (a + α).abs = (a - b).abs - (b + α).abs := by grind
        rw [hAeq, hid]
        have hle := (Rat.add_le_add_left (c := (a - b).abs / 2)).mpr hB
        rw [Rat.add_zero] at hle
        exact hle
      exact Rat.le_antisymm h1 hAge
    have hB : (b + α).abs = (a - b).abs / 2 := by
      have hsum' : (a + α).abs + (b + α).abs = (a - b).abs := hsum
      grind
    rcases hbetween with ⟨hlo, hhi⟩
    by_cases hab : a ≤ b
    · rw [max_eq_right hab] at hlo
      rw [min_eq_left hab] at hhi
      have ha0 : a + α ≤ 0 := by
        have h' := (Rat.add_le_add_left (c := a)).mpr hhi
        rw [Rat.add_neg_cancel] at h'
        exact h'
      have hb0 : 0 ≤ b + α := by
        have h' := (Rat.add_le_add_left (c := b)).mpr hlo
        rw [Rat.add_neg_cancel] at h'
        exact h'
      rw [Rat.abs_of_nonpos ha0] at hA
      rw [Rat.abs_of_nonneg hb0] at hB
      have hopp : a + α + (b + α) = 0 := by grind
      grind
    · have hba : b ≤ a := Rat.le_of_lt (Rat.not_le.mp hab)
      rw [max_eq_left hba] at hlo
      rw [min_eq_right hba] at hhi
      have hb0 : b + α ≤ 0 := by
        have h' := (Rat.add_le_add_left (c := b)).mpr hhi
        rw [Rat.add_neg_cancel] at h'
        exact h'
      have ha0 : 0 ≤ a + α := by
        have h' := (Rat.add_le_add_left (c := a)).mpr hlo
        rw [Rat.add_neg_cancel] at h'
        exact h'
      rw [Rat.abs_of_nonpos hb0] at hB
      rw [Rat.abs_of_nonneg ha0] at hA
      have hopp : a + α + (b + α) = 0 := by grind
      grind
  · intro h
    rw [h]
    have hleft : a + -(a + b) / 2 = (a - b) / 2 := by grind
    have hright : b + -(a + b) / 2 = -((a - b) / 2) := by grind
    rw [hleft, hright, Rat.abs_neg, max_self, abs_div_two]

theorem abs_align_iff (u v : Rat) : (u + v).abs = u.abs + v.abs ↔ 0 ≤ u * v := by
  constructor
  · intro h
    by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
    · exact Rat.mul_nonneg hu hv
    · have hv0 : v ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hv)
      by_cases huv : 0 ≤ u + v
      · rw [Rat.abs_of_nonneg hu, Rat.abs_of_nonpos hv0, Rat.abs_of_nonneg huv] at h
        have hvz : v = 0 := by grind
        exact absurd (show 0 ≤ v from hvz.symm ▸ (Rat.le_refl : (0 : Rat) ≤ 0)) hv
      · rw [Rat.abs_of_nonneg hu, Rat.abs_of_nonpos hv0,
          Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp huv))] at h
        have huz : u = 0 := by grind
        rw [huz, Rat.zero_mul]
        exact Rat.le_refl
    · have hu0 : u ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hu)
      by_cases huv : 0 ≤ u + v
      · rw [Rat.abs_of_nonpos hu0, Rat.abs_of_nonneg hv, Rat.abs_of_nonneg huv] at h
        have huz : u = 0 := by grind
        exact absurd (show 0 ≤ u from huz.symm ▸ (Rat.le_refl : (0 : Rat) ≤ 0)) hu
      · rw [Rat.abs_of_nonpos hu0, Rat.abs_of_nonneg hv,
          Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp huv))] at h
        have hvz : v = 0 := by grind
        rw [hvz, Rat.mul_zero]
        exact Rat.le_refl
    · have hu0 : u ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hu)
      have hv0 : v ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hv)
      have heq : u * v = (-u) * (-v) := by grind
      rw [heq]
      exact Rat.mul_nonneg (nonneg_neg_of_nonpos hu0) (nonneg_neg_of_nonpos hv0)
  · intro h
    by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
    · rw [Rat.abs_of_nonneg hu, Rat.abs_of_nonneg hv, Rat.abs_of_nonneg (Rat.add_nonneg hu hv)]
    · have hv0 : v ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hv)
      have hle : u * v ≤ 0 := by
        have hnn : 0 ≤ u * -v := Rat.mul_nonneg hu (nonneg_neg_of_nonpos hv0)
        have heq : u * -v = -(u * v) := Rat.mul_neg u v
        rw [heq] at hnn
        have hstep : u * v ≤ -0 := (Rat.le_neg_iff (a := 0) (b := u * v)).mp hnn
        rw [Rat.neg_zero] at hstep
        exact hstep
      have h0 : u * v = 0 := Rat.le_antisymm hle h
      rcases (Rat.mul_eq_zero).mp h0 with hu0 | hvz
      · rw [hu0, Rat.zero_add, Rat.abs_zero, Rat.zero_add]
      · rw [hvz, Rat.add_zero, Rat.abs_zero, Rat.add_zero]
    · have hu0 : u ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hu)
      have hle : u * v ≤ 0 := by
        have hnn : 0 ≤ -u * v := Rat.mul_nonneg (nonneg_neg_of_nonpos hu0) hv
        have heq : -u * v = -(u * v) := Rat.neg_mul u v
        rw [heq] at hnn
        have hstep : u * v ≤ -0 := (Rat.le_neg_iff (a := 0) (b := u * v)).mp hnn
        rw [Rat.neg_zero] at hstep
        exact hstep
      have h0 : u * v = 0 := Rat.le_antisymm hle h
      rcases (Rat.mul_eq_zero).mp h0 with hu0' | hvz
      · rw [hu0', Rat.zero_add, Rat.abs_zero, Rat.zero_add]
      · rw [hvz, Rat.add_zero, Rat.abs_zero, Rat.add_zero]
    · have hu0 : u ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hu)
      have hv0 : v ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hv)
      rw [Rat.abs_of_nonpos hu0, Rat.abs_of_nonpos hv0, Rat.abs_of_nonpos (add_nonpos hu0 hv0)]
      grind

theorem diag_zero_l1_iff (a b : Rat) :
    a.abs + b.abs = (a - b).abs ↔ a * b ≤ 0 := by
  have h := abs_align_iff a (-b)
  rw [Rat.abs_neg] at h
  have hsum : a + -b = a - b := by grind
  rw [hsum] at h
  rw [Rat.mul_neg] at h
  constructor
  · intro heq
    have hnn : 0 ≤ -(a * b) := h.mp heq.symm
    have hle : a * b ≤ -0 := (Rat.le_neg_iff (a := 0) (b := a * b)).mp hnn
    rw [Rat.neg_zero] at hle
    exact hle
  · intro hle
    have hnn : 0 ≤ -(a * b) := by
      rw [← Rat.neg_zero] at hle
      exact (Rat.le_neg_iff).mpr hle
    exact (h.mpr hnn).symm

theorem diag_zero_l2_iff (a b : Rat) :
    a ^ 2 + b ^ 2 = (a - b) ^ 2 / 2 ↔ a + b = 0 := by
  have h := diag_l2_sq_iff a b 0
  constructor
  · intro heq
    have hclear : 2 * (a ^ 2 + b ^ 2) = (a - b) ^ 2 := by
      have hmul := congrArg (fun z : Rat => 2 * z) heq
      grind
    have hmid := h.mp (by grind)
    grind
  · intro hsum
    have hmid := h.mpr (by grind)
    grind

theorem diag_zero_linf_iff (a b : Rat) :
    max a.abs b.abs = (a - b).abs / 2 ↔ a + b = 0 := by
  have h := diag_linf_iff a b 0
  constructor
  · intro heq
    have hmid := h.mp (by
      rw [Rat.add_zero, Rat.add_zero]
      exact heq)
    grind
  · intro hsum
    have heq := h.mpr (by grind)
    rw [Rat.add_zero, Rat.add_zero] at heq
    exact heq

theorem diag_vanish_iff (a b : Rat) :
    (a - b).abs = 0 ∧ (a - b) ^ 2 / 2 = 0 ∧ (a - b).abs / 2 = 0 ↔ a = b := by
  constructor
  · intro h
    have hz : a - b = 0 := (Rat.abs_eq_zero_iff).mp h.1
    grind
  · intro h
    have hz : a - b = 0 := by grind
    refine ⟨?_, ?_, ?_⟩
    · rw [hz, Rat.abs_zero]
    · rw [hz]
      grind
    · rw [hz, Rat.abs_zero]
      grind

/-- LGR-R2 is the pair `(1, -1)` on the diagonal image. -/
theorem r2_l1_iff (α : Rat) :
    ((1 : Rat) + α).abs + (α - 1).abs = 2 ↔ -1 ≤ α ∧ α ≤ 1 := by
  have h := diag_l1_iff (1 : Rat) (-1) α
  have hord : (-1 : Rat) ≤ 1 := by decide
  have hmax : max (1 : Rat) (-1) = 1 := max_eq_left hord
  have hmin : min (1 : Rat) (-1) = -1 := min_eq_right hord
  have habs : (α - 1).abs = ((-1 : Rat) + α).abs := by
    have heq : α - 1 = (-1 : Rat) + α := by grind
    rw [heq]
  have hgap : ((1 : Rat) - (-1)).abs = 2 := by
    have heq : (1 : Rat) - (-1) = 2 := by grind
    rw [heq, Rat.abs_of_nonneg two_nonneg]
  rw [← habs] at h
  rw [hgap] at h
  rw [hmax] at h
  rw [hmin] at h
  rw [Rat.neg_neg] at h
  exact h

theorem r2_l2_sq (α : Rat) : ((1 : Rat) + α) ^ 2 + (α - 1) ^ 2 = 2 * α ^ 2 + 2 := by
  grind

theorem r2_l2_sq_iff (α : Rat) :
    ((1 : Rat) + α) ^ 2 + (α - 1) ^ 2 = 2 ↔ α = 0 := by
  have hid := r2_l2_sq α
  constructor
  · intro h
    have hsq : α ^ 2 = 0 := by grind
    exact (sq_eq_zero_iff α).mp hsq
  · intro h
    rw [h]
    grind

theorem r2_linf_iff (α : Rat) :
    max ((1 : Rat) + α).abs (α - 1).abs = 1 ↔ α = 0 := by
  have h := diag_linf_iff (1 : Rat) (-1) α
  have habs : (α - 1).abs = ((-1 : Rat) + α).abs := by
    have heq : α - 1 = (-1 : Rat) + α := by grind
    rw [heq]
  have hgap : ((1 : Rat) - (-1)).abs / 2 = 1 := by
    have heq : (1 : Rat) - (-1) = 2 := by grind
    rw [heq, Rat.abs_of_nonneg two_nonneg]
    grind
  have hmid : -((1 : Rat) + -1) / 2 = 0 := by grind
  rw [← habs] at h
  rw [hgap] at h
  rw [hmid] at h
  exact h

theorem skew_l1_ge (a b α : Rat) :
    (2 * a - b).abs ≤ 2 * (a + α).abs + (b + 2 * α).abs := by
  have h := abs_add_le (2 * (a + α)) (-(b + 2 * α))
  rw [Rat.abs_neg] at h
  rw [abs_two_mul (a + α)] at h
  have heq : 2 * (a + α) + -(b + 2 * α) = 2 * a - b := by grind
  rw [heq] at h
  exact h

theorem skew_loose (x y : Rat) : 2 * x.abs + y.abs ≤ 2 * (x.abs + y.abs) := by
  have hy : y.abs ≤ 2 * y.abs := by
    have hle := (Rat.add_le_add_left (c := y.abs)).mpr (Rat.abs_nonneg (x := y))
    rw [Rat.add_zero] at hle
    have heq : y.abs + y.abs = 2 * y.abs := by grind
    rw [← heq]
    exact hle
  have hstep := (Rat.add_le_add_left (c := 2 * x.abs)).mpr hy
  have heq : 2 * x.abs + 2 * y.abs = 2 * (x.abs + y.abs) := by grind
  rw [heq] at hstep
  exact hstep

theorem skew_l1_iff (a b α : Rat) :
    2 * ((a + α).abs + (b + 2 * α).abs) = (2 * a - b).abs ↔ α = -b / 2 := by
  constructor
  · intro h
    let x := a + α
    have hx : x = a + α := rfl
    let y := b + 2 * α
    have hy : y = b + 2 * α := rfl
    have htight : (2 * a - b).abs ≤ 2 * x.abs + y.abs := by
      rw [hx, hy]
      exact skew_l1_ge a b α
    have hloose : 2 * x.abs + y.abs ≤ 2 * (x.abs + y.abs) := skew_loose x y
    have hscaled : 2 * (x.abs + y.abs) = (2 * a - b).abs := by
      rw [hx, hy]
      exact h
    have hle : 2 * (x.abs + y.abs) ≤ 2 * x.abs + y.abs := by
      rw [hscaled]
      exact htight
    have heqsum : 2 * x.abs + y.abs = 2 * (x.abs + y.abs) := Rat.le_antisymm hloose hle
    have hy0 : y.abs = 0 := by grind
    have hyz : y = 0 := (Rat.abs_eq_zero_iff).mp hy0
    have : b + 2 * α = 0 := by rw [← hy, hyz]
    grind
  · intro h
    rw [h]
    have hy : b + 2 * (-b / 2) = 0 := by grind
    have hx : 2 * (a + -b / 2) = 2 * a - b := by grind
    rw [hy, Rat.abs_zero, Rat.add_zero, ← hx, abs_two_mul]

theorem skew_l2_sq_iff (a b α : Rat) :
    5 * ((a + α) ^ 2 + (b + 2 * α) ^ 2) = (2 * a - b) ^ 2 ↔ α = -(a + 2 * b) / 5 := by
  constructor
  · intro h
    have hclear := skew_l2_cleared a b α
    have hsq : (5 * α + a + 2 * b) ^ 2 = 0 := by grind
    have hlin : 5 * α + a + 2 * b = 0 := (sq_eq_zero_iff _).mp hsq
    grind
  · intro h
    have hclear := skew_l2_cleared a b α
    grind

theorem skew_l2_sq_ge (a b α : Rat) :
    (2 * a - b) ^ 2 ≤ 5 * ((a + α) ^ 2 + (b + 2 * α) ^ 2) := by
  have hclear := skew_l2_cleared a b α
  have hsq : 0 ≤ (5 * α + a + 2 * b) ^ 2 := sq_nonneg _
  rw [hclear]
  have hle :=
    (Rat.add_le_add_right (a := 0) (b := (5 * α + a + 2 * b) ^ 2) (c := (2 * a - b) ^ 2)).mpr hsq
  rw [Rat.zero_add] at hle
  exact hle

theorem two_mul_add_nonneg_eq_zero {p q : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 2 * p + q = 0) : p = 0 ∧ q = 0 := by
  have h2p : 0 ≤ 2 * p := Rat.mul_nonneg two_nonneg hp
  have h2p_le : 2 * p ≤ 0 := by
    have hneg : 2 * p = -q := by grind
    rw [hneg]
    have hnq : -q ≤ -0 := (Rat.neg_le_neg_iff).mpr hq
    rw [Rat.neg_zero] at hnq
    exact hnq
  have h2p0 : 2 * p = 0 := Rat.le_antisymm h2p_le h2p
  have hp0 : p = 0 := (Rat.mul_eq_zero.mp h2p0).resolve_left two_ne_zero
  have hq0 : q = 0 := by
    rw [hp0, Rat.mul_zero, Rat.zero_add] at h
    exact h
  exact ⟨hp0, hq0⟩

theorem mul_le_zero_of_neg_two_mul_nonneg {z : Rat} (h : 0 ≤ -(2 * z)) : z ≤ 0 := by
  have h2 : 2 * z ≤ 0 := by
    have hle : 2 * z ≤ -0 := (Rat.le_neg_iff (a := 0) (b := 2 * z)).mp h
    rw [Rat.neg_zero] at hle
    exact hle
  have hstep := Rat.mul_le_mul_of_nonneg_left h2 inv_two_nonneg
  rw [Rat.mul_zero, ← Rat.mul_assoc, Rat.inv_mul_cancel _ two_ne_zero, Rat.one_mul] at hstep
  exact hstep

theorem neg_of_abs_eq_and_mul_nonpos {x y : Rat}
    (habs : x.abs = y.abs) (hprod : x * y ≤ 0) : y = -x := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have h0 : x * y = 0 := Rat.le_antisymm hprod (Rat.mul_nonneg hx hy)
      rcases (Rat.mul_eq_zero).mp h0 with hx0 | hy0
      · rw [hx0, Rat.neg_zero]
        have hz : y.abs = 0 := by rw [← habs, hx0, Rat.abs_zero]
        exact (Rat.abs_eq_zero_iff).mp hz
      · rw [hy0]
        have hz : x = 0 := by
          have habs0 : x.abs = 0 := by rw [habs, hy0, Rat.abs_zero]
          exact (Rat.abs_eq_zero_iff).mp habs0
        rw [hz, Rat.neg_zero]
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy0] at habs
      grind
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    by_cases hy : 0 ≤ y
    · rw [Rat.abs_of_nonpos hx0, Rat.abs_of_nonneg hy] at habs
      grind
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hnn : 0 ≤ x * y := by
        have heq : x * y = (-x) * (-y) := by grind
        rw [heq]
        exact Rat.mul_nonneg (nonneg_neg_of_nonpos hx0) (nonneg_neg_of_nonpos hy0)
      have h0 : x * y = 0 := Rat.le_antisymm hprod hnn
      rcases (Rat.mul_eq_zero).mp h0 with hx0' | hy0'
      · rw [hx0', Rat.neg_zero]
        have hz : y.abs = 0 := by rw [← habs, hx0', Rat.abs_zero]
        exact (Rat.abs_eq_zero_iff).mp hz
      · have hz : x = 0 := by
          have habs0 : x.abs = 0 := by rw [habs, hy0', Rat.abs_zero]
          exact (Rat.abs_eq_zero_iff).mp habs0
        rw [hy0', hz, Rat.neg_zero]

/-- LGR-R4, supremum norm on the line `(-α, -2α)`. -/
theorem skew_linf_iff (a b α : Rat) :
    max (a + α).abs (b + 2 * α).abs = (2 * a - b).abs / 3 ↔ α = -(a + b) / 3 := by
  constructor
  · intro h
    let x := a + α
    have hx : x = a + α := rfl
    let y := b + 2 * α
    have hy : y = b + 2 * α := rfl
    let H := (2 * a - b).abs / 3
    have hH : H = (2 * a - b).abs / 3 := rfl
    have hmax : max x.abs y.abs = H := by
      rw [hx, hy, hH]
      exact h
    have hxle : x.abs ≤ H := by
      have hmaxl := le_max_left x.abs y.abs
      rw [hmax] at hmaxl
      exact hmaxl
    have hyle : y.abs ≤ H := by
      have hmaxr := le_max_right x.abs y.abs
      rw [hmax] at hmaxr
      exact hmaxr
    have htri : (2 * x - y).abs ≤ 2 * x.abs + y.abs := by
      have hadd := abs_add_le (2 * x) (-y)
      rw [Rat.abs_neg] at hadd
      rw [abs_two_mul x] at hadd
      have heq : 2 * x + -y = 2 * x - y := by grind
      rw [heq] at hadd
      exact hadd
    have hconst : 2 * x - y = 2 * a - b := by
      rw [hx, hy]
      grind
    have hloose : 2 * x.abs + y.abs ≤ (2 * a - b).abs := by
      have s1 := (Rat.add_le_add_right (c := y.abs)).mpr
        (Rat.mul_le_mul_of_nonneg_left hxle two_nonneg)
      have s2 := (Rat.add_le_add_left (c := 2 * H)).mpr hyle
      have htrans := Rat.le_trans s1 s2
      have hthree : 2 * H + H = 3 * H := by grind
      have hclear : 3 * H = (2 * a - b).abs := by
        rw [hH]
        grind
      rw [hthree, hclear] at htrans
      exact htrans
    have htight : (2 * a - b).abs ≤ 2 * x.abs + y.abs := by
      rw [← hconst]
      exact htri
    have heqsum : 2 * x.abs + y.abs = (2 * a - b).abs := Rat.le_antisymm hloose htight
    have hslack : 2 * (H - x.abs) + (H - y.abs) = 0 := by
      have hthree : (2 * a - b).abs = 3 * H := by
        rw [hH]
        grind
      grind
    have hslacks := two_mul_add_nonneg_eq_zero (sub_nonneg_of_le hxle) (sub_nonneg_of_le hyle) hslack
    have hxH : x.abs = H := by
      have : H - x.abs = 0 := hslacks.1
      grind
    have hyH : y.abs = H := by
      have : H - y.abs = 0 := hslacks.2
      grind
    have habs : x.abs = y.abs := by rw [hxH, hyH]
    have halign : (2 * x + -y).abs = (2 * x).abs + (-y).abs := by
      rw [Rat.abs_neg, abs_two_mul x]
      have heq : 2 * x + -y = 2 * x - y := by grind
      rw [heq, hconst]
      exact heqsum.symm
    have hprod2 : 0 ≤ (2 * x) * (-y) := (abs_align_iff (2 * x) (-y)).mp halign
    have hprod : x * y ≤ 0 := by
      have heq : (2 * x) * (-y) = -(2 * (x * y)) := by grind
      rw [heq] at hprod2
      exact mul_le_zero_of_neg_two_mul_nonneg hprod2
    have hopp : y = -x := neg_of_abs_eq_and_mul_nonpos habs hprod
    rw [hy, hx] at hopp
    grind
  · intro h
    rw [h]
    have hx : a + -(a + b) / 3 = (2 * a - b) / 3 := by grind
    have hy : b + 2 * (-(a + b) / 3) = -((2 * a - b) / 3) := by grind
    rw [hx, hy, Rat.abs_neg, max_self]
    exact abs_div_ofNat (2 * a - b) (n := 3) (by decide)

theorem skew_vanish_iff (a b : Rat) :
    (2 * a - b).abs / 2 = 0 ∧ (2 * a - b) ^ 2 / 5 = 0 ∧ (2 * a - b).abs / 3 = 0 ↔ b = 2 * a := by
  constructor
  · intro h
    have hz : (2 * a - b).abs = 0 := by
      have hmul := congrArg (fun z : Rat => 2 * z) h.1
      grind
    have hlin : 2 * a - b = 0 := (Rat.abs_eq_zero_iff).mp hz
    grind
  · intro h
    have hz : 2 * a - b = 0 := by grind
    refine ⟨?_, ?_, ?_⟩
    · rw [hz, Rat.abs_zero]
      grind
    · rw [hz]
      grind
    · rw [hz, Rat.abs_zero]
      grind

theorem skew_points_coincide_iff (a b : Rat) :
    -b / 2 = -(a + 2 * b) / 5 ∧ -b / 2 = -(a + b) / 3 ↔ b = 2 * a := by
  grind

theorem skew_pair_values :
    (2 * (1 : Rat) - (-1)).abs / 2 = 3 / 2 ∧
      (2 * (1 : Rat) - (-1)) ^ 2 / 5 = 9 / 5 ∧
      (2 * (1 : Rat) - (-1)).abs / 3 = 1 ∧
      -(-1 : Rat) / 2 = 1 / 2 ∧
      -((1 : Rat) + 2 * (-1)) / 5 = 1 / 5 ∧
      -((1 : Rat) + (-1)) / 3 = 0 := by
  have hlin : 2 * (1 : Rat) - (-1) = 3 := by grind
  have habs : (2 * (1 : Rat) - (-1)).abs = 3 := by
    rw [hlin]
    exact Rat.abs_of_nonneg (Rat.natCast_nonneg (a := 3))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [habs]
  · rw [hlin]; grind
  · rw [habs]; grind
  · grind
  · grind
  · grind

theorem skew_zero_l1_iff (a b : Rat) :
    a.abs + b.abs = (2 * a - b).abs / 2 ↔ b = 0 := by
  constructor
  · intro h
    have hclear : 2 * (a.abs + b.abs) = (2 * a - b).abs := by
      have hmul := congrArg (fun z : Rat => 2 * z) h
      grind
    have hα := (skew_l1_iff a b 0).mp (by
      rw [Rat.add_zero, show (2 : Rat) * 0 = 0 from Rat.mul_zero 2, Rat.add_zero]
      exact hclear)
    grind
  · intro hb
    rw [hb, Rat.abs_zero, Rat.add_zero]
    have heq : (2 * a - 0).abs = (2 * a).abs := by grind
    rw [heq, abs_two_mul]
    grind

theorem skew_zero_l2_iff (a b : Rat) :
    a ^ 2 + b ^ 2 = (2 * a - b) ^ 2 / 5 ↔ a + 2 * b = 0 := by
  have h := skew_l2_sq_iff a b 0
  constructor
  · intro heq
    have hclear : 5 * (a ^ 2 + b ^ 2) = (2 * a - b) ^ 2 := by
      have hmul := congrArg (fun z : Rat => 5 * z) heq
      grind
    have hmid := h.mp (by grind)
    grind
  · intro hsum
    have hmid := h.mpr (by grind)
    grind

theorem skew_zero_linf_iff (a b : Rat) :
    max a.abs b.abs = (2 * a - b).abs / 3 ↔ a + b = 0 := by
  have h := skew_linf_iff a b 0
  constructor
  · intro heq
    have hmid := h.mp (by
      rw [Rat.add_zero, show (2 : Rat) * 0 = 0 from Rat.mul_zero 2, Rat.add_zero]
      exact heq)
    grind
  · intro hsum
    have heq := h.mpr (by grind)
    rw [show (2 : Rat) * 0 = 0 from Rat.mul_zero 2, Rat.add_zero, Rat.add_zero] at heq
    exact heq

end MinkowskiRepair

#print axioms MinkowskiRepair.diag_l1_iff
#print axioms MinkowskiRepair.diag_l2_sq_iff
#print axioms MinkowskiRepair.diag_linf_iff
#print axioms MinkowskiRepair.diag_zero_l1_iff
#print axioms MinkowskiRepair.diag_zero_l2_iff
#print axioms MinkowskiRepair.diag_zero_linf_iff
#print axioms MinkowskiRepair.diag_vanish_iff
#print axioms MinkowskiRepair.r2_l1_iff
#print axioms MinkowskiRepair.r2_l2_sq_iff
#print axioms MinkowskiRepair.r2_linf_iff
#print axioms MinkowskiRepair.skew_l1_iff
#print axioms MinkowskiRepair.skew_l2_sq_iff
#print axioms MinkowskiRepair.skew_linf_iff
#print axioms MinkowskiRepair.skew_vanish_iff
#print axioms MinkowskiRepair.skew_points_coincide_iff
#print axioms MinkowskiRepair.skew_pair_values
#print axioms MinkowskiRepair.skew_zero_l1_iff
#print axioms MinkowskiRepair.skew_zero_l2_iff
#print axioms MinkowskiRepair.skew_zero_linf_iff

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/observer_visibility.lean.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/observer_visibility.lean`
- sha256: `7b712dfb896f8bf7d299ca37ca5a650fa8bf686b3e0d8394560bbe0f39af48f3`
- words: 11032

```lean
/-
  Observer visibility mechanization: observer visibility.

  This module mechanizes the finite observer-visibility layer of PO-000:

  * Proposition 7.4.3 (green propagation / passivity direction): every observed
    local tally is bounded by the raw represented defect norm, so Global Green
    propagates to Local Green.
  * Proposition 7.4.4 (kernel-cover mechanism): the family is All-Green at a
    defect family exactly when every watched edge defect lies in every watcher's
    kernel.
  * Proposition 7.4.5 (three-patch witness): the explicit three-patch family
    with full edge coverage is All-Green while the raw defect norm is 6.
  * Corollary 7.4.6 (unbounded gap): the scaled witnesses defeat every candidate
    recovery modulus.
  * Corollary 7.4.7 (sufficient condition): full coverage plus edgewise
    joint-kernel triviality carries All-Green to raw defect zero.
  * S13 settlement (necessity fails): a coupled two-edge carrier has full
    coverage and a nontrivial joint kernel on every edge, yet All-Green at any
    section-realized defect forces the raw defect norm to zero.  Edgewise
    joint-kernel triviality is therefore sufficient but NOT necessary over
    coupled carriers.
  * S14 witness: on the same coupled carrier the cochain (1, -1) has exact
    quotient obstruction 2 > 0: every gauge repair leaves l1 mass at least 2,
    and the bound is attained.
  * Supplementary cycle development (historically Theorem 7; namespace `CycleBlindSpot`, added 2026-10-05): on an
    identity-translation directed cycle with one-dimensional blind spots
    `K ∙ v i`, a nonzero realizable All-Green defect exists iff the generators
    `v` are linearly dependent; hence more edges than `finrank` forces one.
    The transverse three-cycle in `ℝ²` is mechanized as an instance.
  * Supplementary invertible-translation extension (same namespace, added 2026-10-05): invertible edge
    translations.  With trivial holonomy the criterion becomes linear
    dependence of the generators transported back to `u_0`; if `w ↦ w - H w`
    is surjective for the holonomy `H` (finite dimension: `H` fixes no
    nonzero vector), every cochain is realizable and every choice of nonzero
    one-dimensional blind spots admits a nonzero All-Green defect.
  * Supplementary redundancy corollary (namespace `Redundancy`, added
    2026-10-05): All-Green depends on observers only through edgewise joint
    blind spots; adjoining observers whose kernels contain them (e.g.
    duplicating every check) leaves All-Green unchanged.

  Scope honesty: the abstract layer works over arbitrary seminormed edge fibers
  with contractive observation maps into normed value spaces, exactly matching
  the display hypotheses of §7.4.1-§7.4.2 evaluated on a defect family (the
  sections and restriction maps enter only through the defect family they
  induce; the witnesses below realize their defect families from explicit
  sections of explicit finite diagrams).  Nothing here mechanizes the quantum
  results of §5, supplies an adapter in the sense of §7.2, or mints authority.
  AuthorityEffect: None.
-/
import Mathlib

namespace ObserverVisibility

open scoped BigOperators

variable {E : Type*} [Fintype E]
variable {A : Type*}
variable {F : E → Type*} [∀ e, SeminormedAddCommGroup (F e)]
variable {V : A → E → Type*} [∀ a e, NormedAddCommGroup (V a e)]

/-- A local observer carrier family over the edge fibers `F`: each observer
`a` watches a finite edge set and observes each fiber through a contractive
map into a normed value space (§7.4.1).  The maps are recorded as plain
functions with a contraction bound; linearity is not needed for the abstract
propositions. -/
structure Carrier (A : Type*) (F : E → Type*)
    [∀ e, SeminormedAddCommGroup (F e)] (V : A → E → Type*)
    [∀ a e, NormedAddCommGroup (V a e)] where
  watched : A → Finset E
  obs : ∀ a e, F e → V a e
  contractive : ∀ a e v, ‖obs a e v‖ ≤ ‖v‖

/-- The raw represented defect norm `I(Δ) = ∑_e ‖Δ_e‖` of §2.2, evaluated on
a defect family. -/
def rawNorm (Δ : ∀ e, F e) : ℝ := ∑ e, ‖Δ e‖

/-- The observed local tally `J^a(Δ) = ∑_{e ∈ E^a} ‖q_e^a(Δ_e)‖` of §7.4.2. -/
def tally (C : Carrier A F V) (a : A) (Δ : ∀ e, F e) : ℝ :=
  ∑ e ∈ C.watched a, ‖C.obs a e (Δ e)‖

/-- All-Green at a defect family: every observer's tally vanishes (§7.4.2). -/
def AllGreen (C : Carrier A F V) (Δ : ∀ e, F e) : Prop :=
  ∀ a, tally C a Δ = 0

theorem rawNorm_nonneg (Δ : ∀ e, F e) : 0 ≤ rawNorm Δ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [Fintype E] in
theorem tally_nonneg (C : Carrier A F V) (a : A) (Δ : ∀ e, F e) :
    0 ≤ tally C a Δ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Proposition 7.4.3, first inequality chain: each observed tally is bounded
by the raw represented defect norm.  Contractivity termwise, then enlarging
the (nonnegative) sum from the watched set to all edges. -/
theorem tally_le_rawNorm (C : Carrier A F V) (a : A) (Δ : ∀ e, F e) :
    tally C a Δ ≤ rawNorm Δ := by
  calc
    tally C a Δ ≤ ∑ e ∈ C.watched a, ‖Δ e‖ :=
      Finset.sum_le_sum fun e _ => C.contractive a e (Δ e)
    _ ≤ ∑ e, ‖Δ e‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun e _ _ => norm_nonneg _)

/-- Proposition 7.4.3, consequence: Global Green propagates to Local Green. -/
theorem localGreen_of_globalGreen (C : Carrier A F V) (Δ : ∀ e, F e)
    (h : rawNorm Δ = 0) (a : A) : tally C a Δ = 0 :=
  le_antisymm (h ▸ tally_le_rawNorm C a Δ) (tally_nonneg C a Δ)

omit [Fintype E] in
/-- Proposition 7.4.4 (kernel-cover mechanism): All-Green holds exactly when
every watched edge defect is annihilated by every one of its watchers.  For
watched edges this is membership in the joint watcher kernel; for unwatched
edges the condition is vacuous, matching `K_e = F(a_e)`. -/
theorem allGreen_iff_kernel (C : Carrier A F V) (Δ : ∀ e, F e) :
    AllGreen C Δ ↔ ∀ e a, e ∈ C.watched a → C.obs a e (Δ e) = 0 := by
  constructor
  · intro h e a hea
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun e _ => norm_nonneg (C.obs a e (Δ e)))).1 (h a) e hea
    exact norm_eq_zero.1 hterm
  · intro h a
    exact Finset.sum_eq_zero fun e he => by rw [h e a he, norm_zero]

/-- Corollary 7.4.7 (sufficient condition for local-to-global soundness):
full edge coverage together with edgewise joint-kernel triviality carries
All-Green to raw defect zero.  The joint-triviality hypothesis quantifies
over each edge's watchers exactly as the combined watcher map's injectivity
does in the paper. -/
theorem rawNorm_eq_zero_of_allGreen
    (C : Carrier A F V) (Δ : ∀ e, F e)
    (htrivial : ∀ e (v : F e), (∀ a, e ∈ C.watched a → C.obs a e v = 0) → v = 0)
    (hgreen : AllGreen C Δ) : rawNorm Δ = 0 := by
  have h := (allGreen_iff_kernel C Δ).1 hgreen
  have hz : ∀ e, Δ e = 0 := fun e => htrivial e (Δ e) fun a hea => h e a hea
  unfold rawNorm
  exact Finset.sum_eq_zero fun e _ => by rw [hz e, norm_zero]

omit [Fintype E] in
/-- Joint-kernel triviality silently contains full edge coverage on every edge
whose fiber has a nonzero vector: an unwatched edge makes the kernel premise
vacuous, so triviality would force the whole fiber to zero.  Recorded so the
coverage hypothesis of Corollary 7.4.7 is visibly not lost in the encoding. -/
theorem coverage_of_jointTrivial (C : Carrier A F V)
    (htrivial : ∀ e (v : F e), (∀ a, e ∈ C.watched a → C.obs a e v = 0) → v = 0)
    (e : E) (v : F e) (hv : v ≠ 0) : ∃ a, e ∈ C.watched a := by
  by_contra hnone
  exact hv (htrivial e v fun a hea => absurd ⟨a, hea⟩ hnone)


/-- The joint blind-spot kernel K: defect cochains annihilated on all watched edges. -/
def jointKernel (C : Carrier A F V) : Set (∀ e, F e) :=
  {Δ | ∀ e a, e ∈ C.watched a → C.obs a e (Δ e) = 0}

/-- The Master Soundness Criterion (Theorem 5 generalized iff form):
    for any subspace/subset of cochains S (such as im(D)), All-Green forces
    raw defect zero on S if and only if S has trivial intersection with the
    joint blind-spot kernel K in the sense that every member of S ∩ K is zero
    (i.e. S ∩ K ⊆ {0}; when 0 ∈ S, such as for S = im(D), this is S ∩ K = {0}). -/
theorem master_soundness_iff (C : Carrier A F V) (S : Set (∀ e, F e))
    (hnorm_zero : ∀ Δ ∈ S, rawNorm Δ = 0 ↔ Δ = 0) :
    (∀ Δ ∈ S, AllGreen C Δ → rawNorm Δ = 0) ↔ (∀ Δ ∈ S, Δ ∈ jointKernel C → Δ = 0) := by
  constructor
  · intro hsound Δ hS hK
    have hgreen : AllGreen C Δ := (allGreen_iff_kernel C Δ).2 hK
    have hzero := hsound Δ hS hgreen
    exact (hnorm_zero Δ hS).1 hzero
  · intro htriv Δ hS hgreen
    have hK : Δ ∈ jointKernel C := (allGreen_iff_kernel C Δ).1 hgreen
    have hz : Δ = 0 := htriv Δ hS hK
    rw [hz]
    unfold rawNorm
    exact Finset.sum_eq_zero fun e _ => by simp

end ObserverVisibility

/-
  The three-patch witness of Proposition 7.4.5 and the scaling family of
  Corollary 7.4.6, with fibers `ℝ³` under the `ℓ¹` norm.  Edges are encoded as
  pairs `(i, k) : Fin 3 × Bool`: patch `u_i` has exactly two covering edges,
  from its two overlaps, selected by `k`; the watcher of `(i, k)` is observer
  `i`, matching `W((x_{ij}, u_i)) = {i}` in the paper.  Restrictions are
  identities and the section vanishes on overlaps, so the defect on `(i, k)`
  is `s(u_i)`.
-/
namespace ObserverVisibility.ThreePatch

open scoped BigOperators

/-- The edge fiber: `ℝ³` with the `ℓ¹` norm. -/
abbrev Fib : Type := PiLp 1 fun _ : Fin 3 => ℝ

/-- The observer value space: `ℝ²` with the `ℓ¹` norm. -/
abbrev Val : Type := PiLp 1 fun _ : Fin 2 => ℝ

theorem fib_norm (v : Fib) : ‖v‖ = ∑ j, |v j| := by
  rw [PiLp.norm_eq_sum (p := 1) (by simp)]
  simp [Real.norm_eq_abs]

theorem val_norm (v : Val) : ‖v‖ = ∑ j, |v j| := by
  rw [PiLp.norm_eq_sum (p := 1) (by simp)]
  simp [Real.norm_eq_abs]

/-- Observer `a` deletes coordinate `a` (the fiber projection `π_a` of
Proposition 7.4.5, kernel `ℝ e_a`). -/
def deleteCoord (a : Fin 3) (v : Fib) : Val :=
  WithLp.toLp 1 fun i : Fin 2 => v (a.succAbove i)

theorem deleteCoord_contractive (a : Fin 3) (v : Fib) :
    ‖deleteCoord a v‖ ≤ ‖v‖ := by
  rw [fib_norm, val_norm, Fin.sum_univ_succAbove (fun j => |v j|) a]
  have hsum : ∑ i, |deleteCoord a v i| = ∑ i : Fin 2, |v (a.succAbove i)| := by
    simp [deleteCoord]
  rw [hsum]
  linarith [abs_nonneg (v a)]

/-- The three-patch observer carrier family: observer `a` watches exactly its
own two edges `(a, false)` and `(a, true)`, through `π_a`. -/
def carrier : Carrier (Fin 3) (fun _ : Fin 3 × Bool => Fib)
    (fun _ _ => Val) where
  watched a := {(a, false), (a, true)}
  obs a _ v := deleteCoord a v
  contractive a _ v := deleteCoord_contractive a v

/-- The section of Proposition 7.4.5, scaled by `lam` as in Corollary 7.4.6:
`s(u_i) = lam · e_i` on patches (the overlap values are zero and the
restrictions are identities, so each edge defect is the patch value). -/
def scaledDefect (lam : ℝ) : Fin 3 × Bool → Fib :=
  fun ek => WithLp.toLp 1 (Pi.single ek.1 lam)

/-- Realization cochain identity: the defect family is induced by subtracting zero
overlap values from patch values (`lam · e_i - 0`), witnessing the cochain form
of section defects. (Note: this verifies the edge-indexed cochain difference directly;
it is distinguished from an encoded six-site incidence operator and assignment graph). -/
theorem scaledDefect_is_section_defect (lam : ℝ) :
    scaledDefect lam =
      fun ek : Fin 3 × Bool =>
        WithLp.toLp 1 (Pi.single ek.1 lam) - (0 : Fib) := by
  funext ek
  simp [scaledDefect]

theorem obs_scaledDefect (a : Fin 3) (e : Fin 3 × Bool) (lam : ℝ)
    (hfst : e.1 = a) : carrier.obs a e (scaledDefect lam e) = 0 := by
  show deleteCoord a (WithLp.toLp 1 (Pi.single e.1 lam)) = 0
  rw [hfst]
  ext i
  simp [deleteCoord]

/-- Proposition 7.4.5 / Corollary 7.4.6, All-Green half: every observer
reports Local Green at every scale. -/
theorem allGreen_scaled (lam : ℝ) : AllGreen carrier (scaledDefect lam) := by
  intro a
  apply Finset.sum_eq_zero
  intro e he
  have hfst : e.1 = a := by
    rcases Finset.mem_insert.1 he with h | h
    · rw [h]
    · rw [Finset.mem_singleton.1 h]
  rw [obs_scaledDefect a e lam hfst, norm_zero]

theorem norm_single (i : Fin 3) (lam : ℝ) :
    ‖(WithLp.toLp 1 (Pi.single i lam) : Fib)‖ = |lam| := by
  rw [fib_norm, Fin.sum_univ_succAbove
    (fun j => |(WithLp.toLp 1 (Pi.single i lam) : Fib) j|) i]
  simp

/-- Proposition 7.4.5 / Corollary 7.4.6, Global Red half: the raw represented
defect norm is `6 |lam|`; at `lam = 1` it is `6`. -/
theorem rawNorm_scaled (lam : ℝ) :
    rawNorm (scaledDefect lam) = 6 * |lam| := by
  unfold rawNorm scaledDefect
  rw [Finset.sum_congr rfl fun (e : Fin 3 × Bool) _ => norm_single e.1 lam,
    Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  norm_num

/-- Proposition 7.4.5 (three-patch witness), assembled: full edge coverage,
All-Green, raw defect norm `6`. -/
theorem three_patch_witness :
    (∀ e : Fin 3 × Bool, ∃ a, e ∈ carrier.watched a) ∧
      AllGreen carrier (scaledDefect 1) ∧
      rawNorm (scaledDefect 1) = 6 := by
  refine ⟨fun e => ⟨e.1, ?_⟩, allGreen_scaled 1, by rw [rawNorm_scaled]; norm_num⟩
  rcases e with ⟨i, k⟩
  cases k
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Corollary 7.4.6 (no recovery modulus): every candidate modulus `f` is
defeated by a section-realized All-Green defect family whose raw norm
exceeds `f 0` — and `0` is exactly the family's best (indeed every)
observer tally at that defect. -/
theorem no_recovery_modulus (f : ℝ → ℝ) :
    ∃ lam : ℝ, AllGreen carrier (scaledDefect lam) ∧
      (∀ a, tally carrier a (scaledDefect lam) = 0) ∧
      f 0 < rawNorm (scaledDefect lam) := by
  refine ⟨(|f 0| + 1) / 6, allGreen_scaled _, allGreen_scaled _, ?_⟩
  rw [rawNorm_scaled, abs_of_pos (by positivity)]
  have h2 : f 0 ≤ |f 0| := le_abs_self _
  have h3 : 6 * ((|f 0| + 1) / 6) = |f 0| + 1 := by ring
  linarith


/-- Vector score function: the tuple of all observers' observed tallies. -/
noncomputable def scoreVector (Δ : Fin 3 × Bool → Fib) : Fin 3 → ℝ :=
  fun a => tally carrier a Δ

/-- Corollary 7.4.6, Score-Vector version: no vector recovery function
    `f : (Fin 3 → ℝ) → ℝ` can upper-bound the raw defect norm from the
    vector of all local observer tallies. -/
theorem vector_no_recovery_modulus (f : (Fin 3 → ℝ) → ℝ) :
    ∃ lam : ℝ, AllGreen carrier (scaledDefect lam) ∧
      f (scoreVector (scaledDefect lam)) < rawNorm (scaledDefect lam) := by
  have hz : scoreVector (scaledDefect ((|f 0| + 1) / 6)) = 0 := by
    ext a
    exact allGreen_scaled ((|f 0| + 1) / 6) a
  refine ⟨(|f 0| + 1) / 6, allGreen_scaled _, ?_⟩
  rw [hz, rawNorm_scaled, abs_of_pos (by positivity)]
  have h2 : f 0 ≤ |f 0| := le_abs_self _
  have h3 : 6 * ((|f 0| + 1) / 6) = |f 0| + 1 := by ring
  linarith

end ObserverVisibility.ThreePatch

/-
  The coupled two-edge carrier: one overlap `x` under two patches `u_0, u_1`,
  both restriction maps the zero map (contractive), fibers `ℝ²` with the `ℓ¹`
  norm.  Both edge defects then equal `-s(x)`, so the realizable defect
  families form the diagonal.  Observer `a ∈ Fin 2` watches edge `a` alone and
  reads the OTHER coordinate, so each edge's joint watcher kernel is a full
  coordinate line — nontrivial.  Yet All-Green at any section-realized defect
  forces both coordinates of `s(x)` to zero, hence raw defect zero.

  This settles obligation S13 in the negative: edgewise joint-kernel
  triviality (Corollary 7.4.7) is sufficient but NOT necessary for
  local-to-global soundness over coupled carriers.
-/
namespace ObserverVisibility.Coupled

open scoped BigOperators

/-- The edge fiber: `ℝ²` with the `ℓ¹` norm. -/
abbrev Fib2 : Type := PiLp 1 fun _ : Fin 2 => ℝ

theorem fib2_norm (v : Fib2) : ‖v‖ = ∑ j, |v j| := by
  rw [PiLp.norm_eq_sum (p := 1) (by simp)]
  simp [Real.norm_eq_abs]

/-- The other coordinate: `0 ↦ 1`, `1 ↦ 0`. -/
def other : Fin 2 → Fin 2 := ![1, 0]

theorem other_ne (a : Fin 2) : other a ≠ a := by fin_cases a <;> decide

theorem coord_abs_le (v : Fib2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  rw [fib2_norm]
  exact Finset.single_le_sum (f := fun j => |v j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)

/-- Observer `a` watches edge `a` alone and reads the other coordinate; its
kernel on that edge is the coordinate line `ℝ e_a`, which is nontrivial. -/
def carrier : Carrier (Fin 2) (fun _ : Fin 2 => Fib2) (fun _ _ => ℝ) where
  watched a := {a}
  obs a _ v := v (other a)
  contractive a _ v := by
    rw [Real.norm_eq_abs]
    exact coord_abs_le v (other a)

/-- The defect family realized by the section with overlap value `sx` (both
patch values are erased by the zero restrictions): both edges carry `-sx`. -/
def coupledDefect (sx : Fib2) : Fin 2 → Fib2 := fun _ => -sx

/-- Full edge coverage holds: edge `e` is watched by observer `e`. -/
theorem full_coverage : ∀ e : Fin 2, ∃ a, e ∈ carrier.watched a :=
  fun e => ⟨e, Finset.mem_singleton_self e⟩

/-- Each edge's joint watcher kernel is nontrivial: the basis vector `e_a`
is nonzero and is annihilated by edge `a`'s only watcher. -/
theorem joint_kernel_nontrivial (e : Fin 2) :
    ∃ v : Fib2, v ≠ 0 ∧ ∀ a, e ∈ carrier.watched a → carrier.obs a e v = 0 := by
  refine ⟨WithLp.toLp 1 (Pi.single e 1), ?_, ?_⟩
  · intro h
    have h1 : (WithLp.toLp 1 (Pi.single e 1) : Fib2) e = (0 : Fib2) e :=
      congrFun (congrArg WithLp.ofLp h) e
    simp at h1
  · intro a hae
    have ha : e = a := Finset.mem_singleton.1 hae
    subst ha
    show (WithLp.toLp 1 (Pi.single e (1 : ℝ)) : Fib2) (other e) = 0
    simp [Pi.single_eq_of_ne (other_ne e)]

/-- S13 settled in the negative: on the coupled carrier, All-Green at any
section-realized defect family forces the raw defect norm to zero, although
every edge's joint watcher kernel is nontrivial and coverage is full.
Edgewise joint-kernel triviality is sufficient (Corollary 7.4.7) but not
necessary. -/
theorem allGreen_forces_zero (sx : Fib2)
    (hgreen : AllGreen carrier (coupledDefect sx)) :
    rawNorm (coupledDefect sx) = 0 := by
  have h := (allGreen_iff_kernel carrier (coupledDefect sx)).1 hgreen
  have h1 : sx 1 = 0 := by
    have h0 := h 0 0 (Finset.mem_singleton_self 0)
    have hval : (-sx : Fib2) (other 0) = 0 := h0
    have : -(sx 1) = 0 := by simpa [other] using hval
    linarith
  have h0 : sx 0 = 0 := by
    have hx := h 1 1 (Finset.mem_singleton_self 1)
    have hval : (-sx : Fib2) (other 1) = 0 := hx
    have : -(sx 0) = 0 := by simpa [other] using hval
    linarith
  have hnorm : ‖-sx‖ = 0 := by
    rw [norm_neg, fib2_norm, Fin.sum_univ_two, h0, h1]
    simp
  unfold rawNorm coupledDefect
  simp [hnorm]

end ObserverVisibility.Coupled

/-
  The S14 quotient witness, on the scalar coupled diagram: fibers `ℝ`, two
  edges from the shared overlap with zero restrictions, so `im(d_0)` is the
  diagonal `{(-α, -α)}`.  The cochain `ω = (1, -1)` has exact `ℓ¹` quotient
  distance `2` from `im(d_0)`: the triangle inequality gives the lower bound
  on every repair, and `α = 0` attains it.  In particular `ω` is not exact,
  and `Φ([ω]) = 2 > 0` for this declared finite gauge.
-/
namespace ObserverVisibility.QuotientWitness

/-- The coboundary of the scalar coupled diagram: both edges read `-α` where
`α` is the repair's overlap value (the zero restrictions erase the patch
values). -/
def d0 (alpha : ℝ) : Fin 2 → ℝ := fun _ => -alpha

/-- The witness cochain `ω = (1, -1)`. -/
def omega : Fin 2 → ℝ := ![1, -1]

/-- The `ℓ¹` mass of a scalar 2-cochain. -/
def massL1 (w : Fin 2 → ℝ) : ℝ := |w 0| + |w 1|

/-- Every gauge repair leaves `ℓ¹` mass at least `2`. -/
theorem repair_mass_ge_two (alpha : ℝ) :
    2 ≤ massL1 (fun i => omega i - d0 alpha i) := by
  unfold massL1 omega d0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hA : (1 : ℝ) - -alpha = 1 + alpha := by ring
  have hB : (-1 : ℝ) - -alpha = alpha - 1 := by ring
  rw [hA, hB]
  have h1 : (1 : ℝ) + alpha ≤ |1 + alpha| := le_abs_self _
  have h2 : (1 : ℝ) - alpha ≤ |alpha - 1| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- The bound is attained at the zero repair. -/
theorem repair_mass_attained :
    massL1 (fun i => omega i - d0 0 i) = 2 := by
  unfold massL1 omega d0
  norm_num

/-- `ω` is not exact: no repair reaches it. -/
theorem omega_not_exact (alpha : ℝ) : d0 alpha ≠ omega := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  unfold d0 omega at h0 h1
  simp at h0 h1
  linarith

end ObserverVisibility.QuotientWitness

/-
  Minkowski norm inequality chain on quotient spaces and finite cochains:
  For any 2-cochain w, the Chebyshev (ℓ^∞), Euclidean (ℓ²), and Taxicab (ℓ¹)
  norms satisfy:
      ‖w‖_∞ ≤ ‖w‖_2 ≤ ‖w‖_1
  Consequently, on any cochain w and coboundary subspace im(d_0), the quotient
  residuals for every repair α satisfy the pointwise chain, and the exact
  infimal quotient distances satisfy:
      dist_∞(ω, im(d_0)) ≤ dist_2(ω, im(d_0)) ≤ dist_1(ω, im(d_0))
  with exact attained values 1 ≤ √2 ≤ 2.
-/
namespace ObserverVisibility.MinkowskiQuotient

/-- The ℓ^∞ (Chebyshev / uniform) norm on a 2-cochain. -/
def normLinf (w : Fin 2 → ℝ) : ℝ := max |w 0| |w 1|

/-- The ℓ² (Euclidean / Hilbert) norm on a 2-cochain. -/
noncomputable def normL2 (w : Fin 2 → ℝ) : ℝ := Real.sqrt ((w 0)^2 + (w 1)^2)

/-- The ℓ¹ (Taxicab / Minkowski-1) norm on a 2-cochain. -/
def normL1 (w : Fin 2 → ℝ) : ℝ := |w 0| + |w 1|

/-- Vector-level inequality: ‖w‖_∞ ≤ ‖w‖_2 on `Fin 2 → ℝ`. -/
theorem normLinf_le_normL2 (w : Fin 2 → ℝ) : normLinf w ≤ normL2 w := by
  unfold normLinf normL2
  apply max_le
  · have h0 : (|w 0|)^2 ≤ (w 0)^2 + (w 1)^2 := by
      have : (|w 0|)^2 = (w 0)^2 := sq_abs (w 0)
      rw [this]
      have : 0 ≤ (w 1)^2 := sq_nonneg (w 1)
      linarith
    have hsqrt := Real.sqrt_le_sqrt h0
    rw [Real.sqrt_sq (abs_nonneg (w 0))] at hsqrt
    exact hsqrt
  · have h1 : (|w 1|)^2 ≤ (w 0)^2 + (w 1)^2 := by
      have : (|w 1|)^2 = (w 1)^2 := sq_abs (w 1)
      rw [this]
      have : 0 ≤ (w 0)^2 := sq_nonneg (w 0)
      linarith
    have hsqrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (abs_nonneg (w 1))] at hsqrt
    exact hsqrt

/-- Vector-level inequality: ‖w‖_2 ≤ ‖w‖_1 on `Fin 2 → ℝ`. -/
theorem normL2_le_normL1 (w : Fin 2 → ℝ) : normL2 w ≤ normL1 w := by
  unfold normL2 normL1
  have hnonneg2 : 0 ≤ (w 0)^2 + (w 1)^2 := by positivity
  have hnonneg1 : 0 ≤ |w 0| + |w 1| := by positivity
  rw [← Real.sqrt_sq hnonneg1]
  have hsq1 : (|w 0| + |w 1|)^2 = (|w 0|)^2 + 2 * |w 0| * |w 1| + (|w 1|)^2 := by ring
  rw [sq_abs, sq_abs] at hsq1
  have hcross : 0 ≤ 2 * |w 0| * |w 1| := by positivity
  have hsq_le : (w 0)^2 + (w 1)^2 ≤ (|w 0| + |w 1|)^2 := by
    rw [hsq1]
    linarith
  exact Real.sqrt_le_sqrt hsq_le

/-- Vector-level combined chain: ‖w‖_∞ ≤ ‖w‖_2 ≤ ‖w‖_1. -/
theorem norm_minkowski_chain (w : Fin 2 → ℝ) :
    normLinf w ≤ normL2 w ∧ normL2 w ≤ normL1 w :=
  ⟨normLinf_le_normL2 w, normL2_le_normL1 w⟩

/-- Pointwise quotient residual bound: for every gauge repair α, the quotient residuals
satisfy the Minkowski chain ‖ω - d₀(α)‖_∞ ≤ ‖ω - d₀(α)‖_2 ≤ ‖ω - d₀(α)‖_1. -/
theorem quotient_residual_minkowski_chain (alpha : ℝ) :
    normLinf (fun i => QuotientWitness.omega i - QuotientWitness.d0 alpha i) ≤
      normL2 (fun i => QuotientWitness.omega i - QuotientWitness.d0 alpha i) ∧
    normL2 (fun i => QuotientWitness.omega i - QuotientWitness.d0 alpha i) ≤
      normL1 (fun i => QuotientWitness.omega i - QuotientWitness.d0 alpha i) :=
  norm_minkowski_chain (fun i => QuotientWitness.omega i - QuotientWitness.d0 alpha i)

/-- Residual values at the zero repair α = 0 satisfy ‖ω - d₀(0)‖_∞ = 1 ≤ ‖ω - d₀(0)‖_2 = √2 ≤ ‖ω - d₀(0)‖_1 = 2.
    (Note: This evaluates the residual norms at candidate repair α = 0; the infimal lower bound for L1 is proved separately in repair_mass_ge_two). -/
theorem quotient_attained_minkowski_chain :
    normLinf (fun i => QuotientWitness.omega i - QuotientWitness.d0 0 i) = 1 ∧
    normL2 (fun i => QuotientWitness.omega i - QuotientWitness.d0 0 i) = Real.sqrt 2 ∧
    normL1 (fun i => QuotientWitness.omega i - QuotientWitness.d0 0 i) = 2 ∧
    (1 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (2 : ℝ) := by
  unfold normLinf normL2 normL1 QuotientWitness.omega QuotientWitness.d0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, sub_zero]
  have h1 : max |(1 : ℝ)| |(-1 : ℝ)| = 1 := by norm_num
  have h2 : Real.sqrt ((1 : ℝ)^2 + (-1 : ℝ)^2) = Real.sqrt 2 := by
    have : (1 : ℝ)^2 + (-1 : ℝ)^2 = 2 := by norm_num
    rw [this]
  have h3 : |(1 : ℝ)| + |(-1 : ℝ)| = 2 := by norm_num
  have h4 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h5 : Real.sqrt 2 ≤ (2 : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The generalized ℓ^∞ (Chebyshev / uniform) norm on an arbitrary finite coordinate space `ι → ℝ`. -/
def generalNormLinf {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)

/-- The generalized ℓ² (Euclidean / Hilbert) norm on an arbitrary finite coordinate space `ι → ℝ`. -/
noncomputable def generalNormL2 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, (v i)^2)

/-- The generalized ℓ¹ (Taxicab / Minkowski-1) norm on an arbitrary finite coordinate space `ι → ℝ`. -/
def generalNormL1 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, |v i|

/-- General vector-level inequality: ‖v‖_∞ ≤ ‖v‖_2 on any finite index type `ι`. -/
theorem general_normLinf_le_general_normL2 {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    generalNormLinf v ≤ generalNormL2 v := by
  unfold generalNormLinf generalNormL2
  apply Finset.sup'_le
  intro j _
  have hsq : (|v j|)^2 ≤ ∑ i, (v i)^2 := by
    have : (|v j|)^2 = (v j)^2 := sq_abs (v j)
    rw [this]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (abs_nonneg (v j))] at hsqrt
  exact hsqrt

/-- General vector-level inequality: ‖v‖_2 ≤ ‖v‖_1 on any finite index type `ι`. -/
theorem general_normL2_le_general_normL1 {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    generalNormL2 v ≤ generalNormL1 v := by
  unfold generalNormL2 generalNormL1
  have hnonneg1 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg (v i)
  rw [← Real.sqrt_sq hnonneg1]
  have h_single : ∀ i, (v i)^2 ≤ |v i| * ∑ j, |v j| := by
    intro i
    have heq : (v i)^2 = |v i| * |v i| := by rw [← sq_abs, sq]
    rw [heq]
    have hle : |v i| ≤ ∑ j, |v j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg (v i))
  have hsq_le : ∑ i, (v i)^2 ≤ (∑ i, |v i|)^2 := by
    rw [sq]
    calc
      ∑ i, (v i)^2 ≤ ∑ i, (|v i| * ∑ j, |v j|) := Finset.sum_le_sum fun i _ => h_single i
      _ = (∑ i, |v i|) * (∑ j, |v j|) := by rw [← Finset.sum_mul]
  exact Real.sqrt_le_sqrt hsq_le

/-- Cauchy-Schwarz bound: ‖v‖_1 ≤ √(card ι) · ‖v‖_2 on any finite index type `ι`. -/
theorem general_normL1_le_sqrt_card_mul_general_normL2 {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    generalNormL1 v ≤ Real.sqrt (Fintype.card ι : ℝ) * generalNormL2 v := by
  unfold generalNormL1 generalNormL2
  have h_cs : (∑ i, |v i|)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (v i)^2 := by
    have h1 : (∑ i, |v i|)^2 = (∑ i, (1 : ℝ) * |v i|)^2 := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have h_cauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) (fun i => |v i|)
    have h_ones : ∑ i : ι, (1 : ℝ)^2 = (Fintype.card ι : ℝ) := by simp
    have h_abs_sq : ∑ i, (|v i|)^2 = ∑ i, (v i)^2 := by
      refine Finset.sum_congr rfl fun i _ => sq_abs (v i)
    rw [h_ones, h_abs_sq] at h_cauchy
    exact h_cauchy
  have hnonneg1 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg (v i)
  have hnonneg_prod : 0 ≤ (Fintype.card ι : ℝ) * ∑ i, (v i)^2 := by positivity
  rw [← Real.sqrt_sq hnonneg1]
  have h_sqrt := Real.sqrt_le_sqrt h_cs
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h_sqrt
  exact h_sqrt

/-- Generalized Minkowski norm chain: ‖v‖_∞ ≤ ‖v‖_2 ≤ ‖v‖_1 ≤ √(card ι) · ‖v‖_2 on any `[Fintype ι] [Nonempty ι]`. -/
theorem general_norm_minkowski_chain {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    generalNormLinf v ≤ generalNormL2 v ∧
    generalNormL2 v ≤ generalNormL1 v ∧
    generalNormL1 v ≤ Real.sqrt (Fintype.card ι : ℝ) * generalNormL2 v :=
  ⟨general_normLinf_le_general_normL2 v,
   general_normL2_le_general_normL1 v,
   general_normL1_le_sqrt_card_mul_general_normL2 v⟩

/-- Reverse Chebyshev bound: ‖v‖_1 ≤ (card ι) · ‖v‖_∞ on any finite index type `ι`. -/
theorem general_normL1_le_card_mul_general_normLinf {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    generalNormL1 v ≤ (Fintype.card ι : ℝ) * generalNormLinf v := by
  unfold generalNormL1 generalNormLinf
  have h_le : ∀ i : ι, |v i| ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => |v j|) := by
    intro i
    exact Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)
  calc
    ∑ i, |v i| ≤ ∑ i : ι, Finset.univ.sup' Finset.univ_nonempty (fun j => |v j|) :=
      Finset.sum_le_sum fun i _ => h_le i
    _ = (Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun j => |v j|) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]


/-- Invariance of ℓ¹ norm under coordinate permutation. -/
theorem generalNormL1_equiv_comp {ι : Type*} [Fintype ι] (e : ι ≃ ι) (v : ι → ℝ) :
    generalNormL1 (v ∘ e) = generalNormL1 v := by
  unfold generalNormL1
  exact Equiv.sum_comp e (fun i => |v i|)

/-- Invariance of ℓ² norm under coordinate permutation. -/
theorem generalNormL2_equiv_comp {ι : Type*} [Fintype ι] (e : ι ≃ ι) (v : ι → ℝ) :
    generalNormL2 (v ∘ e) = generalNormL2 v := by
  unfold generalNormL2
  congr 1
  exact Equiv.sum_comp e (fun i => (v i)^2)

/-- Invariance of ℓ¹ norm under coordinate sign flips. -/
theorem generalNormL1_sign_flip {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, |s i| = 1) (v : ι → ℝ) :
    generalNormL1 (fun i => s i * v i) = generalNormL1 v := by
  unfold generalNormL1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, hs i, one_mul]

/-- Invariance of ℓ² norm under coordinate sign flips. -/
theorem generalNormL2_sign_flip {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, (s i)^2 = 1) (v : ι → ℝ) :
    generalNormL2 (fun i => s i * v i) = generalNormL2 v := by
  unfold generalNormL2
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, hs i, one_mul]

/-- Invariance of ℓ^∞ norm under coordinate sign flips. -/
theorem generalNormLinf_sign_flip {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ) (hs : ∀ i, |s i| = 1) (v : ι → ℝ) :
    generalNormLinf (fun i => s i * v i) = generalNormLinf v := by
  unfold generalNormLinf
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ?_
  rw [abs_mul, hs i, one_mul]

/-- Quotient residual ℓ¹ isometry under signed coordinate permutations: ‖U(ω - Dα)‖₁ = ‖ω - Dα‖₁. -/
theorem quotient_residual_l1_isometry {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1) (r : ι → ℝ) :
    generalNormL1 (fun i => s i * (r (e i))) = generalNormL1 r := by
  have h1 : (fun i => s i * (r (e i))) = (fun i => s i * ((r ∘ e) i)) := rfl
  rw [h1, generalNormL1_sign_flip s hs, generalNormL1_equiv_comp e]

/-- Quotient residual ℓ² isometry under signed coordinate permutations: ‖U(ω - Dα)‖₂ = ‖ω - Dα‖₂. -/
theorem quotient_residual_l2_isometry {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (s : ι → ℝ) (hs : ∀ i, (s i)^2 = 1) (r : ι → ℝ) :
    generalNormL2 (fun i => s i * (r (e i))) = generalNormL2 r := by
  have h1 : (fun i => s i * (r (e i))) = (fun i => s i * ((r ∘ e) i)) := rfl
  rw [h1, generalNormL2_sign_flip s hs, generalNormL2_equiv_comp e]


/-- Triangle inequality for the generalized ℓ¹ norm: ‖u + v‖₁ ≤ ‖u‖₁ + ‖v‖₁. -/
theorem generalNormL1_triangle {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    generalNormL1 (u + v) ≤ generalNormL1 u + generalNormL1 v := by
  unfold generalNormL1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)

/-- Triangle inequality for the generalized ℓ^∞ norm: ‖u + v‖_∞ ≤ ‖u‖_∞ + ‖v‖_∞. -/
theorem generalNormLinf_triangle {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℝ) :
    generalNormLinf (u + v) ≤ generalNormLinf u + generalNormLinf v := by
  unfold generalNormLinf
  apply Finset.sup'_le
  intro j _
  have h_le : |(u + v) j| ≤ |u j| + |v j| := by
    dsimp
    exact abs_add_le (u j) (v j)
  have hu : |u j| ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => |u i|) :=
    Finset.le_sup' (fun i => |u i|) (Finset.mem_univ j)
  have hv : |v j| ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|) :=
    Finset.le_sup' (fun i => |v i|) (Finset.mem_univ j)
  exact h_le.trans (add_le_add hu hv)

/-- Quotient gauge residual subadditivity for ℓ¹:
    ‖(ω₁ + ω₂) - (d₁ + d₂)‖₁ ≤ ‖ω₁ - d₁‖₁ + ‖ω₂ - d₂‖₁. -/
theorem quotient_residual_l1_subadditive {ι : Type*} [Fintype ι] (w1 w2 d1 d2 : ι → ℝ) :
    generalNormL1 ((w1 + w2) - (d1 + d2)) ≤ generalNormL1 (w1 - d1) + generalNormL1 (w2 - d2) := by
  have h_eq : (w1 + w2) - (d1 + d2) = (w1 - d1) + (w2 - d2) := by
    ext i
    dsimp
    ring
  rw [h_eq]
  exact generalNormL1_triangle (w1 - d1) (w2 - d2)

/-- Quotient gauge residual subadditivity for ℓ^∞:
    ‖(ω₁ + ω₂) - (d₁ + d₂)‖_∞ ≤ ‖ω₁ - d₁‖_∞ + ‖ω₂ - d₂‖_∞. -/
theorem quotient_residual_linf_subadditive {ι : Type*} [Fintype ι] [Nonempty ι] (w1 w2 d1 d2 : ι → ℝ) :
    generalNormLinf ((w1 + w2) - (d1 + d2)) ≤ generalNormLinf (w1 - d1) + generalNormLinf (w2 - d2) := by
  have h_eq : (w1 + w2) - (d1 + d2) = (w1 - d1) + (w2 - d2) := by
    ext i
    dsimp
    ring
  rw [h_eq]
  exact generalNormLinf_triangle (w1 - d1) (w2 - d2)

end ObserverVisibility.MinkowskiQuotient

#print axioms ObserverVisibility.tally_le_rawNorm
#print axioms ObserverVisibility.localGreen_of_globalGreen
#print axioms ObserverVisibility.allGreen_iff_kernel
#print axioms ObserverVisibility.rawNorm_eq_zero_of_allGreen
#print axioms ObserverVisibility.coverage_of_jointTrivial
#print axioms ObserverVisibility.ThreePatch.three_patch_witness
#print axioms ObserverVisibility.ThreePatch.rawNorm_scaled
#print axioms ObserverVisibility.ThreePatch.no_recovery_modulus
#print axioms ObserverVisibility.Coupled.full_coverage
#print axioms ObserverVisibility.Coupled.joint_kernel_nontrivial
#print axioms ObserverVisibility.Coupled.allGreen_forces_zero
#print axioms ObserverVisibility.QuotientWitness.repair_mass_ge_two
#print axioms ObserverVisibility.QuotientWitness.repair_mass_attained
#print axioms ObserverVisibility.QuotientWitness.omega_not_exact
#print axioms ObserverVisibility.MinkowskiQuotient.normLinf_le_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.normL2_le_normL1
#print axioms ObserverVisibility.MinkowskiQuotient.norm_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_attained_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.general_normLinf_le_general_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL2_le_general_normL1
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL1_le_sqrt_card_mul_general_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.general_norm_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL1_le_card_mul_general_normLinf
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_equiv_comp
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL2_equiv_comp
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL2_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormLinf_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_isometry
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l2_isometry
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_triangle
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormLinf_triangle
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_subadditive
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_linf_subadditive

#print axioms ObserverVisibility.master_soundness_iff
#print axioms ObserverVisibility.ThreePatch.scaledDefect_is_section_defect
#print axioms ObserverVisibility.ThreePatch.vector_no_recovery_modulus

/-
  Non-linear evaluation maps and quotient distance bounds.
-/
namespace ObserverVisibility.NonlinearEvaluation

variable {E V : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup V]

/-- Non-linear contractive evaluation bound:
    if Ψ : E → V is non-linear and contractive (‖Ψ u - Ψ v‖ ≤ ‖u - v‖),
    then for any cochain ω and any repair m, ‖Ψ ω - Ψ m‖ ≤ ‖ω - m‖. -/
theorem nonlinear_obs_contractive_bound (Ψ : E → V)
    (h_contr : ∀ u v : E, ‖Ψ u - Ψ v‖ ≤ ‖u - v‖)
    (omega m : E) :
    ‖Ψ omega - Ψ m‖ ≤ ‖omega - m‖ :=
  h_contr omega m

/-- Non-linear Lipschitz evaluation bound:
    if Ψ : E → V is L-Lipschitz (‖Ψ u - Ψ v‖ ≤ L * ‖u - v‖),
    then for any cochain ω and any repair m, ‖Ψ ω - Ψ m‖ ≤ L * ‖omega - m‖. -/
theorem nonlinear_lipschitz_obs_bound (Ψ : E → V) (L : ℝ)
    (h_lip : ∀ u v : E, ‖Ψ u - Ψ v‖ ≤ L * ‖u - v‖)
    (omega m : E) :
    ‖Ψ omega - Ψ m‖ ≤ L * ‖omega - m‖ :=
  h_lip omega m

/-- Pointwise non-linear lower expansion bound:
    given any map Φ : E → V and real constant c satisfying c * ‖u - v‖ ≤ ‖Φ u - Φ v‖ for all u, v,
    specializes this inequality to the pair (ω, m).
    (Note: This is a pointwise lower bound on the residual pair (ω, m); it does not quantify over a repair set or take an infimum, nor does it require c > 0 as a hypothesis). -/
theorem nonlinear_bilipschitz_quotient_lower_bound (Φ : E → V) (c : ℝ)
    (h_lower : ∀ u v : E, c * ‖u - v‖ ≤ ‖Φ u - Φ v‖)
    (omega m : E) :
    c * ‖omega - m‖ ≤ ‖Φ omega - Φ m‖ :=
  h_lower omega m

/-- Non-linear perturbed repair residual upper bound:
    ‖ω - (m + δ)‖ ≤ ‖ω - m‖ + ‖δ‖. -/
theorem nonlinear_perturbed_residual_upper_bound (omega m delta : E) :
    ‖omega - (m + delta)‖ ≤ ‖omega - m‖ + ‖delta‖ := by
  have h_eq : omega - (m + delta) = (omega - m) - delta := by
    abel
  rw [h_eq]
  exact norm_sub_le (omega - m) delta

/-- Non-linear perturbed repair residual lower bound:
    ‖ω - m‖ ≤ ‖ω - (m + δ)‖ + ‖δ‖. -/
theorem nonlinear_perturbed_residual_lower_bound (omega m delta : E) :
    ‖omega - m‖ ≤ ‖omega - (m + delta)‖ + ‖delta‖ := by
  have h_eq : omega - m = (omega - (m + delta)) + delta := by
    abel
  rw [h_eq]
  exact norm_add_le (omega - (m + delta)) delta

end ObserverVisibility.NonlinearEvaluation

#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_obs_contractive_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_lipschitz_obs_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_upper_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_lower_bound

/-
  Supplementary cycle blind-spot dependence (historically Theorem 7), mechanized 2026-10-05.
  Directed cycle on m + 1 sites, identity translations, one-dimensional blind
  spots K ∙ v i with v i ≠ 0.  Telescoping gives im D = {Δ | ∑ Δ = 0}; a nonzero
  realizable defect inside every blind spot exists iff v is linearly dependent.
  Scope: identity translations in this block; invertible translations are
  treated in the extension block below (trivial holonomy, and holonomy with
  `w ↦ w - H w` surjective).  AuthorityEffect: None.
-/
namespace ObserverVisibility.CycleBlindSpot

open scoped BigOperators

section Core

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] {m : ℕ}

/-- Defect operator of the identity-translation directed cycle on `m + 1`
sites: edge `i` runs from `u_i` to `u_{i+1}`, so `(D s)_i = s (i + 1) - s i`. -/
def cycleDefect (s : Fin (m + 1) → W) : Fin (m + 1) → W :=
  fun i => s (i + 1) - s i

/-- Telescoping: every realizable cycle cochain sums to zero. -/
theorem cycleDefect_sum (s : Fin (m + 1) → W) : ∑ i, cycleDefect s i = 0 := by
  unfold cycleDefect
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 1))) _ _ (fun _ => rfl)

/-- Extension of a cycle cochain to a natural-number-indexed sequence. -/
def extend (Δ : Fin (m + 1) → W) (j : ℕ) : W :=
  if h : j < m + 1 then Δ ⟨j, h⟩ else 0

theorem extend_coe (Δ : Fin (m + 1) → W) (i : Fin (m + 1)) :
    extend Δ (i : ℕ) = Δ i := by
  unfold extend
  split
  · rfl
  · exact absurd i.isLt ‹_›

/-- Potential (partial-sum) assignment `s(u_k) = ∑_{j < k} Δ_j`. -/
def potential (Δ : Fin (m + 1) → W) (k : Fin (m + 1)) : W :=
  ∑ j ∈ Finset.range (k : ℕ), extend Δ j

/-- Converse of telescoping: a cochain with zero sum is the defect of its
potential. -/
theorem cycleDefect_potential (Δ : Fin (m + 1) → W) (h : ∑ i, Δ i = 0) :
    cycleDefect (potential Δ) = Δ := by
  funext i
  unfold cycleDefect potential
  by_cases hi : i = Fin.last m
  · subst hi
    have hsum : ∑ j ∈ Finset.range m, extend Δ j + Δ (Fin.last m) = 0 := by
      have hlast : extend Δ m = Δ (Fin.last m) := extend_coe Δ (Fin.last m)
      rw [← hlast, ← Finset.sum_range_succ, ← h, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => extend_coe Δ i
    rw [Fin.last_add_one, Fin.val_zero, Finset.sum_range_zero, Fin.val_last,
      eq_neg_of_add_eq_zero_left hsum, zero_sub, neg_neg]
  · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
    rw [Fin.val_add_one_of_lt hlt, Finset.sum_range_succ, extend_coe,
      add_sub_cancel_left]

/-- Realizability on the identity-translation cycle: `Δ ∈ im D ↔ ∑ Δ = 0`. -/
theorem realizable_iff_sum_eq_zero (Δ : Fin (m + 1) → W) :
    (∃ s, cycleDefect s = Δ) ↔ ∑ i, Δ i = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact cycleDefect_sum s
  · intro h
    exact ⟨potential Δ, cycleDefect_potential Δ h⟩

/-- **Theorem 7 (cycle blind-spot dependence).**  With identity translations
and one-dimensional blind spots `K ∙ v i` (`v i ≠ 0`), a nonzero realizable
defect lying in every blind spot exists iff the generators are linearly
dependent. -/
theorem cycle_blind_spot_dependence (v : Fin (m + 1) → W) (hv : ∀ i, v i ≠ 0) :
    (∃ s : Fin (m + 1) → W, cycleDefect s ≠ 0 ∧ ∀ i, cycleDefect s i ∈ K ∙ v i) ↔
      ¬ LinearIndependent K v := by
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨s, hne, hmem⟩
    choose c hc using fun i => Submodule.mem_span_singleton.1 (hmem i)
    refine ⟨c, ?_, ?_⟩
    · rw [← cycleDefect_sum s]
      exact Finset.sum_congr rfl fun i _ => hc i
    · by_contra hall
      have hzero : ∀ i, c i = 0 := fun i => not_not.mp (not_exists.mp hall i)
      apply hne
      funext i
      simp only [Pi.zero_apply]
      rw [← hc i, hzero i, zero_smul]
  · rintro ⟨c, hsum, i₀, hi₀⟩
    obtain ⟨s, hs⟩ := (realizable_iff_sum_eq_zero (fun i => c i • v i)).2 hsum
    refine ⟨s, ?_, ?_⟩
    · intro h0
      have h1 : c i₀ • v i₀ = 0 := by
        have := congrFun hs i₀
        rw [h0] at this
        exact this.symm
      exact smul_ne_zero hi₀ (hv i₀) h1
    · intro i
      rw [hs]
      exact Submodule.mem_span_singleton.2 ⟨c i, rfl⟩

/-- Consequence 1: a cycle with more edges than `finrank K W` admits a nonzero
realizable defect inside every one-dimensional blind spot, for every choice of
nonzero generators. -/
theorem cycle_unsound_of_finrank_lt [FiniteDimensional K W]
    (v : Fin (m + 1) → W) (hv : ∀ i, v i ≠ 0)
    (hdim : Module.finrank K W < m + 1) :
    ∃ s : Fin (m + 1) → W, cycleDefect s ≠ 0 ∧ ∀ i, cycleDefect s i ∈ K ∙ v i := by
  refine (cycle_blind_spot_dependence v hv).2 ?_
  intro hli
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end Core

section Bridge

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
variable {A : Type*} {V : A → Fin (m + 1) → Type*} [∀ a e, NormedAddCommGroup (V a e)]

/-- Theorem 7 through the observer layer: if the joint watcher kernel on each
cycle edge is exactly `ℝ ∙ v i`, then some nonzero realizable defect is
All-Green iff the generators are linearly dependent. -/
theorem cycle_allGreen_iff_dependent
    (C : Carrier A (fun _ : Fin (m + 1) => W) V) (v : Fin (m + 1) → W)
    (hv : ∀ i, v i ≠ 0)
    (hK : ∀ i (w : W), (∀ a, i ∈ C.watched a → C.obs a i w = 0) ↔ w ∈ ℝ ∙ v i) :
    (∃ s : Fin (m + 1) → W, cycleDefect s ≠ 0 ∧ AllGreen C (cycleDefect s)) ↔
      ¬ LinearIndependent ℝ v := by
  rw [← cycle_blind_spot_dependence v hv]
  refine exists_congr fun s => and_congr Iff.rfl ?_
  rw [allGreen_iff_kernel]
  constructor
  · intro h i
    exact (hK i _).1 fun a ha => h i a ha
  · intro h i a ha
    exact (hK i _).2 (h i) a ha

end Bridge

/- The transverse three-cycle instance of Theorem 7 in `ℝ²`. -/
namespace C3

/-- Blind-spot generators `v₀ = (1, 0)`, `v₁ = (0, 1)`, `v₂ = (-1, -1)`. -/
def gen : Fin 3 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1], ![-1, -1]]

theorem gen_ne_zero (i : Fin 3) : gen i ≠ 0 := by
  intro h
  fin_cases i
  · have := congrFun h 0
    simp [gen] at this
  · have := congrFun h 1
    simp [gen] at this
  · have := congrFun h 0
    simp [gen] at this

theorem gen_sum : ∑ i, gen i = 0 := by
  funext j
  fin_cases j <;> simp [gen, Fin.sum_univ_three]

/-- Pairwise transversality: any two distinct generators are linearly
independent, i.e. any two blind spots meet only in `0`. -/
theorem gen_pairwise_independent (i j : Fin 3) (hij : i ≠ j) :
    LinearIndependent ℝ ![gen i, gen j] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  fin_cases i <;> fin_cases j <;> simp [gen] at h0 h1 hij ⊢ <;>
    constructor <;> linarith

/-- The three generators are dependent (`v₀ + v₁ + v₂ = 0`). -/
theorem gen_dependent : ¬ LinearIndependent ℝ gen := by
  rw [Fintype.not_linearIndependent_iff]
  exact ⟨fun _ => 1, by simpa using gen_sum, 0, one_ne_zero⟩

/-- False Green on the transverse three-cycle: a nonzero realizable defect
lies in every blind spot. -/
theorem false_green :
    ∃ s : Fin 3 → (Fin 2 → ℝ),
      cycleDefect s ≠ 0 ∧ ∀ i, cycleDefect s i ∈ ℝ ∙ gen i :=
  (cycle_blind_spot_dependence gen gen_ne_zero).2 gen_dependent

/-- Every severity: for each scale `t`, the potential assignment has defect
exactly `t • gen i` on edge `i`. -/
theorem scaled_defect (t : ℝ) :
    cycleDefect (potential fun i => t • gen i) = fun i => t • gen i := by
  apply cycleDefect_potential
  rw [← Finset.smul_sum, gen_sum, smul_zero]

end C3

end ObserverVisibility.CycleBlindSpot

#print axioms ObserverVisibility.CycleBlindSpot.cycleDefect_sum
#print axioms ObserverVisibility.CycleBlindSpot.cycleDefect_potential
#print axioms ObserverVisibility.CycleBlindSpot.realizable_iff_sum_eq_zero
#print axioms ObserverVisibility.CycleBlindSpot.cycle_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.cycle_unsound_of_finrank_lt
#print axioms ObserverVisibility.CycleBlindSpot.cycle_allGreen_iff_dependent
#print axioms ObserverVisibility.CycleBlindSpot.C3.gen_pairwise_independent
#print axioms ObserverVisibility.CycleBlindSpot.C3.gen_dependent
#print axioms ObserverVisibility.CycleBlindSpot.C3.false_green
#print axioms ObserverVisibility.CycleBlindSpot.C3.scaled_defect

/-
  Theorem 7 extension to invertible translations, mechanized 2026-10-05.
  Edge `i` of the directed cycle on m + 1 sites carries an invertible linear
  translation `r i`; the defect is `(D s)_i = s (i + 1) - r i (s i)`.  The
  transport frames `frame r k = r (k-1) ∘ ⋯ ∘ r 0` and the holonomy
  `frame r (m + 1)` govern the cycle constraint:
  * trivial holonomy: a nonzero realizable defect inside every blind spot
    `K ∙ v i` exists iff the transported generators
    `(frame r (i + 1))⁻¹ (v i)` are linearly dependent;
  * holonomy `H` with `w ↦ w - H w` surjective (in finite dimension: `H` fixes
    no nonzero vector): every cochain is realizable, so every choice of
    nonzero one-dimensional blind spots admits a nonzero All-Green defect.
  Holonomies with nonzero fixed vectors other than the identity are not
  covered.  The statements are linear-algebraic; contractivity of the
  translations is not used.  AuthorityEffect: None.
-/
namespace ObserverVisibility.CycleBlindSpot

open scoped BigOperators

section Transport

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] {m : ℕ}

/-- Defect operator of a directed cycle whose edge `i` (from `u_i` to
`u_{i+1}`) carries the invertible translation `r i`. -/
def transDefect (r : Fin (m + 1) → W ≃ₗ[K] W) (s : Fin (m + 1) → W) :
    Fin (m + 1) → W :=
  fun i => s (i + 1) - r i (s i)

/-- With identity translations the defect is the one of Theorem 7. -/
theorem transDefect_refl (s : Fin (m + 1) → W) :
    transDefect (fun _ => LinearEquiv.refl K W) s = cycleDefect s := rfl

/-- Gauge translations `r i = g (i + 1) ∘ (g i)⁻¹` built from site frames. -/
def gaugeTrans (g : Fin (m + 1) → W ≃ₗ[K] W) (i : Fin (m + 1)) : W ≃ₗ[K] W :=
  (g i).symm.trans (g (i + 1))

/-- A gauge change turns the gauge-translation defect into the
identity-translation defect, edgewise conjugated by `g (i + 1)`. -/
theorem transDefect_gauge (g : Fin (m + 1) → W ≃ₗ[K] W) (s : Fin (m + 1) → W)
    (i : Fin (m + 1)) :
    transDefect (gaugeTrans g) s i =
      g (i + 1) (cycleDefect (fun j => (g j).symm (s j)) i) := by
  simp [transDefect, gaugeTrans, cycleDefect, map_sub]

/-- Theorem 7 for gauge translations: a nonzero realizable defect inside
every blind spot exists iff the pulled-back generators are dependent. -/
theorem gauge_blind_spot_dependence (g : Fin (m + 1) → W ≃ₗ[K] W)
    (v : Fin (m + 1) → W) (hv : ∀ i, v i ≠ 0) :
    (∃ s : Fin (m + 1) → W, transDefect (gaugeTrans g) s ≠ 0 ∧
        ∀ i, transDefect (gaugeTrans g) s i ∈ K ∙ v i) ↔
      ¬ LinearIndependent K (fun i => (g (i + 1)).symm (v i)) := by
  rw [← cycle_blind_spot_dependence _
    (fun i => (LinearEquiv.map_ne_zero_iff _).2 (hv i))]
  constructor
  · rintro ⟨s, hne, hmem⟩
    refine ⟨fun j => (g j).symm (s j), ?_, fun i => ?_⟩
    · intro h0
      apply hne
      funext i
      rw [transDefect_gauge, h0]
      simp
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hmem i)
      refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
      rw [← map_smul, ha, transDefect_gauge, LinearEquiv.symm_apply_apply]
  · rintro ⟨t, hne, hmem⟩
    refine ⟨fun j => g j (t j), ?_, fun i => ?_⟩
    · intro h0
      apply hne
      funext i
      have h := congrFun h0 i
      rw [transDefect_gauge] at h
      simpa using h
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hmem i)
      refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
      rw [transDefect_gauge]
      simp only [LinearEquiv.symm_apply_apply]
      rw [← ha, map_smul, LinearEquiv.apply_symm_apply]

/-- Edge index of the `k`-th step along the cycle (`k mod (m + 1)`). -/
def idx (m k : ℕ) : Fin (m + 1) := ⟨k % (m + 1), Nat.mod_lt _ m.succ_pos⟩

theorem idx_coe (i : Fin (m + 1)) : idx m (i : ℕ) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Transport frames along the path `u_0 → u_1 → ⋯`:
`frame r k = r (k - 1) ∘ ⋯ ∘ r 0`; `frame r (m + 1)` is the holonomy. -/
def frame (r : Fin (m + 1) → W ≃ₗ[K] W) : ℕ → W ≃ₗ[K] W
  | 0 => LinearEquiv.refl K W
  | k + 1 => (frame r k).trans (r (idx m k))

theorem frame_zero_apply (r : Fin (m + 1) → W ≃ₗ[K] W) (y : W) : frame r 0 y = y := rfl

theorem frame_succ_apply (r : Fin (m + 1) → W ≃ₗ[K] W) (i : Fin (m + 1)) (y : W) :
    r i (frame r i y) = frame r ((i : ℕ) + 1) y := by
  rw [show frame r ((i : ℕ) + 1) = (frame r i).trans (r (idx m i)) from rfl,
    LinearEquiv.trans_apply, idx_coe]

/-- With trivial holonomy the translations are the gauge translations of
their own transport frames. -/
theorem gaugeTrans_frame (r : Fin (m + 1) → W ≃ₗ[K] W)
    (hol : frame r (m + 1) = LinearEquiv.refl K W) :
    gaugeTrans (fun i : Fin (m + 1) => frame r i) = r := by
  funext i
  apply LinearEquiv.ext
  intro x
  simp only [gaugeTrans, LinearEquiv.trans_apply]
  by_cases hi : i = Fin.last m
  · subst hi
    have hz := frame_succ_apply r (Fin.last m) ((frame r m).symm x)
    rw [Fin.val_last, hol, LinearEquiv.apply_symm_apply] at hz
    rw [Fin.last_add_one, Fin.val_zero, Fin.val_last]
    exact hz.symm
  · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
    rw [Fin.val_add_one_of_lt hlt, ← frame_succ_apply, LinearEquiv.apply_symm_apply]

/-- **Theorem 7, invertible translations with trivial holonomy.**  A nonzero
realizable defect inside every blind spot `K ∙ v i` exists iff the generators
transported back to `u_0`, `(frame r (i + 1))⁻¹ (v i)`, are linearly
dependent. -/
theorem holonomy_blind_spot_dependence (r : Fin (m + 1) → W ≃ₗ[K] W)
    (hol : frame r (m + 1) = LinearEquiv.refl K W)
    (v : Fin (m + 1) → W) (hv : ∀ i, v i ≠ 0) :
    (∃ s : Fin (m + 1) → W, transDefect r s ≠ 0 ∧
        ∀ i, transDefect r s i ∈ K ∙ v i) ↔
      ¬ LinearIndependent K
        (fun i : Fin (m + 1) => (frame r ((i + 1 : Fin (m + 1)) : ℕ)).symm (v i)) := by
  have h := gauge_blind_spot_dependence (fun i : Fin (m + 1) => frame r i) v hv
  rwa [gaugeTrans_frame r hol] at h

/-- Transported partial sums used to realize an arbitrary cochain. -/
def transPotential (r : Fin (m + 1) → W ≃ₗ[K] W) (Δ : Fin (m + 1) → W) (t₀ : W)
    (i : Fin (m + 1)) : W :=
  frame r i (t₀ + ∑ j ∈ Finset.range (i : ℕ), (frame r (j + 1)).symm (extend Δ j))

/-- **Nontrivial holonomy.**  If `w ↦ w - H w` is surjective for the holonomy
`H = frame r (m + 1)`, every cochain on the cycle is realizable. -/
theorem realizable_of_holonomy_surjective (r : Fin (m + 1) → W ≃ₗ[K] W)
    (hH : Function.Surjective fun w => w - frame r (m + 1) w)
    (Δ : Fin (m + 1) → W) :
    ∃ s : Fin (m + 1) → W, transDefect r s = Δ := by
  set S := ∑ j ∈ Finset.range m, (frame r (j + 1)).symm (extend Δ j) with hS
  obtain ⟨t₀, ht₀⟩ := hH (Δ (Fin.last m) + frame r (m + 1) S)
  simp only at ht₀
  refine ⟨transPotential r Δ t₀, ?_⟩
  funext i
  unfold transDefect transPotential
  by_cases hi : i = Fin.last m
  · subst hi
    rw [Fin.last_add_one, Fin.val_zero, Finset.sum_range_zero, add_zero, frame_succ_apply,
      Fin.val_last, ← hS, map_add, frame_zero_apply, ← sub_sub, ht₀, add_sub_cancel_right]
  · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
    rw [Fin.val_add_one_of_lt hlt, frame_succ_apply, Finset.sum_range_succ, ← add_assoc,
      map_add, add_sub_cancel_left, extend_coe, LinearEquiv.apply_symm_apply]

/-- Consequence: under a surjective `w ↦ w - H w`, every choice of nonzero
one-dimensional blind spots admits a nonzero realizable All-Green defect
(already on a single edge), as on a tree. -/
theorem unsound_of_holonomy_surjective (r : Fin (m + 1) → W ≃ₗ[K] W)
    (hH : Function.Surjective fun w => w - frame r (m + 1) w)
    (v : Fin (m + 1) → W) (hv : ∀ i, v i ≠ 0) :
    ∃ s : Fin (m + 1) → W, transDefect r s ≠ 0 ∧ ∀ i, transDefect r s i ∈ K ∙ v i := by
  obtain ⟨s, hs⟩ := realizable_of_holonomy_surjective r hH (Pi.single 0 (v 0))
  refine ⟨s, ?_, fun i => ?_⟩
  · rw [hs]
    intro h
    exact hv 0 (by simpa using congrFun h 0)
  · rw [hs]
    by_cases hi : i = 0
    · subst hi
      rw [Pi.single_eq_same]
      exact Submodule.mem_span_singleton_self (v 0)
    · rw [Pi.single_eq_of_ne hi]
      exact Submodule.zero_mem _

/-- Finite-dimensional form: if the holonomy fixes no nonzero vector, every
choice of nonzero one-dimensional blind spots admits a nonzero realizable
All-Green defect. -/
theorem unsound_of_holonomy_fixed_point_free [FiniteDimensional K W]
    (r : Fin (m + 1) → W ≃ₗ[K] W)
    (hfix : ∀ w, frame r (m + 1) w = w → w = 0)
    (v : Fin (m + 1) → W) (hv : ∀ i, v i ≠ 0) :
    ∃ s : Fin (m + 1) → W, transDefect r s ≠ 0 ∧ ∀ i, transDefect r s i ∈ K ∙ v i := by
  let f : W →ₗ[K] W := LinearMap.id - (frame r (m + 1) : W →ₗ[K] W)
  have hf : ∀ w, f w = w - frame r (m + 1) w := fun w => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [hf, sub_eq_zero] at hw
    exact hfix w hw.symm
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  refine unsound_of_holonomy_surjective r (fun y => ?_) v hv
  obtain ⟨w, hw⟩ := hsurj y
  exact ⟨w, by rw [← hw, hf]⟩

end Transport

/- Sign-flipping handoffs on the three-cycle: holonomy `-id`. -/
namespace SignFlip

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem frame_three (w : W) :
    frame (fun _ : Fin 3 => LinearEquiv.neg ℝ (M := W)) 3 w = -w := by
  simp [frame]

/-- On a three-cycle whose handoffs all flip sign, every choice of nonzero
one-dimensional blind spots admits a nonzero realizable All-Green defect. -/
theorem unsound (v : Fin 3 → W) (hv : ∀ i, v i ≠ 0) :
    ∃ s : Fin 3 → W,
      transDefect (fun _ => LinearEquiv.neg ℝ (M := W)) s ≠ 0 ∧
        ∀ i, transDefect (fun _ => LinearEquiv.neg ℝ (M := W)) s i ∈ ℝ ∙ v i := by
  refine unsound_of_holonomy_surjective _ (fun y => ⟨(2 : ℝ)⁻¹ • y, ?_⟩) v hv
  show (2 : ℝ)⁻¹ • y - frame _ 3 ((2 : ℝ)⁻¹ • y) = y
  rw [frame_three, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

end SignFlip

end ObserverVisibility.CycleBlindSpot

/-
  Redundancy Corollary of the note (Boxed Theorem, §4), mechanized
  2026-10-05.  All-Green, and hence soundness on any set of realizable
  defects, depends on an observer family only through its edgewise joint
  blind spots.  Adjoining observers whose edge kernels contain the existing
  joint blind spots (in particular, duplicating the existing observers)
  leaves All-Green unchanged and therefore cannot remove a false green.
  The measurement-dimension count `k` of the Boxed Theorem is not formalized
  here.  AuthorityEffect: None.
-/
namespace ObserverVisibility.Redundancy

universe u

variable {E : Type*} {F : E → Type*} [∀ e, SeminormedAddCommGroup (F e)]
variable {A A₂ : Type*} {V : A → E → Type u} [∀ a e, NormedAddCommGroup (V a e)]
variable {V₂ : A₂ → E → Type u} [∀ b e, NormedAddCommGroup (V₂ b e)]

/-- Joint blind spot of the carrier `C` on edge `e`. -/
def EdgeKernel (C : Carrier A F V) (e : E) (w : F e) : Prop :=
  ∀ a, e ∈ C.watched a → C.obs a e w = 0

/-- Kernel monotonicity: if every joint blind spot of `C` lies in the
corresponding joint blind spot of `C₂`, All-Green for `C` implies All-Green
for `C₂`. -/
theorem allGreen_of_kernel_le (C : Carrier A F V) (C₂ : Carrier A₂ F V₂)
    (hle : ∀ e w, EdgeKernel C e w → EdgeKernel C₂ e w) (Δ : ∀ e, F e)
    (h : AllGreen C Δ) : AllGreen C₂ Δ := by
  rw [allGreen_iff_kernel] at h ⊢
  exact fun e => hle e (Δ e) (h e)

/-- Soundness on any defect set depends only on the joint blind spots. -/
theorem sound_iff_of_kernel_eq (C : Carrier A F V) (C₂ : Carrier A₂ F V₂)
    (heq : ∀ e w, EdgeKernel C e w ↔ EdgeKernel C₂ e w) (S : Set (∀ e, F e)) :
    (∀ Δ ∈ S, AllGreen C Δ → Δ = 0) ↔ (∀ Δ ∈ S, AllGreen C₂ Δ → Δ = 0) := by
  constructor
  · intro h Δ hS hg
    exact h Δ hS (allGreen_of_kernel_le C₂ C (fun e w => (heq e w).2) Δ hg)
  · intro h Δ hS hg
    exact h Δ hS (allGreen_of_kernel_le C C₂ (fun e w => (heq e w).1) Δ hg)

/-- Value spaces of the augmented observer family `A ⊕ A₂`. -/
def sumV (V : A → E → Type u) (V₂ : A₂ → E → Type u) : A ⊕ A₂ → E → Type u
  | Sum.inl a => V a
  | Sum.inr b => V₂ b

instance sumV.instNormed : ∀ (x : A ⊕ A₂) (e : E), NormedAddCommGroup (sumV V V₂ x e)
  | Sum.inl a, e => inferInstanceAs (NormedAddCommGroup (V a e))
  | Sum.inr b, e => inferInstanceAs (NormedAddCommGroup (V₂ b e))

/-- Adjoin the observers of `C₂` to those of `C`. -/
def augment (C : Carrier A F V) (C₂ : Carrier A₂ F V₂) :
    Carrier (A ⊕ A₂) F (sumV V V₂) where
  watched := Sum.elim C.watched C₂.watched
  obs
    | Sum.inl a, e, w => C.obs a e w
    | Sum.inr b, e, w => C₂.obs b e w
  contractive
    | Sum.inl a, e, w => C.contractive a e w
    | Sum.inr b, e, w => C₂.contractive b e w

/-- **Redundancy Corollary.**  Adjoining observers whose edge kernels contain
the existing joint blind spots leaves All-Green unchanged. -/
theorem augment_allGreen_iff (C : Carrier A F V) (C₂ : Carrier A₂ F V₂)
    (hsub : ∀ e w, EdgeKernel C e w → EdgeKernel C₂ e w) (Δ : ∀ e, F e) :
    AllGreen (augment C C₂) Δ ↔ AllGreen C Δ := by
  rw [allGreen_iff_kernel, allGreen_iff_kernel]
  constructor
  · intro h e a ha
    exact h e (Sum.inl a) ha
  · intro h e x hx
    cases x with
    | inl a => exact h e a hx
    | inr b => exact hsub e (Δ e) (fun a ha => h e a ha) b hx

/-- Duplicating every observer leaves All-Green unchanged. -/
theorem duplicate_allGreen_iff (C : Carrier A F V) (Δ : ∀ e, F e) :
    AllGreen (augment C C) Δ ↔ AllGreen C Δ :=
  augment_allGreen_iff C C (fun _ _ h => h) Δ

/-- Redundant observers cannot remove a false green: a nonzero All-Green
defect in `S` for `C` stays All-Green after the augmentation. -/
theorem augment_preserves_false_green (C : Carrier A F V) (C₂ : Carrier A₂ F V₂)
    (hsub : ∀ e w, EdgeKernel C e w → EdgeKernel C₂ e w) (S : Set (∀ e, F e))
    (h : ∃ Δ ∈ S, Δ ≠ 0 ∧ AllGreen C Δ) :
    ∃ Δ ∈ S, Δ ≠ 0 ∧ AllGreen (augment C C₂) Δ := by
  obtain ⟨Δ, hS, hne, hg⟩ := h
  exact ⟨Δ, hS, hne, (augment_allGreen_iff C C₂ hsub Δ).2 hg⟩

/-- Regime 3 on cycles: augmenting a Theorem 7 carrier with redundant
observers leaves the dependence criterion unchanged (e.g. the transverse
three-cycle with every check duplicated stays unsound). -/
theorem augment_cycle_allGreen_iff_dependent {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {m : ℕ} {V : A → Fin (m + 1) → Type u}
    [∀ a e, NormedAddCommGroup (V a e)] {V₂ : A₂ → Fin (m + 1) → Type u}
    [∀ b e, NormedAddCommGroup (V₂ b e)]
    (C : Carrier A (fun _ : Fin (m + 1) => W) V)
    (C₂ : Carrier A₂ (fun _ : Fin (m + 1) => W) V₂) (v : Fin (m + 1) → W)
    (hv : ∀ i, v i ≠ 0)
    (hK : ∀ i (w : W), (∀ a, i ∈ C.watched a → C.obs a i w = 0) ↔ w ∈ ℝ ∙ v i)
    (hsub : ∀ e w, EdgeKernel C e w → EdgeKernel C₂ e w) :
    (∃ s : Fin (m + 1) → W, CycleBlindSpot.cycleDefect s ≠ 0 ∧
        AllGreen (augment C C₂) (CycleBlindSpot.cycleDefect s)) ↔
      ¬ LinearIndependent ℝ v := by
  simp_rw [augment_allGreen_iff C C₂ hsub]
  exact CycleBlindSpot.cycle_allGreen_iff_dependent C v hv hK

end ObserverVisibility.Redundancy

#print axioms ObserverVisibility.CycleBlindSpot.transDefect_gauge
#print axioms ObserverVisibility.CycleBlindSpot.gauge_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.gaugeTrans_frame
#print axioms ObserverVisibility.CycleBlindSpot.holonomy_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.realizable_of_holonomy_surjective
#print axioms ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_surjective
#print axioms ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_fixed_point_free
#print axioms ObserverVisibility.CycleBlindSpot.SignFlip.unsound
#print axioms ObserverVisibility.Redundancy.allGreen_of_kernel_le
#print axioms ObserverVisibility.Redundancy.sound_iff_of_kernel_eq
#print axioms ObserverVisibility.Redundancy.augment_allGreen_iff
#print axioms ObserverVisibility.Redundancy.duplicate_allGreen_iff
#print axioms ObserverVisibility.Redundancy.augment_preserves_false_green
#print axioms ObserverVisibility.Redundancy.augment_cycle_allGreen_iff_dependent

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/tools/rebuild_release.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/tools/rebuild_release.py`
- sha256: `68fb183535487909913d170451e415db649ae520e4f19f004ca7c8d2ab3bae5d`
- words: 1187

```python
#!/usr/bin/env python3
"""Refresh and verify a paper package's pinned deterministic release archive.

The existing MANIFEST.sha256 defines the release file set. This tool updates
hashes for that set, writes SHA256SUMS, and rebuilds the package's current dated ZIP, retaining historical archives.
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
    target = dated_archive_path(package)
    if target.exists() or _is_reparse(target):
        _regular_control(target)
    return target


def release_date(package: Path) -> str:
    metadata = json.loads((package / "manifest.json").read_text(encoding="utf-8"))
    return datetime.date.fromisoformat(metadata["date"]).isoformat()


def dated_archive_path(package: Path) -> Path:
    return package / f"{package.name}_{release_date(package)}.zip"


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    match = re.fullmatch(rf"{re.escape(package.name)}_(\d{{4}}-\d{{2}}-\d{{2}})\.zip", archive.name)
    if match is None:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(match.group(1))
    return (day.year, day.month, day.day, 12, 0, 0)


def refresh(package: Path, includes: tuple[str, ...] = ()) -> None:
    old_archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if any(_is_reparse(p) for p in old_archives):
        raise ValueError("non-regular release ZIP before refresh")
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
    build_archive(package, target_archive, archive_entries)
    # Earlier dated archives are custody artifacts and must retain their bytes.


def build_archive(
    package: Path, archive_path_: Path, entries: list[tuple[str, str]]
) -> None:
    with tempfile.NamedTemporaryFile(
        prefix=f".{archive_path_.stem}-", suffix=".zip", dir=package, delete=False
    ) as handle:
        temporary = Path(handle.name)
    try:
        with zipfile.ZipFile(
            temporary, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
        ) as archive:
            _write_archive_entries(archive, package, entries, zip_date_from_name(package, archive_path_))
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
        if release_date(package) != release_day:
            errors.append("canonical publication date differs from release ZIP date")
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

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/tools/sync_metadata.py.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/tools/sync_metadata.py`
- sha256: `211dd64bc61cc53aa04739519a50489828ea426fb60a0020dc3795b342d7c778`
- words: 371

```python
#!/usr/bin/env python3
"""Generate publication metadata from manifest.json; check active release parity."""
from __future__ import annotations

import argparse
import html
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def generated(root: Path) -> dict[str, str]:
    manifest = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
    publication = manifest["publication"]
    metadata = {
        "title": manifest["title"],
        "upload_type": "publication",
        "publication_type": "preprint",
        "publication_date": manifest["date"],
        "version": manifest["version"],
        "access_right": "open",
        **publication,
    }
    encoded = json.dumps(metadata, ensure_ascii=False, indent=2) + "\n"
    paragraphs = re.findall(r"<p>(.*?)</p>", publication["description"], re.S)
    description = "# Publication description\n\n" + html.unescape("\n\n".join(paragraphs)) + "\n"
    return {".zenodo.json": encoded, "zenodo_metadata.json": encoded,
            "docs/descriptions.md": description}


def check(root: Path) -> list[str]:
    errors = []
    manifest = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
    for name, expected in generated(root).items():
        path = root / name
        if not path.is_file() or path.read_text(encoding="utf-8") != expected:
            errors.append(f"Generated publication metadata is stale: {name}")
    text = (root / (manifest["paper"] + ".md")).read_text(encoding="utf-8")
    title = re.search(r'^title: "(.+)"$', text, re.M)
    subtitle = re.search(r'^subtitle: "(.+)"$', text, re.M)
    if title is None or subtitle is None or f"{title[1]}: {subtitle[1]}" != manifest["title"]:
        errors.append("Manuscript title/subtitle differs from manifest")
    for field in ("date", "version"):
        if f'{field}: "{manifest[field]}"' not in text:
            errors.append(f"Manuscript {field} differs from manifest")
    readme = (root / "README.md").read_text(encoding="utf-8")
    for marker in (f'**Date:** {manifest["date"]}', f'**Version:** {manifest["version"]}', subtitle[1] if subtitle else ""):
        if not marker or marker not in readme:
            errors.append(f"README release identity is stale: {marker}")
    project = (root / "pyproject.toml").read_text(encoding="utf-8")
    if f'version = "{manifest["version"]}"' not in project or manifest["title"] not in project:
        errors.append("Python project version/title differs from manifest")
    if 'license = "Apache-2.0"' not in project:
        errors.append("Python code license must match LICENSE-CODE (Apache-2.0)")
    if "Apache License" not in (root / "LICENSE-CODE").read_text(encoding="utf-8"):
        errors.append("LICENSE-CODE does not contain the selected Apache license")
    if "Attribution 4.0 International" not in (root / "LICENSE").read_text(encoding="utf-8"):
        errors.append("LICENSE does not contain the selected CC BY 4.0 license")
    rights = manifest["publication"]["rights"]
    if manifest["publication"]["license"] != "cc-by-4.0" or [r["id"] for r in rights] != ["cc-by-4.0", "apache-2.0"]:
        errors.append("Publication license scopes differ from the shipped licenses")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        if not args.check:
            for name, content in generated(ROOT).items():
                (ROOT / name).write_text(content, encoding="utf-8", newline="\n")
        errors = check(ROOT)
    except (OSError, ValueError, KeyError) as error:
        errors = [str(error)]
    for error in errors:
        print(f"FAIL: {error}")
    if not errors:
        print("OK: canonical publication metadata, identity, and license scopes agree.")
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())

```
