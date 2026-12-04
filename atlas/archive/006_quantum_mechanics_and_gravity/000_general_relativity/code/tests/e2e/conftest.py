"""Opaque-box E2E test infrastructure for ``atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity``.

Provides session root/path fixtures, isolated ``py -3.12`` / ``lean`` / ``lake`` /
``validate_claim_dag`` runners, AST enforcement of ``[tool.importlinter.contracts]``,
fail-loud M3 public API resolution (zero silent skips), and canonical fixture loaders.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import hashlib
import importlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any, Sequence

import pytest

STANDARD_CORE_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

FORBIDDEN_HYPE_WORDS: tuple[str, ...] = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

PINNED_3_PAPER_SHA256 = (
    "d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af"
)
PINNED_GR_REVIEW_SHA256 = (
    "ceabdf945cb90316820f22f081c95cfa1f48d502051191a59d6869d0c4baa9f5"
)

_MARKERS: dict[str, str] = {
    "tier1": "Tier 1: Isolated happy-path E2E tests",
    "tier2": "Tier 2: Boundary, corner, and negative-control E2E tests",
    "tier3": "Tier 3: Cross-feature pairwise E2E tests",
    "tier4": "Tier 4: Real-world multi-step application workflow E2E tests",
    "f1": "Feature area F1: GR prose, claim ledgers, and workspace docs",
    "f2": "Feature area F2: Null-cone critique, DAG, Rust validation, and 8_proofs.lean",
    "f3": "Feature area F3: GR lean4 Core Lean 4.33.0 formalizations",
    "f4": "Feature area F4: Nonlinear Regge residual, exact LP, and dual certificates",
    "f5": "Feature area F5: Freudenthal Bianchi, metric returns, Spin(2), Lorentz no-go",
    "f6": "Feature area F6: Gram Schur, relative/loss/SNF, Kasner, alpha-wall, PR/Schlafli",
}


def pytest_configure(config: pytest.Config) -> None:
    """Register custom E2E tier and feature markers."""
    for name, desc in _MARKERS.items():
        config.addinivalue_line("markers", f"{name}: {desc}")


@pytest.fixture(scope="session")
def exp_root() -> Path:
    """Return ``atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity`` root and verify pyproject.toml."""
    root = Path(__file__).resolve().parents[3]
    if not (root / "pyproject.toml").is_file():
        raise AssertionError(f"Expected pyproject.toml under {root}")
    return root


@pytest.fixture(scope="session")
def repo_root(exp_root: Path) -> Path:
    """Return ``omega_codex`` repository root and verify AGENTS.md."""
    root = exp_root.parents[3]
    if not (root / "AGENTS.md").is_file():
        raise AssertionError(f"Expected AGENTS.md under {root}")
    return root


@pytest.fixture(scope="session")
def null_cone_dir(exp_root: Path) -> Path:
    """Return null-cone bundle directory."""
    path = exp_root / "algebraic_quantization_of_gravity_from_the_null_cone"
    if not path.is_dir():
        raise AssertionError(f"Missing null-cone bundle directory: {path}")
    return path


@pytest.fixture(scope="session")
def gr_lean4_dir(exp_root: Path) -> Path:
    """Return GR Lean 4 directory."""
    path = exp_root / "lean4"
    if not path.is_dir():
        raise AssertionError(f"Missing GR lean4 directory: {path}")
    return path


@pytest.fixture(scope="session")
def e2e_basetemp(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """Return an isolated scratch directory managed by pytest --basetemp."""
    return tmp_path_factory.mktemp("e2e_work")


@pytest.fixture(scope="session")
def e2e() -> Any:
    """Return this ``conftest`` helper module without relative-import ambiguity."""
    return sys.modules[__name__]


def py312_command() -> list[str]:
    """Resolve the Python 3.12 executable command on Windows/POSIX."""
    if shutil.which("py"):
        return ["py", "-3.12"]
    if sys.version_info[:2] == (3, 12):
        return [sys.executable]
    raise AssertionError("Python 3.12 interpreter ('py -3.12') is required but unavailable")


def build_clean_env(
    env_overrides: dict[str, str] | None = None,
    temp_dir: Path | None = None,
) -> dict[str, str]:
    """Construct a UTF-8 clean subprocess environment."""
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if temp_dir is not None:
        temp_dir.mkdir(parents=True, exist_ok=True)
        env["TEMP"] = str(temp_dir)
        env["TMP"] = str(temp_dir)
    if env_overrides:
        env.update(env_overrides)
    return env


def run_py312(
    args: Sequence[str],
    cwd: Path,
    timeout: float = 300.0,
    env_overrides: dict[str, str] | None = None,
    temp_dir: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run ``py -3.12 <args>`` with UTF-8 decoding."""
    cmd = [*py312_command(), *args]
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=build_clean_env(env_overrides, temp_dir),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def run_ruff_check(
    targets: Sequence[str], cwd: Path, timeout: float = 60.0
) -> subprocess.CompletedProcess[str]:
    """Run ``py -3.12 -m ruff check`` on targets."""
    return run_py312(["-m", "ruff", "check", *targets], cwd=cwd, timeout=timeout)


def run_mypy_check(
    targets: Sequence[str] | None, cwd: Path, timeout: float = 120.0
) -> subprocess.CompletedProcess[str]:
    """Run ``py -3.12 -m mypy`` on domain and application packages."""
    chosen = list(targets) if targets is not None else ["src/gr_l1/domain", "src/gr_l1/application"]
    return run_py312(["-m", "mypy", *chosen], cwd=cwd, timeout=timeout)


def _find_lean_executable() -> str:
    lean_exe = shutil.which("lean")
    if not lean_exe:
        raise AssertionError("Lean 4 executable ('lean') not found on PATH")
    return lean_exe


def _find_lake_executable() -> str:
    lake_exe = shutil.which("lake")
    if not lake_exe:
        raise AssertionError("Lean 4 Lake executable ('lake') not found on PATH")
    return lake_exe


def run_lean(
    lean_file: Path,
    cwd: Path,
    extra_lean_path: Sequence[Path] | None = None,
    timeout: float = 180.0,
) -> subprocess.CompletedProcess[str]:
    """Compile a Lean 4 file using ``lean`` without Mathlib."""
    lean_exe = _find_lean_executable()
    overrides: dict[str, str] = {}
    if extra_lean_path is not None:
        overrides["LEAN_PATH"] = os.pathsep.join(str(p) for p in extra_lean_path)
    return subprocess.run(
        [lean_exe, str(lean_file)],
        cwd=str(cwd),
        env=build_clean_env(overrides),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def run_lake_build(project_dir: Path, timeout: float = 180.0) -> subprocess.CompletedProcess[str]:
    """Run ``lake build`` offline in a Lean 4 package directory."""
    lake_exe = _find_lake_executable()
    return subprocess.run(
        [lake_exe, "build"],
        cwd=str(project_dir),
        env=build_clean_env(),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def run_lake_env_lean(
    lean_file: Path, project_dir: Path, timeout: float = 180.0
) -> subprocess.CompletedProcess[str]:
    """Run ``lake env lean <file>`` inside a Lean 4 package directory."""
    lake_exe = _find_lake_executable()
    return subprocess.run(
        [lake_exe, "env", "lean", str(lean_file)],
        cwd=str(project_dir),
        env=build_clean_env(),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def _find_precompiled_validate_claim_dag(repo_root: Path) -> Path | None:
    exe_name = "validate_claim_dag.exe" if os.name == "nt" else "validate_claim_dag"
    rel = Path("code") / "rust" / "target" / "debug" / "examples" / exe_name
    direct = repo_root / rel
    if direct.is_file():
        return direct
    git_marker = repo_root / ".git"
    if git_marker.is_file():
        raw = git_marker.read_text(encoding="utf-8", errors="ignore").strip()
        if raw.lower().startswith("gitdir:"):
            gitdir = Path(raw.split(":", 1)[1].strip())
            if not gitdir.is_absolute():
                gitdir = (repo_root / gitdir).resolve()
            if gitdir.parent.name == "worktrees" and gitdir.parents[1].name == ".git":
                shared = gitdir.parents[2] / rel
                if shared.is_file():
                    return shared
    return None


def run_validate_claim_dag(
    dag_path: Path, repo_root: Path, timeout: float = 120.0
) -> subprocess.CompletedProcess[str]:
    """Execute Rust ``validate_claim_dag`` binary (or ``cargo run --offline`` fallback)."""
    precompiled = _find_precompiled_validate_claim_dag(repo_root)
    if precompiled is not None:
        cmd = [str(precompiled), str(dag_path)]
    else:
        cargo = shutil.which("cargo")
        if not cargo:
            raise AssertionError("Neither validate_claim_dag binary nor cargo found")
        manifest = repo_root / "code" / "rust" / "Cargo.toml"
        cmd = [
            cargo,
            "run",
            "--offline",
            "--manifest-path",
            str(manifest),
            "-p",
            "engine_wdp",
            "--example",
            "validate_claim_dag",
            "--",
            str(dag_path),
        ]
    return subprocess.run(
        cmd,
        cwd=str(repo_root),
        env=build_clean_env(),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def invoke_entrypoint_subprocess(
    module_name: str,
    args: Sequence[str],
    exp_root: Path,
    env_overrides: dict[str, str] | None = None,
    temp_dir: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    """Invoke ``py -3.12 -m gr_l1.entrypoints.<module_name>`` with src PYTHONPATH."""
    overrides = {"PYTHONPATH": str(exp_root / "src")}
    if env_overrides:
        overrides.update(env_overrides)
    return run_py312(
        ["-m", f"gr_l1.entrypoints.{module_name}", *args],
        cwd=exp_root,
        env_overrides=overrides,
        temp_dir=temp_dir,
    )


def _extract_imported_names(tree: ast.AST) -> list[str]:
    names: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            names.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            names.append(node.module)
    return names


def _matches_forbidden(module_name: str, forbidden: Sequence[str]) -> bool:
    return any(
        module_name == item or module_name.startswith(f"{item}.")
        for item in forbidden
    )


def check_domain_purity_ast(exp_root: Path) -> list[str]:
    """Enforce ``[tool.importlinter.contracts]`` forbidden domain imports via AST."""
    pyproject = tomllib.loads((exp_root / "pyproject.toml").read_text(encoding="utf-8"))
    contracts = pyproject.get("tool", {}).get("importlinter", {}).get("contracts", [])
    if not contracts:
        raise AssertionError("Missing [tool.importlinter.contracts] in pyproject.toml")
    forbidden: list[str] = []
    for contract in contracts:
        if contract.get("type") == "forbidden" and "gr_l1.domain" in contract.get(
            "source_modules", []
        ):
            forbidden.extend(contract.get("forbidden_modules", []))
    domain_dir = exp_root / "src" / "gr_l1" / "domain"
    violations: list[str] = []
    for py_file in sorted(domain_dir.rglob("*.py")):
        tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
        for imported in _extract_imported_names(tree):
            if _matches_forbidden(imported, forbidden):
                violations.append(f"{py_file.relative_to(exp_root)}: forbidden import {imported}")
    if importlib.util.find_spec("importlinter") is not None:
        proc = run_py312(["-m", "importlinter.cli"], cwd=exp_root)
        if proc.returncode != 0:
            violations.append(f"importlinter exited {proc.returncode}: {proc.stdout}{proc.stderr}")
    return violations


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments ``/- ... -/`` and line comments ``-- ...``."""
    no_block = re.sub(r"/-[\s\S]*?-/", " ", text)
    return re.sub(r"--[^\n]*", "", no_block)


def audit_lean_file_source(path: Path) -> list[str]:
    """Verify a Core Lean 4 file has zero Mathlib, sorry, admit, native_decide, or custom axiom."""
    code = strip_lean_comments(path.read_text(encoding="utf-8"))
    issues: list[str] = []
    patterns = (
        ("Mathlib import", r"(?m)^\s*import\s+Mathlib\b"),
        ("sorry", r"\bsorry\b"),
        ("admit", r"\badmit\b"),
        ("native_decide", r"\bnative_decide\b"),
        ("custom axiom", r"(?m)^\s*(?:(?:private|protected|unsafe)\s+)*axiom\s+"),
    )
    for label, pattern in patterns:
        if re.search(pattern, code):
            issues.append(f"{path.name}: contains {label}")
    return issues


def audit_lean_axioms_output(stdout: str, stderr: str) -> list[str]:
    """Validate Lean compiler output has no sorryAx/errors and only standard Core axioms."""
    combined = f"{stdout}\n{stderr}"
    issues: list[str] = []
    if "sorryAx" in combined or "uses `sorry`" in combined or "uses 'sorry'" in combined:
        issues.append("Compiler output reports sorry / sorryAx")
    if re.search(r"(?m)^.*:\d+:\d+:\s*error:", combined):
        issues.append("Compiler output contains error diagnostics")
    for line in combined.splitlines():
        if "depends on axioms:" not in line:
            continue
        raw = line.split("depends on axioms:", maxsplit=1)[1]
        axioms = {tok.strip(" [](),") for tok in raw.replace(",", " ").split() if tok.strip()}
        disallowed = axioms - STANDARD_CORE_AXIOMS
        if disallowed:
            issues.append(f"Non-standard axioms reported: {sorted(disallowed)}")
    return issues


def require_public_api(module_path: str, symbol_candidates: Sequence[str]) -> Any:
    """Import a public module and return the first matching symbol; fail loudly if absent."""
    try:
        mod = importlib.import_module(module_path)
    except Exception as exc:
        raise AssertionError(f"Required module {module_path!r} unavailable: {exc}") from exc
    for symbol in symbol_candidates:
        if hasattr(mod, symbol):
            return getattr(mod, symbol)
    raise AssertionError(
        f"Required public surface {module_path}.{list(symbol_candidates)} is not available"
    )


def require_module_any(
    module_candidates: Sequence[str], symbol_candidates: Sequence[str]
) -> tuple[Any, Any]:
    """Resolve the first available ``(module, symbol)`` pair or fail loudly."""
    errors: list[str] = []
    for mod_path in module_candidates:
        try:
            mod = importlib.import_module(mod_path)
        except Exception as exc:
            errors.append(f"{mod_path}: {exc}")
            continue
        for symbol in symbol_candidates:
            if hasattr(mod, symbol):
                return mod, getattr(mod, symbol)
        errors.append(f"{mod_path}: missing {list(symbol_candidates)}")
    raise AssertionError(
        f"Required public surface not found in {list(module_candidates)} "
        f"for symbols {list(symbol_candidates)}: {'; '.join(errors)}"
    )


def load_regge_4d_fixture(repo_root: Path) -> dict[str, Any]:
    """Load the Rust 4D Regge receipt fixture JSON."""
    candidates = (
        repo_root
        / "code"
        / "rust"
        / "sciences"
        / "physics"
        / "relativity"
        / "general_relativity"
        / "fixtures"
        / "regge_4d_receipt.json",
        repo_root
        / "code"
        / "rust"
        / "src"
        / "sciences"
        / "physics"
        / "relativity"
        / "general_relativity"
        / "fixtures"
        / "regge_4d_receipt.json",
    )
    for fixture in candidates:
        if fixture.is_file():
            data: dict[str, Any] = json.loads(fixture.read_text(encoding="utf-8"))
            return data
    raise AssertionError(f"Missing regge_4d_receipt.json fixture in {candidates}")


def singular_gram_example_payload() -> dict[str, Any]:
    """Return canonical 6x6 singular product-block Gram completeness fixture."""
    return {
        "gram": [
            ["1", "0", "1", "2", "2", "0"],
            ["0", "1", "1", "1", "1", "0"],
            ["1", "1", "2", "3", "3", "0"],
            ["2", "1", "3", "5", "5", "0"],
            ["2", "1", "3", "5", "6", "2"],
            ["0", "0", "0", "0", "2", "4"],
        ],
        "product_count": 3,
    }


def freudenthal_4torus_counts() -> tuple[int, int, int, int, int]:
    """Return simplex counts ``(V, E, F, T, S4)`` for Freudenthal ``R^4/(3Z)^4``."""
    return (81, 1215, 4050, 4860, 1944)


def sha256_bytes(path: Path) -> str:
    """Compute lowercase SHA-256 hex digest of raw file bytes."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_lf_text(path: Path) -> str:
    """Compute lowercase SHA-256 hex digest after CRLF->LF normalization."""
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    return hashlib.sha256(text.encode("utf-8")).hexdigest()
