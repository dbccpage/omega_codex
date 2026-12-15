"""Executable ownership boundaries for the Omega Python architecture."""

from __future__ import annotations

import ast
import json
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[2]
PYTHON_ROOT = REPO_ROOT / "omega_engine_py"
UPPER_LAYER_ROOTS = {"omega_kernels", "omega_pipelines", "omega_runtimes"}
OS_ORCHESTRATION_ROOTS = {"os", "pathlib", "shutil", "subprocess", "tempfile"}


def _production_python_files(root: Path):
    for path in root.rglob("*.py"):
        relative = path.relative_to(PYTHON_ROOT)
        if "__pycache__" in relative.parts or "tests" in relative.parts:
            continue
        if "tests_mvp" in relative.parts or "generated" in relative.parts:
            continue
        yield path


def _absolute_import_roots(path: Path) -> set[str]:
    tree = ast.parse(path.read_text(encoding="utf-8-sig"), filename=str(path))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            roots.update(alias.name.split(".", 1)[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".", 1)[0])
    return roots


def test_dda_and_engines_do_not_depend_on_upper_layers() -> None:
    violations: list[str] = []
    for package in (
        "omega_discrete_deformation_algebra",
        "omega_engines",
        "omega_research_engine",
        "omega_solvers",
    ):
        for path in _production_python_files(PYTHON_ROOT / package):
            forbidden = _absolute_import_roots(path) & UPPER_LAYER_ROOTS
            if forbidden:
                violations.append(
                    f"{path.relative_to(PYTHON_ROOT).as_posix()}: {sorted(forbidden)}"
                )
    assert violations == []


def test_dda_engines_and_solvers_do_not_orchestrate_the_os() -> None:
    violations: list[str] = []
    for package in (
        "omega_discrete_deformation_algebra",
        "omega_engines",
        "omega_research_engine",
        "omega_solvers",
    ):
        for path in _production_python_files(PYTHON_ROOT / package):
            forbidden = _absolute_import_roots(path) & OS_ORCHESTRATION_ROOTS
            if forbidden:
                violations.append(
                    f"{path.relative_to(PYTHON_ROOT).as_posix()}: {sorted(forbidden)}"
                )
    assert violations == []


def test_solver_sources_are_owned_by_omega_solvers() -> None:
    misplaced = []
    for path in _production_python_files(PYTHON_ROOT):
        relative = path.relative_to(PYTHON_ROOT)
        if "solver" in path.stem.casefold() and relative.parts[0] != "omega_solvers":
            misplaced.append(relative.as_posix())
    assert misplaced == []


def test_software_runtime_and_kernel_sources_are_consolidated() -> None:
    misplaced = []
    mathematical_exemptions = {
        "omega_linear_algebra/linear_algebra/image_kernel.py",
    }
    for path in _production_python_files(PYTHON_ROOT):
        relative = path.relative_to(PYTHON_ROOT)
        rel = relative.as_posix()
        stem = path.stem.casefold()
        if "runtime" in stem and relative.parts[0] != "omega_runtimes":
            misplaced.append(rel)
        if (
            "kernel" in stem
            and relative.parts[0] != "omega_kernels"
            and rel not in mathematical_exemptions
        ):
            misplaced.append(rel)
    assert misplaced == []


def test_requested_relocations_are_complete() -> None:
    removed = (
        "omega_discrete_deformation_algebra/THE_OBSTRUCTION_CRUCIBLE.py",
        "omega_discrete_deformation_algebra/paper_obstruction_trace.py",
        "omega_discrete_deformation_algebra/paper_replay.py",
        "omega_discrete_deformation_algebra/paper_resolution.py",
        "omega_discrete_deformation_algebra/sweep_one_paper.py",
        "omega_research_engine/general_solver.py",
        "omega_research_engine/universal_solver.py",
        "omega_research_engine/run_corpus_receipt.py",
        "omega_research_engine/corpus.py",
        "omega_research_engine/paper_sweep_coordinator.py",
        "omega_research_engine/paper_iterator.py",
        "omega_research_engine/paper_bundle_verify.py",
        "omega_research_engine/coda_librarian.py",
        "omega_research_engine/hypothesis_tree.py",
        "omega_research_engine/literature_lookup.py",
        "omega_research_engine/skill_admission.py",
        "omega_engines/obstruction_runtime.py",
        "omega_engines/llm_gateway.py",
        "omega_epk/kernels.py",
        "omega_pipelines/runtime.py",
        "omega_state/operator_registry_runtime.py",
    )
    assert [rel for rel in removed if (PYTHON_ROOT / rel).exists()] == []
    for package in ("omega_kernels", "omega_runtimes", "omega_solvers"):
        assert (PYTHON_ROOT / package / "__init__.py").is_file()


def test_symbol_game_assets_are_package_owned() -> None:
    assert not (REPO_ROOT / "omega_engine" / "products" / "symbol_game").exists()
    assert (PYTHON_ROOT / "omega_symbol_game" / "yaml").is_dir()
    assert (PYTHON_ROOT / "omega_symbol_game" / "runs").is_dir()


def test_rust_surface_manifest_tracks_relocated_runtime_and_kernel_mirrors() -> None:
    manifest = json.loads(
        (PYTHON_ROOT / "rust_surface_manifest.json").read_text(encoding="utf-8")
    )
    python_by_rust = {
        record["rust"]: record["python"]
        for crate in manifest["crates"]
        for record in crate["records"]
    }
    assert python_by_rust["omega_engine/crates/omega_epk/src/kernels.rs"] == (
        "omega_kernels/evaluated_path.py"
    )
    assert (
        python_by_rust[
            "omega_engine/crates/omega_state/src/operator_registry_runtime.rs"
        ]
        == "omega_runtimes/operator_registry_runtime.py"
    )
    assert (
        python_by_rust["omega_engine/crates/omega_contracts/src/runtime/mod.rs"]
        == "omega_runtimes/contracts/__init__.py"
    )
    assert (
        python_by_rust["omega_engine/crates/omega_contracts/src/runtime/subsystem.rs"]
        == "omega_runtimes/contracts/subsystem.py"
    )
