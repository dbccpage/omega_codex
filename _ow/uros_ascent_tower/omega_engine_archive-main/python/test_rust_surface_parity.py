"""Structural Rust-to-Python parity gates for the two implementation plans."""

from __future__ import annotations

import ast
import hashlib
import importlib
import json
from pathlib import Path

import pytest


REPO_ROOT = Path(__file__).resolve().parents[2]
PYTHON_ROOT = REPO_ROOT / "omega_engine_py"
RUST_CRATES = REPO_ROOT / "omega_engine" / "crates"
TARGETS = (
    "omega_category_theory",
    "omega_epk",
    "omega_functional",
    "omega_higher_category_theory",
    "omega_homological",
    "omega_homotopy_type_theory",
    "omega_linear_algebra",
    "omega_search",
    "omega_solvers",
    "omega_state",
    "omega_self_review",
    "omega_sheaf_theory",
    "omega_contracts",
)


RELOCATED_MIRRORS = {
    ("omega_epk", "kernels.rs"): Path("omega_kernels/evaluated_path.py"),
    ("omega_state", "operator_registry_runtime.rs"): Path(
        "omega_runtimes/operator_registry_runtime.py"
    ),
    ("omega_contracts", "runtime/mod.rs"): Path("omega_runtimes/contracts/__init__.py"),
    ("omega_contracts", "runtime/subsystem.rs"): Path(
        "omega_runtimes/contracts/subsystem.py"
    ),
}


def _python_relative(rust_relative: Path) -> Path:
    if rust_relative.name in {"lib.rs", "mod.rs"}:
        return rust_relative.parent / "__init__.py"
    return rust_relative.with_suffix(".py")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_every_rust_module_has_a_syntax_valid_python_mirror() -> None:
    missing: list[str] = []
    invalid: list[str] = []
    for crate in TARGETS:
        rust_root = RUST_CRATES / crate / "src"
        for source in rust_root.rglob("*.rs"):
            rust_relative = source.relative_to(rust_root)
            python_relative = RELOCATED_MIRRORS.get(
                (crate, rust_relative.as_posix()),
                Path(crate) / _python_relative(rust_relative),
            )
            destination = PYTHON_ROOT / python_relative
            if not destination.is_file():
                missing.append(str(destination.relative_to(REPO_ROOT)))
                continue
            try:
                ast.parse(
                    destination.read_text(encoding="utf-8-sig"),
                    filename=str(destination),
                )
            except SyntaxError as error:
                invalid.append(f"{destination.relative_to(REPO_ROOT)}: {error}")
    assert missing == []
    assert invalid == []


def test_contract_non_rust_artifacts_are_byte_identical() -> None:
    rust_root = RUST_CRATES / "omega_contracts" / "src"
    python_root = PYTHON_ROOT / "omega_contracts"
    mismatches: list[str] = []
    for source in rust_root.rglob("*"):
        if not source.is_file() or source.suffix == ".rs":
            continue
        destination = python_root / source.relative_to(rust_root)
        if not destination.is_file() or _sha256(source) != _sha256(destination):
            mismatches.append(source.relative_to(rust_root).as_posix())
    assert mismatches == []


def test_manifest_keeps_structural_and_behavioral_claims_separate() -> None:
    manifest = json.loads(
        (PYTHON_ROOT / "rust_surface_manifest.json").read_text(encoding="utf-8")
    )
    assert manifest["schema_version"] == 1
    assert manifest["behavioral_parity_claimed"] is False
    assert {crate["crate"] for crate in manifest["crates"]} == set(TARGETS)


@pytest.mark.parametrize(
    ("module_name", "symbol"),
    (
        ("omega_search.beam", "OmegaRawCandidate"),
        ("omega_self_review.manifest", "SurfaceManifest"),
        ("omega_sheaf_theory.finite", "SheafCondition"),
        ("omega_state.gtoc_foundations_registry", "G11FoundationsPacketV1"),
    ),
)
def test_representative_generated_surfaces_import(
    module_name: str, symbol: str
) -> None:
    module = importlib.import_module(module_name)
    assert getattr(module, symbol) is not None


def test_unported_generated_behavior_fails_closed() -> None:
    beam = importlib.import_module("omega_search.beam")
    with pytest.raises(NotImplementedError, match="Rust authority"):
        beam.beam_search()
