"""Rust-to-Python namespace coverage, not behavioral crate parity.

The Python packages are experimental mirrors and fixtures. This test derives
the Rust package inventory from Cargo manifests and verifies only that an
explicitly mapped Python namespace imports — or that a crate is declared
Rust-only with no Python mirror.
"""

from __future__ import annotations

import importlib
from pathlib import Path
import tomllib

import pytest


# omega_mvp/tests -> omega_mvp -> omega_engine_py -> repo root
# (was parents[2] when this file lived at omega_engine_py/tests_mvp/; the
# package split added one more directory level and left this stale, so
# CRATES_DIR silently resolved to a nonexistent omega_engine_py/omega_engine/crates.)
REPO_ROOT = Path(__file__).resolve().parents[3]
CRATES_DIR = REPO_ROOT / "omega_engine" / "crates"

# Explicit renames where Cargo package name != Python import root.
RUST_TO_PYTHON_NAMESPACE = {
    "linear_algebra": "omega_linear_algebra",
    "omega_engine_agent_conductor": "omega_engine_agents",
    "sheaf": "omega_sheaf_theory",
    "topology": "omega_topology",
}

# Rust product/diagnostic crates with no intentional Python package mirror.
# Do NOT map these to omega_paper_hygiene or any other host shim.
# Measured 2026-07-25 against omega_engine_py import roots (Phase 4b).
RUST_ONLY_NO_PYTHON_MIRROR = frozenset(
    {
        "omega_rip_papers",
        "omega_rip_papers_runtime",
        "omega_sweep_kernel",
        "omega_maintenance",
    }
)


def _cargo_package_names() -> tuple[str, ...]:
    names: list[str] = []
    for manifest in sorted(CRATES_DIR.rglob("Cargo.toml")):
        data = tomllib.loads(manifest.read_text(encoding="utf-8"))
        package = data.get("package")
        if package is not None:
            names.append(package["name"])
    return tuple(sorted(names))


CARGO_PACKAGES = _cargo_package_names()


def test_cargo_inventory_is_real_and_unique() -> None:
    assert CRATES_DIR.is_dir(), f"Rust crates directory missing: {CRATES_DIR}"
    assert len(CARGO_PACKAGES) >= 40
    assert len(set(CARGO_PACKAGES)) == len(CARGO_PACKAGES)


@pytest.mark.parametrize("rust_package", CARGO_PACKAGES)
def test_cargo_package_has_importable_python_namespace_or_rust_only(
    rust_package: str,
) -> None:
    if rust_package in RUST_ONLY_NO_PYTHON_MIRROR:
        # Explicit disposition: no Python mirror required.
        assert rust_package not in RUST_TO_PYTHON_NAMESPACE
        return
    python_namespace = RUST_TO_PYTHON_NAMESPACE.get(rust_package, rust_package)
    try:
        module = importlib.import_module(python_namespace)
    except ModuleNotFoundError as exc:
        pytest.fail(
            f"Rust package {rust_package!r} has no importable Python namespace "
            f"{python_namespace!r} and is not listed in RUST_ONLY_NO_PYTHON_MIRROR: {exc}"
        )
    assert module is not None


def test_namespace_aliases_cover_only_real_cargo_packages() -> None:
    assert set(RUST_TO_PYTHON_NAMESPACE).issubset(CARGO_PACKAGES)
    assert RUST_TO_PYTHON_NAMESPACE.keys().isdisjoint(RUST_ONLY_NO_PYTHON_MIRROR)


def test_omega_rip_papers_is_rust_only_disposition() -> None:
    assert "omega_rip_papers" in CARGO_PACKAGES
    assert "omega_rip_papers" in RUST_ONLY_NO_PYTHON_MIRROR
    with pytest.raises(ModuleNotFoundError):
        importlib.import_module("omega_rip_papers")
