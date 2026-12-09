"""D-01 ruling: omega_engine_atlas infrastructure is retired from this repository.

AuthorityEffect: None.
"""

from __future__ import annotations

import inspect
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.cicd import pr_fast_gate

REPO_ROOT = Path(__file__).resolve().parents[3]


def test_atlas_infrastructure_is_retired() -> None:
    assert not (REPO_ROOT / "omega_engine_atlas").exists()


def test_fast_gate_no_longer_references_atlas_errata_fences() -> None:
    assert not hasattr(pr_fast_gate, "ERRATA_FENCE_TEST")
    assert not hasattr(pr_fast_gate, "check_errata_fences")
    assert "check_errata_fences(" not in inspect.getsource(pr_fast_gate.main)

