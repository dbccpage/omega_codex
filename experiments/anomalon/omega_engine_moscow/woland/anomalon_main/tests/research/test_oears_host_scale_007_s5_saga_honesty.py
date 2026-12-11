"""SCALE-007 S5 — SCALE-v1.0 honesty receipt (process complete residual list)."""

from __future__ import annotations

import importlib

from omega_engine_woland.entrypoints.research.true_i3_board import (
    board_snapshot,
    residual_ledger_row,
)


def test_scale_stack_modules_importable() -> None:
    for name in (
        "omega_engine_woland.entrypoints.research.true_i3_board",
        "omega_engine_woland.entrypoints.research.multi_host_parity",
        "omega_engine_woland.entrypoints.research.cloud_kill_dispatch",
        "omega_engine_woland.use_cases.research.warm_cache",
        "omega_engine_woland.domain.research.code_plan",
        "omega_engine_woland.use_cases.research.stage_driver",
    ):
        assert importlib.import_module(name) is not None


def test_scale_v1_honesty_residuals() -> None:
    """Saga honesty: process epics closed; True-I3 agent path remains OPEN residual."""
    snap = board_snapshot()
    assert snap.status == "OPEN"
    row = residual_ledger_row()
    assert "True-I3 board closed" in row["blocks_claim"]
    # nonclaims
    d = snap.to_dict()
    assert "agent_cannot_close_True_I3_board" in d["nonclaims"]
    assert d["claims_global_green"] is False
