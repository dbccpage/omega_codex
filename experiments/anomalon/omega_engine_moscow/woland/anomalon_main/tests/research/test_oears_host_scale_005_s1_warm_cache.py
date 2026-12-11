"""SCALE-005 S1 — warm cache probe."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.use_cases.research.warm_cache import (
    AUTHORITY_EFFECT,
    RESIDUAL_SHARED_TARGET_FORBIDDEN,
    WarmCacheError,
    WarmCacheReceipt,
    probe_warm_cache,
)


def test_probe_warm_cache_on_repo() -> None:
    rec = probe_warm_cache()
    assert rec.authority_effect == AUTHORITY_EFFECT
    assert rec.claims_global_green is False
    assert rec.shared_target_dir_forbidden is True
    assert RESIDUAL_SHARED_TARGET_FORBIDDEN in rec.residual_open_ids
    # OMC scale_v1_0001: path re-stat must not claim measured_rebuild
    assert rec.measured_rebuild is False
    assert rec.rebuild_kind == "path_restat_probe"
    assert any("measured_probe_ms=" in n for n in rec.notes)
    d = rec.to_dict()
    assert d["authority_effect"] == "None"
    assert "warm_enough_for_interactive" in d


def test_probe_on_tmp_cold_tree(tmp_path: Path) -> None:
    # minimal dual roots so guess works if we pass repo_root
    (tmp_path / "omega_engine").mkdir()
    (tmp_path / "omega_engine_py").mkdir()
    rec = probe_warm_cache(repo_root=tmp_path)
    assert rec.lean4_exists is False
    assert rec.lake_dir_exists is False
    assert rec.cargo_target_exists is False


def test_receipt_forbids_global_green() -> None:
    with pytest.raises(WarmCacheError):
        WarmCacheReceipt(
            lean4_path="/x",
            lean4_exists=False,
            lake_dir_exists=False,
            oleans_count=0,
            cargo_config_jobs_one=True,
            cargo_target_exists=False,
            shared_target_dir_forbidden=True,
            probe_elapsed_ms=1,
            residual_open_ids=(),
            claims_global_green=True,
        )


def test_receipt_requires_shared_target_forbidden_flag() -> None:
    with pytest.raises(WarmCacheError, match="shared_target"):
        WarmCacheReceipt(
            lean4_path="/x",
            lean4_exists=False,
            lake_dir_exists=False,
            oleans_count=0,
            cargo_config_jobs_one=True,
            cargo_target_exists=False,
            shared_target_dir_forbidden=False,
            probe_elapsed_ms=1,
            residual_open_ids=(),
        )
