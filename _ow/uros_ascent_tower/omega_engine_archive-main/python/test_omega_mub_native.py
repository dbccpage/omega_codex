"""Tests for omega_mub package in Python."""

from omega_engine_py.omega_mub import MubPrimitiveMap, MubDeepRunResult


def test_mub_primitive_map():
    pm = MubPrimitiveMap(map_id="mub_6_map", dimension=6)
    assert pm.dimension == 6
    assert pm.is_valid_basis


def test_mub_deep_run():
    res = MubDeepRunResult(
        run_id="run_001",
        dimension=6,
        iterations=100,
        converged=True,
        best_residual_l1=1e-12,
    )
    assert res.converged
