"""Falsifying and positive tests for gate1b_char0_replay.py."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

import pytest
import sympy as sp

_REPLAY_PATH = Path(__file__).with_name("gate1b_char0_replay.py")
_SPEC = importlib.util.spec_from_file_location("gate1b_char0_replay", _REPLAY_PATH)
assert _SPEC is not None and _SPEC.loader is not None
_MOD = importlib.util.module_from_spec(_SPEC)
sys.modules["gate1b_char0_replay"] = _MOD
_SPEC.loader.exec_module(_MOD)


def test_d4_named_control_positive() -> None:
    """Default named control reaches UNIT_IDEAL with cofactor -1/4."""
    res = _MOD.d4_named_control()
    cert = res["cofactor_certificate"]
    assert res["verdict"] == "UNIT_IDEAL"
    assert cert["generator_value"] == sp.Integer(-4)
    assert cert["cofactor"] == sp.Rational(-1, 4)
    assert cert["expanded"] == sp.Integer(1)
    assert cert["n_nonzero_residuals"] == 16
    assert cert["degree"] == 0


def test_d4_tensor_calibration_positive_asserts_65536() -> None:
    """Default tensor calibration reaches PROPER with saturation product 65536."""
    res = _MOD.d4_tensor_calibration()
    assert res["verdict"] == "PROPER"
    assert res["D"] == sp.Integer(65536)


def test_d5_ray_positive() -> None:
    """Default d=5 sweep yields the 15 columns of B_2, B_3, B_4 and G(2,0)=5."""
    res = _MOD.d5_ray()
    assert len(res["survivors"]) == 15
    assert sorted({s["source_basis"] for s in res["survivors"]}) == [2, 3, 4]
    assert res["gauss_2_0_norm_sq"] == sp.Integer(5)
    assert res["normalized_recomputed"] == sp.Rational(1, 5)


def test_d4_named_control_false_shift_raises() -> None:
    """A false column shift raises RuntimeError."""
    with pytest.raises(RuntimeError, match="shifted F_4"):
        _MOD.d4_named_control(shift=2)


def test_d4_named_control_wrong_clock_diag_raises() -> None:
    """Mismatched clock diagonal matrix raises RuntimeError."""
    with pytest.raises(RuntimeError, match="shifted F_4"):
        _MOD.d4_named_control(diag=sp.eye(4))


def test_d4_named_control_non_flat_block_raises() -> None:
    """Scaled F_4 violates flatness and raises RuntimeError."""
    scaled = 2 * _MOD.fourier4()
    with pytest.raises(RuntimeError, match="flatness failed"):
        _MOD.d4_named_control(F=scaled)


def test_d4_named_control_non_gram_block_raises() -> None:
    """Rank-1 all-ones matrix satisfies flatness and shift, fails Gram check."""
    ones = sp.ones(4, 4)
    with pytest.raises(RuntimeError, match="gram failed"):
        _MOD.d4_named_control(F=ones, diag=sp.eye(4), shift=1)


@pytest.mark.parametrize(
    "residuals",
    [
        [],
        [sp.Integer(0), sp.Integer(0)],
        [sp.Symbol("t"), sp.Integer(0)],
        [sp.zoo],
    ],
)
def test_cofactor_of_unit_rejects_no_nonzero_constant(residuals: list[sp.Expr]) -> None:
    """Zero, empty, symbolic, or non-finite residuals raise RuntimeError."""
    with pytest.raises(RuntimeError, match="no nonzero constant generator"):
        _MOD.cofactor_of_unit(residuals)


def test_cofactor_of_unit_accepts_mixed_ideal_and_irrationals() -> None:
    """Mixed ideal [0, -4] and non-rational constants I, sqrt(2) have degree 0."""
    mixed = _MOD.cofactor_of_unit([sp.Integer(0), sp.Integer(-4)])
    assert mixed["generator_index"] == 1
    assert mixed["generator_value"] == sp.Integer(-4)
    assert mixed["cofactor"] == sp.Rational(-1, 4)
    assert mixed["expanded"] == sp.Integer(1)
    assert mixed["n_nonzero_residuals"] == 1
    assert mixed["degree"] == 0

    for val in (sp.I, sp.sqrt(2)):
        cert = _MOD.cofactor_of_unit([val])
        assert cert["expanded"] == sp.Integer(1)
        assert cert["degree"] == 0


def test_d4_tensor_calibration_negative_controls() -> None:
    """Wrong conjugate vector, wrong expected D, or wrong matrix raises RuntimeError."""
    with pytest.raises(RuntimeError, match="coordinate conjugate"):
        _MOD.d4_tensor_calibration(z=[sp.Integer(2), sp.I, sp.Integer(1), -sp.I])

    with pytest.raises(RuntimeError, match="saturation product"):
        _MOD.d4_tensor_calibration(expected_product=sp.Integer(1))

    H2 = sp.Matrix([[1, 1], [1, -1]])
    H = sp.kronecker_product(H2, H2)
    with pytest.raises(RuntimeError, match="proper zero"):
        _MOD.d4_tensor_calibration(H=H, Y=H)


def test_d5_ray_unchanged_clock_column_raises() -> None:
    """Identity clock (clock_shift=0) fails T_5 cycling check."""
    with pytest.raises(RuntimeError, match="T_5 failed"):
        _MOD.d5_ray(clock_shift=0)


def test_d5_ray_extra_or_missing_survivor_raises() -> None:
    """Extra survivor outside B_2..B_4 or missing survivor raises RuntimeError."""
    rogue = (9, 0, _MOD.column5(2, 0))
    with pytest.raises(RuntimeError, match="survivor set"):
        _MOD.d5_ray(extra_candidates=[rogue])

    with pytest.raises(RuntimeError, match="survivor set"):
        _MOD.d5_ray(candidate_bases=(0, 1, 2, 3))


def test_matrix_and_vector_shape_guards() -> None:
    """Dimension and index mismatches raise ValueError."""
    bad = sp.eye(3)
    good = sp.eye(4)
    with pytest.raises(ValueError, match="shape"):
        _MOD.gram_residual(bad, 4)
    with pytest.raises(ValueError, match="row mismatch"):
        _MOD.col_ip(bad, 0, good, 0)
    with pytest.raises(ValueError, match="column index"):
        _MOD.col_ip(good, 4, good, 0)
    with pytest.raises(ValueError, match="shape"):
        _MOD.ip_sq_residual(good, bad, 4)
    with pytest.raises(ValueError, match="expected vectors"):
        _MOD.col_products(good, [sp.Integer(1)], [sp.Integer(1)])

