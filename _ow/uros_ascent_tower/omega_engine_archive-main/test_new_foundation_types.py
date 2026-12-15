"""Tests for newly unified foundation types in omega_types."""

from omega_engine_py.omega_types import (
    PrimitiveDifference,
    ResidualToleranceGate,
)


def test_primitive_difference_invariance():
    pd = PrimitiveDifference(lambda x, y: x % 2 == y % 2)
    assert pd.zero_related(2, 4)
    assert not pd.zero_related(2, 3)

    # Observable phi(x) = x % 2 is invariant
    assert pd.invariant_on([(2, 4), (1, 3)], lambda x: x % 2)
    # Observable phi(x) = x is non-invariant over (2, 4)
    assert not pd.invariant_on([(2, 4)], lambda x: x)


def test_residual_tolerance_gate():
    gate = ResidualToleranceGate(tolerance=1e-6)
    assert gate.is_closed(1e-8)
    assert not gate.is_closed(1e-4)
    assert not gate.is_closed(-1.0)
