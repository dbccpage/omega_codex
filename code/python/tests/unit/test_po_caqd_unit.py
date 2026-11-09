"""Unit tests for po.caqd (QuantumCluster, defect bounds, adaptive cluster merging)."""

from fractions import Fraction
import pytest

from po.caqd import QuantumCluster, adapt_cluster_partition, trapezoidal_defect_bound


def test_quantum_cluster_init() -> None:
    c = QuantumCluster(sites=(0, 1), dim=4)
    assert c.sites == (0, 1)
    assert c.dim == 4

    # Unsorted sites raise ValueError
    with pytest.raises(ValueError, match="strictly sorted"):
        QuantumCluster(sites=(1, 0), dim=4)


def test_piecewise_linear_quadrature() -> None:
    # 3 time steps: t = 0, 1/2, 1
    # dt = 1/2
    # edge rates:
    # t=0: [0, 0] -> sum = 0
    # t=1/2: [1, 1] -> sum = 2
    # t=1: [2, 2] -> sum = 4
    # Integral = (0 + 2)/2 * 1/2 + (2 + 4)/2 * 1/2 = 1/2 + 3/2 = 2
    # B_O = 2 * ||O||_∞ * 2 = 4 * ||O||_∞
    times = [Fraction(0), Fraction(1, 2), Fraction(1)]
    rates = [[0, 0], [1, 1], [2, 2]]
    op_norm = Fraction(3)

    bound = trapezoidal_defect_bound(rates, times, op_norm)
    # 2 * 3 * 2 = 12
    assert bound == Fraction(12)


def test_adaptive_cluster_merge() -> None:
    c0 = QuantumCluster(sites=(0,), dim=2)
    c1 = QuantumCluster(sites=(1,), dim=2)
    c2 = QuantumCluster(sites=(2,), dim=2)

    # Edge (0, 1) defect exceeds threshold 1/2 -> merge c0 and c1
    # Edge (1, 2) defect is below threshold -> keep c2 separate
    defects = {
        (0, 1): Fraction(3, 4),
        (1, 2): Fraction(1, 4),
    }
    merged = adapt_cluster_partition([c0, c1, c2], defects, threshold=Fraction(1, 2))

    assert len(merged) == 2
    assert merged[0].sites == (0, 1)
    assert merged[0].dim == 4
    assert merged[1].sites == (2,)
    assert merged[1].dim == 2
