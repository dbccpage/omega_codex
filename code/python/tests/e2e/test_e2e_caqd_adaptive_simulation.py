"""End-to-end tests for CAQD adaptive simulation (4-site lattice, cluster adaptation)."""

from fractions import Fraction
import pytest

from po.caqd import QuantumCluster, adapt_cluster_partition, trapezoidal_defect_bound


def test_caqd_adaptive_simulation() -> None:
    # 4-site 1D chain: sites 0, 1, 2, 3
    init_clusters = [
        QuantumCluster(sites=(0,), dim=2),
        QuantumCluster(sites=(1,), dim=2),
        QuantumCluster(sites=(2,), dim=2),
        QuantumCluster(sites=(3,), dim=2),
    ]

    # Time steps
    times = [Fraction(0), Fraction(1, 4), Fraction(1, 2)]

    # At step 1, edge (1, 2) develops strong entanglement / defect
    edge_defects = {
        (0, 1): Fraction(1, 10),
        (1, 2): Fraction(9, 10),  # Exceeds threshold 1/2
        (2, 3): Fraction(2, 10),
    }

    # Threshold 1/2 triggers cluster merge for (1, 2)
    new_clusters = adapt_cluster_partition(init_clusters, edge_defects, threshold=Fraction(1, 2))
    assert len(new_clusters) == 3
    assert new_clusters[0].sites == (0,)
    assert new_clusters[1].sites == (1, 2)
    assert new_clusters[1].dim == 4
    assert new_clusters[2].sites == (3,)

    # Observable error bound
    rates = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1, 10), Fraction(9, 10), Fraction(2, 10)],
        [Fraction(2, 10), Fraction(1), Fraction(3, 10)],
    ]
    bound = trapezoidal_defect_bound(rates, times, op_norm=Fraction(1))
    assert bound > 0
