"""Tests for the Gamma2 closure defect and QuantumChannel."""

import numpy as np

from omega_homology.discrete_derham import DiscreteDeRham
from omega_functional.gamma2 import (
    ClosureStatus,
    cycle_coboundary,
    gamma2,
    verify_exactness,
)
from omega_linear_algebra.channel import QuantumChannel, density_from_rho


def _triangle():
    ddr = DiscreteDeRham(3, [(0, 1), (1, 2), (0, 2)])
    d1 = cycle_coboundary(3, [[(0, 1), (1, 1), (2, -1)]])  # 0->1->2->0
    return ddr.B, d1


def test_exactness_d1_d0_zero():
    d0, d1 = _triangle()
    holds, defect = verify_exactness(d1, d0)
    assert holds
    assert defect < 1e-12


def test_gradient_is_closed_noncocycle_is_open():
    d0, d1 = _triangle()
    grad = d0 @ np.array([1.0, 2.0, 5.0])
    res_closed = gamma2(d1, grad)
    assert res_closed.is_closed
    assert res_closed.closure_status is ClosureStatus.CLOSED

    res_open = gamma2(d1, np.array([1.0, 0.0, 0.0]))
    assert not res_open.is_closed
    assert res_open.value > 0.0
    assert res_open.closure_status is ClosureStatus.OPEN


def test_gamma2_dimension_check():
    d0, d1 = _triangle()
    try:
        gamma2(d1, np.array([1.0, 2.0]))  # wrong length
        assert False, "expected ValueError"
    except ValueError:
        pass


def test_dephasing_channel_is_cptp_and_reduces_coherence():
    deph = QuantumChannel.dephasing(2, 0.5)
    assert deph.is_cptp()
    assert deph.completeness_defect() < 1e-12

    rho = density_from_rho(np.array([[0.5, 0.5], [0.5, 0.5]], dtype=complex))
    before = rho.l1_coherence()
    after = deph.apply(rho)
    assert after.l1_coherence() < before  # coherence attenuated
    assert abs(after.trace() - 1.0) < 1e-9  # trace preserved


def test_depolarizing_channel_is_cptp():
    depol = QuantumChannel.depolarizing(2, 0.3)
    assert depol.is_cptp()


def test_channel_composition_is_cptp_and_choi_psd():
    a = QuantumChannel.dephasing(2, 0.4)
    b = QuantumChannel.depolarizing(2, 0.2)
    comp = a.compose(b)
    assert comp.is_cptp()
    choi = comp.choi()
    assert choi.shape == (4, 4)
    eigs = np.linalg.eigvalsh(choi)
    assert eigs.min() > -1e-9  # positive semidefinite => completely positive
