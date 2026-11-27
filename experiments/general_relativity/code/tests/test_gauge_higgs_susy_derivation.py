"""Tests for Gauge Group SU(3)xSU(2)xU(1), Higgs VEV, and SUSY Saturation Scale derivation.

AuthorityEffect: None.
"""

import pytest

from gr_l1.infrastructure.legacy_quarantine.gauge_higgs_susy_derivation import (
    compute_susy_saturation_scale,
    derive_higgs_potential,
    derive_simplicial_gauge_group,
)
from gr_l1.infrastructure.legacy_quarantine.gauge_higgs_susy_solver import (
    GaugeHiggsSUSYSolverAdapter,
)
from gr_l1.infrastructure.legacy_quarantine.solver import SolverInput


def test_simplicial_gauge_group_uniqueness():
    """Verify SU(3)xSU(2)xU(1) gauge group derivation from 3-2-1 simplicial chain hierarchy."""
    hierarchy = derive_simplicial_gauge_group()
    assert len(hierarchy) == 3

    dim_map = {b.dimension: b.associated_group for b in hierarchy}
    assert dim_map[2] == "SU(3)"
    assert dim_map[1] == "SU(2)"
    assert dim_map[0] == "U(1)"

    total_generators = sum(b.generators_count for b in hierarchy)
    assert total_generators == 8 + 3 + 1 == 12


def test_higgs_potential_and_vev():
    """Verify Higgs potential generation and electroweak VEV calculation."""
    higgs = derive_higgs_potential(mu2=15129.0, lam=0.25)
    assert higgs.vev_gev == 246.0
    assert higgs.is_spontaneously_broken is True
    assert higgs.higgs_mass_gev == pytest.approx(173.95, abs=0.1)


def test_susy_saturation_scale():
    """Verify SUSY topological saturation scale in TeV."""
    scale = compute_susy_saturation_scale(vev_gev=246.0)
    assert scale == pytest.approx(88.56, abs=0.01)

    scale_237 = compute_susy_saturation_scale(vev_gev=237.8)
    assert scale_237 == pytest.approx(85.608, abs=0.01)


def test_gauge_higgs_susy_solver_adapter():
    """Verify GaugeHiggsSUSYSolverAdapter execution."""
    adapter = GaugeHiggsSUSYSolverAdapter()
    assert isinstance(adapter, GaugeHiggsSUSYSolverAdapter)

    s_in = SolverInput(
        problem_id="prob_gauge_001",
        category="simplicial_derivation",
        data={"vev_gev": 246.0},
    )
    output = adapter.solve(s_in)

    assert output.status == "HISTORICAL_ANSATZ_DEMO"
    assert output.certificate.is_valid is False
    assert output.authority_effect == "None"
    assert output.metadata["derived_gauge_group"] == "SU(3) x SU(2) x U(1)"
    assert output.metadata["susy_scale_tev"] == pytest.approx(88.56, abs=0.01)



