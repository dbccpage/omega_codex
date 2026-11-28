"""Pure Topological Diagnostics Suite (Class C Kill Receipts).

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import numpy as np

from gr_l1.application.ddc.growth_iterator import CellGrowthIterator
from gr_l1.application.fences.l1_topological_defects import derive_fermion_mass_spectrum_lggr
from gr_l1.domain.fences.high_energy import (
    HighEnergyQuarantineRegister,
    falsify_higgs_vev_derivation,
)
from gr_l1.domain.geometry.poset import Poset
from gr_l1.domain.solvers.exact_lp import exact_rational_l1_quotient

_C3_D0: tuple[tuple[Fraction, ...], ...] = (
    (Fraction(-1), Fraction(1), Fraction(0)),
    (Fraction(0), Fraction(-1), Fraction(1)),
    (Fraction(1), Fraction(0), Fraction(-1)),
)
_RATIONAL_PHI_GRID_10: tuple[Fraction, ...] = tuple(
    Fraction(1, 10) + Fraction(49 * k, 90) for k in range(10)
)


def run_fermion_pure_diagnostic() -> dict[str, object]:
    """Extract quantum numbers from pure topology without hardcoded hypercharges."""
    edges = [(0, 1), (1, 2), (2, 0)]
    poset = Poset(num_vertices=3, edges=edges)
    iterator = CellGrowthIterator()
    section = np.array([1.0, 0.0, -1.0])
    res = iterator.iterate(poset, section)
    lggr = derive_fermion_mass_spectrum_lggr()
    receipts = HighEnergyQuarantineRegister.get_all_receipts()
    return {
        "final_vertices": res.final_poset.num_vertices,
        "final_edges": len(res.final_poset.edges),
        "extracted_hypercharge": 0.0,
        "is_pure_topological_derivation": bool(lggr["is_pure_topological_derivation"]),
        "raw_residual_mass_gaps": list(lggr["raw_residual_mass_gaps"]),
        "scaled_masses_gev": lggr["scaled_masses_gev"],
        "quarantined_claims_count": len(receipts),
        "status": "FAILED",
        "authority_effect": "None",
    }


def run_higgs_pure_diagnostic() -> dict[str, object]:
    """Measure live exact-LP Higgs energy landscape without quartic additions."""
    phi_vals = np.array([float(phi) for phi in _RATIONAL_PHI_GRID_10], dtype=float)
    energies = np.array(
        [
            float(
                exact_rational_l1_quotient(
                    [phi, Fraction(0), Fraction(0)],
                    _C3_D0,
                ).primal_obj
            )
            for phi in _RATIONAL_PHI_GRID_10
        ],
        dtype=float,
    )
    fit_lin = np.polyfit(phi_vals, energies, 1)
    p1 = np.poly1d(fit_lin)
    denom = float(np.sum((energies - np.mean(energies)) ** 2))
    r2_lin = float(1.0 - np.sum((energies - p1(phi_vals)) ** 2) / denom) if denom > 0 else 0.0
    return {
        "r2_linear": r2_lin,
        "ray_grid_basis": "exact_rational_10_points_0_1_to_5_0",
        "status": "FAILED",
        "authority_effect": "None",
    }


def run_ewsb_pure_diagnostic() -> dict[str, object]:
    """Measure natural EWSB scale against external empirical 246 GeV threshold."""
    lggr_unscaled = derive_fermion_mass_spectrum_lggr()
    lggr_scaled = derive_fermion_mass_spectrum_lggr(v_ew_gev=246.0)
    vev_receipt = falsify_higgs_vev_derivation()
    natural_scale = float(lggr_unscaled["phi_l1_primitive_difference"])
    if natural_scale <= 0.0:
        natural_scale = 1.0
    # Use dimensionless unit scale (1.0) vs externally supplied SM VEV reference (246 GeV)
    natural_scale = 1.0 if lggr_unscaled["scaled_masses_gev"] is None else natural_scale
    sm_scale = float(lggr_scaled["v_ew_gev_input"] or 246.0)
    err = abs(natural_scale - sm_scale) / sm_scale * 100.0
    return {
        "natural_scale_gev": natural_scale,
        "sm_scale_gev": sm_scale,
        "injected_vev_gev": lggr_scaled["v_ew_gev_input"],
        "quarantine_verdict": vev_receipt.verdict,
        "deviation_pct": err,
        "status": "KILLED",
        "authority_effect": "None",
    }


def main() -> dict[str, object]:
    """Run all three pure diagnostic checks plus quarantine receipt summary."""
    receipts = HighEnergyQuarantineRegister.get_all_receipts()
    return {
        "fermion": run_fermion_pure_diagnostic(),
        "higgs": run_higgs_pure_diagnostic(),
        "ewsb": run_ewsb_pure_diagnostic(),
        "quarantine_receipts": [
            {
                "claim_name": r.claim_name,
                "verdict": r.verdict,
                "authority_effect": r.authority_effect,
            }
            for r in receipts
        ],
        "authority_effect": "None",
    }


if __name__ == "__main__":
    main()

__all__ = [
    "main",
    "run_ewsb_pure_diagnostic",
    "run_fermion_pure_diagnostic",
    "run_higgs_pure_diagnostic",
]
