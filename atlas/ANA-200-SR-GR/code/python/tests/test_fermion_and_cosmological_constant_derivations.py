"""Unit tests for Fermion Mass Spectrum and Cosmological Constant L1 Derivations (GR-002).

Verifies certified exact-LP residuals, spectral eigenvalues, and absence of
unverified Lean 4 witness claims or overclaiming derivation flags.
AuthorityEffect: None.
"""

import pytest

from gr_l1.application.fences.l1_topological_defects import (
    derive_cosmological_constant_residual,
    derive_fermion_mass_spectrum_lggr,
    evaluate_c3_hodge_split_inflation,
)


def test_c3_hodge_split_inflation_sharp_ceiling() -> None:
    res = evaluate_c3_hodge_split_inflation(cochain_omega=[0.0, 1.0, 0.0])

    assert res["r_split"] == pytest.approx(7.0 / 3.0, abs=1e-12)
    assert res["r_rep"] == pytest.approx(1.0, abs=1e-12)
    assert res["phi_1"] == pytest.approx(1.0, abs=1e-12)
    assert res["is_certified"] is True
    assert res["duality_gap"] == 0.0
    assert res["is_sharp_c3_ceiling"] is True
    assert res["authority"] == "None"


def test_fermion_mass_spectrum_lggr_witness_and_structure() -> None:
    res = derive_fermion_mass_spectrum_lggr(cochain_1cycle=[1.0, 1.0, 1.0], v_ew_gev=246.0)

    assert "lean4_proof_witness" not in res
    assert res["is_certified"] is True
    assert res["duality_gap"] == 0.0
    assert len(res["z3_spectral_eigenvalues"]) == 3
    assert len(res["raw_residual_mass_gaps"]) == 3
    assert res["raw_residual_mass_gaps"][0] == pytest.approx(0.0, abs=1e-12)
    assert res["raw_residual_mass_gaps"][1] > 0.0
    assert res["raw_residual_mass_gaps"][2] > 0.0
    assert res["scaled_masses_gev"] is not None
    assert res["is_pure_topological_derivation"] is False
    assert res["authority"] == "None"


def test_cosmological_constant_residual_witness_and_structure() -> None:
    res = derive_cosmological_constant_residual(
        hinge_valencies_4d=[5, 4, 5, 4], immirzi_gamma=0.274066, cell_volume_l_p4=1.0
    )

    assert "lean4_proof_witness" not in res
    assert res["is_dark_energy_derived"] is False
    assert "dark energy" not in str(res["track_a_classification"]).lower()
    assert res["lambda_residual_density"] > 0.0
    assert len(res["epsilon_4d_rad"]) == 4
    assert res["authority"] == "None"


def test_canonical_default_invocations() -> None:
    res_f = derive_fermion_mass_spectrum_lggr()
    assert "raw_residual_mass_gaps" in res_f
    assert res_f["is_certified"] is True
    assert res_f["authority"] == "None"

    res_l = derive_cosmological_constant_residual()
    assert "lambda_residual_density" in res_l
    assert res_l["is_dark_energy_derived"] is False
    assert res_l["authority"] == "None"
