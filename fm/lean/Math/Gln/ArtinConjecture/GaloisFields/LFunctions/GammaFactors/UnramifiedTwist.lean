import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.NormalisedFactors
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
namespace ArtinGaloisProofs.UnramifiedTwistGammaFactor

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2
  intro a ε rr hL x D m σ hσ hm
  obtain ⟨Φ₀, hΦ₀⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob x
  obtain ⟨b, f, hb, hX⟩ := x_mono hL D σ hσ hm hΦ₀
  refine ⟨b, f, -f, fun N τ ts hmN hτ hc hts hT hU => ?_⟩
  obtain ⟨hUnr, htr⟩ := hU a ε rr hL
  obtain ⟨U, hTen⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ (rr x N τ) (rr x m σ)
  obtain ⟨U', hD⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex U
  have hE := eps_num hL.2.1 D hUnr hTen hΦ₀ ts hc htr hX
  have hprod : ts.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => hts 0 h0 rfl
  have key : ∀ Φ : x.W, deg Φ = -1 → (∀ s, ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = U.eps ε Φ D.ψ s) ∧
      ∀ s, ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ s = U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s / U'.WeilDeligneLFactorInv Φ (1 - s) := by
    intro Φ hΦ
    have hLE := hL.2.2.pair x D N m τ σ U U' Φ hm hτ hσ hTen hD hΦ
    have hNF : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ) :=
      ⟨ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U Φ, ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U' Φ, b ^ N * ts.prod ^ f, (N : ℤ) * f,
        mul_ne_zero (pow_ne_zero _ hb) (zpow_ne_zero _ hprod), fun s => by
          rw [ArtinGaloisProofs.EpsilonGammaBounds.eps_phi U (hΦ.trans hΦ₀.symm), hE s]⟩
    exact eps_gam D hmN hm τ σ hLE hNF
  refine ⟨fun s => ?_, fun Φ hΦ Vd hVd s => ?_, fun τ' hτ' => ?_⟩
  · rw [(key Φ₀ hΦ₀).1 s, hE s, ← Complex.cpow_int_mul]
    congr 2
    push_cast; ring
  · obtain ⟨Wd, hWd⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex (rr x N τ)
    have hTd := ArtinGaloisProofs.FunctionalEquationOperations.isTensor_dual hTen hWd hVd hD
    obtain ⟨hWu, hWtr⟩ := dual_ps hUnr hWd ts hc htr
    rw [(key Φ hΦ).2 s, ← (key Φ hΦ).1 s, inv_lFactor_eq_prod_detOn ε D hUnr hTen hΦ ts hc htr s,
      inv_lFactor_eq_prod_detOn ε D hWu hTd hΦ (ts.map (·⁻¹)) (by rw [Multiset.card_map, hc]) hWtr (1 - s)]
    unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.frobeniusDetProduct ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.dualFrobeniusDetProduct
    rw [Multiset.map_map]
    rfl
  · intro a' ε' r' hL'
    obtain ⟨hU1, htr1⟩ := hU a' ε' r' hL'
    exact dual_ps hU1 (hL'.2.2.dual x N τ τ' hτ') ts hc htr1

end ArtinGaloisProofs.UnramifiedTwistGammaFactor

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.gamUnr2_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2 := ArtinGaloisProofs.UnramifiedTwistGammaFactor.main
