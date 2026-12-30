import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.NormalisedFactors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.IrreducibleTensor
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
namespace ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces
variable {x : LocalCorrespondence.LF}

theorem gam_eps {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {rr : Rec} (hL : IsLocalLanglandsData a ε rr) (D : Ms x) {N m : ℕ} (hm : 0 < m) (hmN : m < N)
    (τ τd : Irr x N) (σ : Irr x m) (hτ : τ.SC) (hτd : τd.SC) (hd : τ.IsDual τd) (hτg : τ.Generic)
    (hσg : σ.Generic) :
    (∀ s, ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s) ∧
      ∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧ ∀ s, ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = c * ((x.q : ℂ) ^ (-s)) ^ j := by
  have hN : 0 < N := lt_trans hm hmN
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob x
  obtain ⟨U, hTen⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ (rr x N τ) (rr x m σ)
  obtain ⟨U', hD⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex U
  obtain ⟨Vd, hVd⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex (rr x m σ)
  have hLE := hL.2.2.pair x D N m τ σ U U' Φ hm hτg hσg hTen hD hΦ
  have hIT : ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor := ArtinGalois.BaseChangeLemmaOfInputs.irreducibleTensorLFactorClaim_holds
  have hirr : (rr x N τ).Irr := (hL.2.2.sc x N τ hN).1 hτ
  have hirrd : (rr x N τd).Irr := (hL.2.2.sc x N τd hN).1 hτd
  have hWd : (rr x N τ).IsDual (rr x N τd) := hL.2.2.dual x N τ τd hd
  have hTd := ArtinGaloisProofs.FunctionalEquationOperations.isTensor_dual hTen hWd hVd hD
  have h1 : ∀ s, U.WeilDeligneLFactorInv Φ s = 1 := fun s => hIT x N m (rr x N τ) (rr x m σ) U hmN hirr hTen Φ s hΦ
  have h2 : ∀ s, U'.WeilDeligneLFactorInv Φ s = 1 := fun s => hIT x N m (rr x N τd) Vd U' hmN hirrd hTd Φ s hΦ
  obtain ⟨ω, hω⟩ := ArtinGaloisProofs.a5_cc.cc_of σ
  have hFE := (hLE ω hω).1 hmN
  obtain ⟨C, j, hC, hj⟩ := ArtinGaloisProofs.a5_fac.epsilon_eq_monomial_of_functionalEquation hFE
  have hk : ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hmono : ∀ s, U.eps ε Φ D.ψ s = (((ω (-1) : ℂˣ) : ℂ) ^ (N - 1))⁻¹ * C * ((x.q : ℂ) ^ (-s)) ^ j := by
    intro s
    have := hj s
    rw [mul_assoc, ← this]
    field_simp
  have hNF : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ) :=
    ⟨ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U Φ, ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U' Φ, (((ω (-1) : ℂˣ) : ℂ) ^ (N - 1))⁻¹ * C, j,
      mul_ne_zero (inv_ne_zero hk) hC, hmono⟩
  obtain ⟨e1, e2⟩ := ArtinGaloisProofs.UnramifiedTwistGammaFactor.eps_gam D hmN.le hm τ σ hLE hNF
  refine ⟨fun s => ?_, _, j, mul_ne_zero (inv_ne_zero hk) hC, fun s => (e1 s).trans (hmono s)⟩
  rw [e2 s, e1 s, h1, h2]
  simp

end ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces
