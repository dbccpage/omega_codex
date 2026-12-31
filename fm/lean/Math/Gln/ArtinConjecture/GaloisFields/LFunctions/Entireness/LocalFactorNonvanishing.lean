import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entLocE
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par

theorem exists_Linv_ne_zero {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (Φ : x.W) : ∃ s : ℂ, V.WeilDeligneLFactorInv Φ s ≠ 0 := by
  obtain ⟨P, hP, hs⟩ := ArtinGaloisProofs.e_loc3.inverse_lFactor_eq_polynomial_eval V Φ
  have h1 : (1 : ℝ) < x.q := by
    have h0 : x.q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 x.v.ne_bot
    have h1 : x.q ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 x.v.isPrime.ne_top
    exact_mod_cast (show 1 < x.q by omega)
  have ht : Tendsto (fun t : ℕ => ((x.q : ℂ) ^ (-(t : ℂ)))) atTop (𝓝 0) := by
    have h2 : ‖((x.q : ℂ))⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ h1
    refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2).congr fun t => ?_
    rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
  have h3 := (P.continuous.tendsto 0).comp ht
  rw [hP] at h3
  obtain ⟨t, h⟩ := (h3.eventually_ne one_ne_zero).exists
  exact ⟨(t : ℂ), by rw [hs]; exact h⟩

end ArtinGaloisProofs.entLocE

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par in
theorem ArtinGalois.FamilyConductorBounds.entLocE_holds : ArtinGalois.FamilyConductorBounds.EntLocE := by
  unfold ArtinGalois.FamilyConductorBounds.EntLocE
  intros
  refine ⟨0, ?_⟩
  intros
  exact ⟨ArtinGaloisProofs.FunctionalEquationGammaDivision.diff_invLFactorInfinite _, fun v => ⟨ArtinGaloisProofs.FunctionalEquationGammaDivision.differentiable_inverseLFactor₂ _ _, ArtinGaloisProofs.entLocE.exists_Linv_ne_zero _ _⟩⟩
