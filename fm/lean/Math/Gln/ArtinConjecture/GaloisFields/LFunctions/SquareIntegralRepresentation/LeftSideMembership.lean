import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.VanishingTerms
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem x_mem (p : B.P) (hp : pl p ∉ W.S) : (fun g => W.x i p g) ∈ W.LenK i (nm p) := by
  refine Submodule.subset_span ⟨Finsupp.single p 1, ?_, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]; exact hp
  · unfold len; rw [Finsupp.prod_single_index (by simp), pow_one]
  · funext g; rw [mono_single', pow_one]

theorem intS_slice_mem_lenK (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c) (o : W.Ω i) {U : Type}
    [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ) (S₂ : Finset (B.P →₀ ℕ)) (L₂ : ℝ)
    (hS₂ : ∀ μ ∈ S₂, (len μ : ℝ) ≤ L₂) (hz : ∀ μ ∉ S₂, monomialMoment m G a μ = 0) (hoff : ∀ u p, pl p ∈ W.S → a u p = 0) :
    (fun g => ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2) m G a (o, g)) ∈ W.LenK i L₂ := by
  rw [intS_eq_sum_monomialMoment_smul _ m G a S₂ hz]
  have e : (fun g => (∑ μ ∈ S₂, monomialMoment m G a μ • MvPowerSeries.coeff μ (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2)) (o, g)) =
      ∑ μ ∈ S₂, monomialMoment m G a μ • fun g => MvPowerSeries.coeff μ (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2) (o, g) := by
    funext g; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hs : ∃ p ∈ μ.support, pl p ∈ W.S
  · obtain ⟨p, hp, hpS⟩ := hs
    have : monomialMoment m G a μ = 0 := by
      unfold monomialMoment
      have : ∀ u, mono (a u) μ = 0 := fun u => by
        unfold mono Finsupp.prod
        refine Finset.prod_eq_zero hp ?_
        show a u p ^ μ p = 0
        rw [hoff u p hpS, zero_pow (Finsupp.mem_support_iff.mp hp)]
      simp [this]
    rw [this, zero_smul]; exact Submodule.zero_mem _
  · push Not at hs
    refine Submodule.smul_mem _ _ ?_
    have hc := ((hPoly B c W hPax hA3).2 i).2.2.2.2.2.2 (fun p (z : W.Pt i) => W.x i p z.2) (fun p hp =>
      (((hPoly B c W hPax hA3).2 i).2.2.2.1 (nm p) _ (x_mem W i p hp)).2.2.2.1) μ hs
    exact ((hPoly B c W hPax hA3).2 i).1 (hS₂ μ hμ) (len_slice W c i hPoly hPax hA3 hc o)

end world
end ArtinGaloisProofs.A6Flat
