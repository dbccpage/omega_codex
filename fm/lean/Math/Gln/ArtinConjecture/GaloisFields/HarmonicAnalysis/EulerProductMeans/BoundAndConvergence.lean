import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.LocalFactorCauchy
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

def LocMean (ϑ : ℝ) : Prop := ∀ M : ℝ, 0 ≤ M → ∃ ε : B.V → ℝ, (∀ v, 0 ≤ ε v) ∧ Summable ε ∧
  ∀ (i : W.Fam) (t : ℕ) (v : B.V) (a : B.P → ℂ), (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2)) →
    ‖∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v - 1‖ ≤ ε v

theorem mean_bounded_and_tendstoUniformlyOn [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts)
    (hloc : LocMean W c.ϑ) : ∀ M : ℝ, ∃ K, ∀ i,
      let ball := {a : B.P → ℂ | ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)}
      (∀ a ∈ ball, ‖W.placewiseMean i 1 a‖ ≤ K) ∧ ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l,
        TendstoUniformlyOn (fun t a => W.meanTr i f t a) (W.placewiseMean i f) atTop ball := by
  intro M
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  obtain ⟨ε, hε0, hεs, hb⟩ := hloc M' hM'
  refine ⟨Real.exp (∑' v, ε v), fun i => ?_⟩
  set s' : Set (B.P → ℂ) := {a | ∀ p, ‖a p‖ ≤ M' * (nm p : ℝ) ^ (-c.ϑ / 2)}
  have hsub : {a : B.P → ℂ | ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)} ⊆ s' := fun a ha p =>
    (ha p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hb' : ∀ (t : ℕ) v, ∀ a ∈ s', ‖∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v - 1‖ ≤ ε v :=
    fun t v a ha => hb i t v a ha
  have hA : ∀ v (t : ℕ), ∀ a ∈ s', ∀ h, ‖LocalGroupFactor W i v (part 0 t a) h‖ ≤ Real.exp (LocalExponentBound W v M' c.ϑ) :=
    fun v t a ha h => loc_A W hAx hM' hϑ i v t a ha h
  have hcau := fun v => loc_cau W hAx hM' hϑ i v s' fun a ha => ha
  refine ⟨fun a ha => (mean_one W hAx s' i ε hε0 hεs hb' fun v => ?_).2 a (hsub ha), fun l _ f hf =>
    (tendstoUniformlyOn_truncatedMean_of_boundedLength W hAx i s' ε hε0 hεs hb' _ hA hcau l f hf).mono hsub⟩
  have := w_cauchy W i s' v (fun _ => 1) measurable_const 1 (fun _ => by simp)
    (fun t a => localGroupFactor_meas W i v _ (part_finite hAx a t)) _ (hA v) (hcau v)
  simpa only [one_mul] using this

end ArtinGaloisProofs.FactorizationOverPlaces
