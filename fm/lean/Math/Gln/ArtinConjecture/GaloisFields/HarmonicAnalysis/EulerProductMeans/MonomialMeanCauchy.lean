import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.WeightedMeanCauchy
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem mono_cauchy [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam)
    (s : Set (B.P → ℂ)) (ε : B.V → ℝ) (hε0 : ∀ v, 0 ≤ ε v) (hεs : Summable ε)
    (hb : ∀ (t : ℕ) v, ∀ a ∈ s, ‖∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v - 1‖ ≤ ε v)
    (A : B.V → ℝ) (hA : ∀ v (t : ℕ), ∀ a ∈ s, ∀ h, ‖LocalGroupFactor W i v (part 0 t a) h‖ ≤ A v)
    (hcau : ∀ v, ∀ δ > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ t' ≥ T, ∀ a ∈ s, ∀ h,
      ‖LocalGroupFactor W i v (part 0 t a) h - LocalGroupFactor W i v (part 0 t' a) h‖ ≤ δ)
    (μ : B.P →₀ ℕ) :
    UniformCauchySeqOn (fun t a => W.meanTr i (fun g => mono (fun p => W.x i p g) μ) t a) atTop s := by
  set Cf : ℝ := ∏ p ∈ μ.support, ((W.N : ℝ) + 1) ^ μ p with hCf
  have hCf0 : 0 ≤ Cf := Finset.prod_nonneg fun p _ => by positivity
  set ε' : B.V → ℝ := fun v => ε v + if v ∈ s0 μ then Cf * max (A v) 0 + 1 else 0 with hε'
  have hε'0 : ∀ v, 0 ≤ ε' v := fun v => by
    simp only [hε']
    have := hε0 v
    split_ifs <;> positivity
  have hε's : Summable ε' :=
    hεs.add (summable_of_ne_finset_zero (s := s0 μ) fun v hv => if_neg hv)
  have hu := unif_prod (fun (t : ℕ) v a => ∫ h, fv W i μ v h * LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v) _ s ε'
    hε'0 hε's ?_ (fun v => ucs_tendsto _ s (w_cauchy W i s v (fv W i μ v) (measurable_fv W i μ v) Cf
      (norm_fv_le_prod W i μ v) (fun t a => localGroupFactor_meas W i v _ (part_finite hAx a t)) (A v) (hA v) (hcau v)))
    (fun t => PlacesOfNormLe₂ hAx t ∪ s0 μ) ?_
  · simpa only [meanTr_mono W hAx] using hu
  · intro t v a ha
    by_cases hv : v ∈ s0 μ
    · have hw : ‖∫ h, fv W i μ v h * LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v‖ ≤ Cf * max (A v) 0 := by
        have hpt : ∀ h, ‖fv W i μ v h * LocalGroupFactor W i v (part 0 t a) h‖ ≤ Cf * max (A v) 0 := fun h => by
          rw [norm_mul]
          exact mul_le_mul (norm_fv_le_prod W i μ v h) ((hA v t a ha h).trans (le_max_left _ _)) (norm_nonneg _) hCf0
        have := norm_integral_le_of_norm_le_const (μ := W.hμ v) (Eventually.of_forall hpt)
        rwa [probReal_univ, mul_one] at this
      have := norm_sub_le (∫ h, fv W i μ v h * LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v) 1
      simp only [hε', if_pos hv, norm_one] at this ⊢
      linarith [hε0 v]
    · simp only [hε', if_neg hv, add_zero, fv_eq_one_of_not_mem W i μ v hv, one_mul]
      exact hb t v a ha
  · intro t v hv a _
    rw [Finset.mem_union, not_or] at hv
    simp only [fv_eq_one_of_not_mem W i μ v hv.2, one_mul]
    exact localGroupFactor_far W i v a t (lt_q_of_notMem_boundedPlaces hAx t v hv.1)

end ArtinGaloisProofs.FactorizationOverPlaces
