import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.CoefficientLength
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.A6Poly

theorem ArtinGalois.MeanValueTheory.poly_holds : ArtinGalois.MeanValueTheory.Poly := by
  intro hM B c W hB hW
  have hv := hW.prob
  have hP : IsProbabilityMeasure W.μK := by
    unfold TowerWithFamilies.μK
    infer_instance
  refine ⟨hP, fun i => ⟨compactLengthSpace_monotone W i, len_mono W i, fun p g => ⟨x_conj W i p g, x_norm W i p g⟩, ?_, ?_,
    fun l => len_finite W hM hB hW i l, fun l hl μ hμ => coeff_QuadraticExpSeries W hM hB hW i hl μ hμ⟩⟩
  · intro l f hf
    exact ⟨(measurableBounded_of_mem_compactLengthSpace W i hf).1, (measurableBounded_of_mem_compactLengthSpace W i hf).2, star_mem_compactLengthSpace W hM hB i hf, lift W hM hB hW i hf,
      fun l' f' hf' => mul_mem_compactLengthSpace W hM hB i hf hf'⟩
  · intro l f hf
    obtain ⟨m1, M, m2⟩ := measurableBounded_of_mem_lengthSpace W hM hB hW i hf
    have bdd : ∀ p : ℝ, 1 ≤ p → ∀ (F : W.Pt i → ℂ) (M' : ℝ), (∀ z, ‖F z‖ ≤ M') →
        ∀ o, W.integralLpNorm p (fun g => F (o, g)) ≤ W.nrm i p F := by
      intro p hp F M' hF o
      refine le_ciSup (f := fun o => W.integralLpNorm p fun g => F (o, g)) ⟨|M'|, ?_⟩ o
      rintro _ ⟨o', rfl⟩
      exact compactNorm_le_of_norm_le W hp (abs_nonneg _) fun g => (hF (o', g)).trans (le_abs_self _)
    have nn : ∀ (p : ℝ) (F : W.Pt i → ℂ), 0 ≤ W.nrm i p F := fun p F =>
      Real.iSup_nonneg fun o => compactNorm_nonneg W p _
    refine ⟨m1, ⟨M, m2⟩, len_star W hM hB hW i hf, fun o => len_slice W hM hB hW i hf o,
      fun p hp o => bdd p hp f M m2 o, fun l' f' hf' => ⟨len_mul W hM hB hW i hf hf', ?_, ?_⟩⟩
    · obtain ⟨m1', M', m2'⟩ := measurableBounded_of_mem_lengthSpace W hM hB hW i hf'
      refine Real.iSup_le (fun o => ?_) (add_nonneg (nn _ _) (nn _ _))
      exact (compactNorm_two_add_le W (measurableBounded_of_mem_compactLengthSpace W i (len_slice W hM hB hW i hf o))
        (measurableBounded_of_mem_compactLengthSpace W i (len_slice W hM hB hW i hf' o))).trans
        (add_le_add (bdd 2 (by norm_num) f M m2 o) (bdd 2 (by norm_num) f' M' m2' o))
    · obtain ⟨m1', M', m2'⟩ := measurableBounded_of_mem_lengthSpace W hM hB hW i hf'
      refine Real.iSup_le (fun o => ?_) (mul_nonneg (nn _ _) (nn _ _))
      exact (compactNorm_two_mul_le W (measurableBounded_of_mem_compactLengthSpace W i (len_slice W hM hB hW i hf o))
        (measurableBounded_of_mem_compactLengthSpace W i (len_slice W hM hB hW i hf' o))).trans
        (mul_le_mul (bdd 4 (by norm_num) f M m2 o) (bdd 4 (by norm_num) f' M' m2' o) (compactNorm_nonneg W _ _) (nn _ _))
