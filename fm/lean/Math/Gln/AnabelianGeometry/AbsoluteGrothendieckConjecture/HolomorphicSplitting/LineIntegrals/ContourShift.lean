import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.IntermediateStatements

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.HolomorphicLineIntegrals
open MeasureTheory Filter Topology Complex
noncomputable section

theorem sub_eq_I_smul_of_rectangle_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B V V' : E)
    (h : A - B + I • V' - I • V = 0) : V' - V = I • (A - B) := by
  have k2 : I • V' - I • V = -(A - B) := eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
  rw [← smul_sub] at k2
  calc V' - V = (-I) • (I • (V' - V)) := by rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    _ = (-I) • -(A - B) := by rw [k2]
    _ = I • (A - B) := by rw [smul_neg, neg_smul, neg_neg]

theorem verticalLine_contour_shift : Shift_Cut := by
  intro E _ _ _ s x x' t C f hsx hxx' hx't hf hb
  have hsub : ∀ u : ℂ, x ≤ u.re → u.re ≤ x' → u ∈ OpenVerticalStrip s t :=
    fun u h1 h2 => ⟨by linarith, by linarith⟩
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb (x : ℂ) (by simp) (by simp [hxx']))
    simpa using h
  have hfc : ContinuousOn f (OpenVerticalStrip s t) := hf.continuousOn
  have hint : ∀ a : ℝ, x ≤ a → a ≤ x' → Integrable (fun y : ℝ => f (a + y * I)) := by
    intro a h1 h2
    have hc : Continuous (fun y : ℝ => f (a + y * I)) :=
      hfc.comp_continuous (by fun_prop) (fun y => hsub _ (by simp [h1]) (by simp [h2]))
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C) hc.aestronglyMeasurable ?_
    refine Eventually.of_forall (fun y => ?_)
    have h := hb (a + y * I) (by simp [h1]) (by simp [h2])
    simpa [div_eq_mul_inv] using h
  have hhor : ∀ h : ℝ, ‖∫ v in x..x', f (v + h * I)‖ ≤ C / (1 + h ^ 2) * |x' - x| := by
    intro h
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv => ?_)
    rw [Set.uIoc_of_le hxx'] at hv
    have h' := hb (v + h * I) (by simp; exact hv.1.le) (by simp; exact hv.2)
    simpa using h'
  have hrect : ∀ T : ℝ, (∫ y in (-T)..T, f (x' + y * I)) - (∫ y in (-T)..T, f (x + y * I)) =
      I • ((∫ v in x..x', f (v + (-T : ℝ) * I)) - (∫ v in x..x', f (v + (T : ℝ) * I))) := by
    intro T
    have H : DifferentiableOn ℂ f (Set.uIcc x x' ×ℂ Set.uIcc (-T) T) := by
      refine hf.mono (fun u hu => ?_)
      rw [mem_reProdIm, Set.uIcc_of_le hxx'] at hu
      exact hsub u hu.1.1 hu.1.2
    have key : (∫ v in x..x', f (v + (-T : ℝ) * I)) - (∫ v in x..x', f (v + (T : ℝ) * I)) +
        I • (∫ y in (-T)..T, f (x' + y * I)) - I • (∫ y in (-T)..T, f (x + y * I)) = 0 :=
      integral_boundary_rect_eq_zero_of_differentiableOn f ⟨x, -T⟩ ⟨x', T⟩ H
    exact sub_eq_I_smul_of_rectangle_eq_zero _ _ _ _ key
  have h1 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f (x + y * I)) atTop
      (𝓝 (∫ y : ℝ, f (x + y * I))) :=
    intervalIntegral_tendsto_integral (hint x le_rfl hxx') tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f (x' + y * I)) atTop
      (𝓝 (∫ y : ℝ, f (x' + y * I))) :=
    intervalIntegral_tendsto_integral (hint x' hxx' le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hb0 : Tendsto (fun T : ℝ => 2 * (C / (1 + T ^ 2) * |x' - x|)) atTop (𝓝 0) := by
    have hg : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)
    have := ((tendsto_const_nhds (x := C)).div_atTop hg).mul_const |x' - x|
    simpa using this.const_mul 2
  have h0 : Tendsto (fun T : ℝ => (∫ y in (-T)..T, f (x' + y * I)) - (∫ y in (-T)..T, f (x + y * I)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hb0
    rw [hrect T, norm_smul, norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have ha := hhor (-T)
    have hb' := hhor T
    rw [neg_sq] at ha
    linarith
  have := tendsto_nhds_unique (h2.sub h1) h0
  exact (sub_eq_zero.1 this).symm

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.HolomorphicLineIntegrals
