import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.TranslatesAndCutoffs
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.BumpFunction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximateIntegralNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.L_j35 (uf continuousAt_toUnit unit_open)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂ groupIntegrable_mono)
open GeneralLinearForms.Proofs₂.GammaFactorGrowth (toUnit_val_eq_self₂)

theorem pure_ne {α : Type} [MeasurableSpace α] (μ : Measure α) (r : α → ℝ) (ψ : α → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hi : Integrable (fun x => (r x : ℂ)) μ) (h1 : ∫ x, (r x : ℂ) ∂μ = 1) (hψ : Integrable ψ μ)
    (h : ∀ x, ‖ψ x - w * r x‖ ≤ ‖w‖ / 2 * r x) : ∫ x, ψ x ∂μ ≠ 0 := by
  intro h0
  have hr1 : ∫ x, r x ∂μ = 1 := by
    have := integral_ofReal (μ := μ) (f := r) (𝕜 := ℂ)
    have h2 : ((∫ x, r x ∂μ : ℝ) : ℂ) = 1 := this.symm.trans h1
    exact_mod_cast h2
  have hri : Integrable r μ := by simpa using hi.re
  have e : ∫ x, (ψ x - w * r x) ∂μ = - w := by
    rw [integral_sub hψ (hi.const_mul w), h0, integral_const_mul, h1]; simp
  have h2 := norm_integral_le_of_norm_le (hri.const_mul (‖w‖ / 2)) (Eventually.of_forall h)
  rw [e, norm_neg, integral_const_mul, hr1] at h2
  have : 0 < ‖w‖ := norm_pos_iff.2 hw
  linarith

theorem main : ArchimedeanConverse.BumpMeansNonzero := by
  intro n W ε hW h1 hε
  have hu : IsUnit (of ((1 : GL (Fin n) ℝ).val : Mx n ℝ)) := (1 : GL (Fin n) ℝ).isUnit
  have hc : ContinuousAt (fun X : Mx n ℝ => W (uf X)) ((1 : GL (Fin n) ℝ).val : Mx n ℝ) :=
    ContinuousAt.comp (g := W) hW.continuousAt (continuousAt_toUnit _ hu)
  have hw0 : 0 < ‖W 1‖ := norm_pos_iff.2 h1
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hc (‖W 1‖ / 2) (by positivity)
  refine ⟨min ε (δ / 2), lt_min hε (by positivity), min_le_left _ _, ?_⟩
  intro b hbm hb0 hbs hbi hb1
  have near : ∀ g, b g ≠ 0 → ‖W g - W 1‖ ≤ ‖W 1‖ / 2 := by
    intro g hg
    have h3 : @dist (Mx n ℝ) _ g.val (1 : GL (Fin n) ℝ).val < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => (dist_pi_le_iff (by positivity)).2 fun j => ?_) (half_lt_self hδ)
      rw [dist_eq_norm]; exact (hbs g hg i j).trans (min_le_right _ _)
    have h4 := hd h3
    rw [toUnit_val_eq_self₂, toUnit_val_eq_self₂, dist_eq_norm] at h4; exact h4.le
  have hWb : IGc volume (fun x => W x * b x) := by
    refine groupIntegrable_mono volume (F' := fun x => (b x : ℂ)) (3 / 2 * ‖W 1‖) (hW.measurable.mul (Complex.measurable_ofReal.comp hbm)) (fun y => ?_) hbi
    rw [norm_mul]
    by_cases hy : b y = 0
    · simp [hy]
    · have h5 : ‖W y‖ ≤ 3 / 2 * ‖W 1‖ := by
        have := norm_add_le (W y - W 1) (W 1)
        rw [sub_add_cancel] at this
        linarith [near y hy]
      exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  have hr : ∀ X : Mx n ℝ, ex0 (fun x => (b x : ℂ)) X / md (of X).det ^ n =
      (((if IsUnit (of X) then b (uf X) else 0) / md (of X).det ^ n : ℝ) : ℂ) := by
    intro X
    by_cases h : IsUnit (of X)
    · rw [extendByZero_of_isUnit _ h, if_pos h]; push_cast; rfl
    · rw [extendByZero_eq_zero_of_not_isUnit₂ _ h, if_neg h]; simp
  unfold IGc at hbi hWb
  unfold GeneralLinearIntegral at hb1 ⊢
  simp only [hr] at hbi hb1
  refine pure_ne _ _ _ (W 1) h1 hbi hb1 hWb fun X => ?_
  have hm : 0 ≤ md (of X).det ^ n := by unfold md; positivity
  by_cases h : IsUnit (of X)
  · rw [extendByZero_of_isUnit _ h, if_pos h]
    have e : W (uf X) * (b (uf X) : ℂ) / (md (of X).det : ℂ) ^ n - W 1 * ((b (uf X) / md (of X).det ^ n : ℝ) : ℂ) =
        (W (uf X) - W 1) * ((b (uf X) / md (of X).det ^ n : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hb0 _) hm)]
    by_cases hy : b (uf X) = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (near _ hy) (div_nonneg (hb0 _) hm)
  · rw [extendByZero_eq_zero_of_not_isUnit₂ _ h, if_neg h]; simp

end GeneralLinearForms.Proofs₂.ApproximateIntegralNonvanishing
