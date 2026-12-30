import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Abel.WeylCauchyKernel.KernelIntegral

private theorem kernel_sub_swap (w z : ℂ) : PlaneK (w - z) = -PlaneK (z - w) := by
  unfold PlaneK
  rw [← neg_sub z w, mul_neg, inv_neg]

private theorem measurable_kernel : Measurable PlaneK := by
  unfold PlaneK
  fun_prop

private theorem norm_kernel_le {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ ‖w‖) :
    ‖PlaneK w‖ ≤ π⁻¹ * δ⁻¹ := by
  rw [Plane_K_norm]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ hw) (by positivity)

theorem integral_mul_integral_kernel {G ψ : ℂ → ℂ} {c : ℂ} {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (hG : Integrable G) (hG0 : ∀ w ∈ ball c r₁, G w = 0) (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ ball c r₀) :
    ∫ w, G w * ∫ z, PlaneK (w - z) * ψ z = -∫ z, ψ z * ∫ w, G w * PlaneK (z - w) := by
  have hδ : 0 < r₁ - r₀ := sub_pos.2 hr
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall c r₀).of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans ball_subset_closedBall)
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψc
  set M : ℝ := π⁻¹ * (r₁ - r₀)⁻¹ with hM
  have key : ∀ w z, G w ≠ 0 → ψ z ≠ 0 → ‖PlaneK (w - z)‖ ≤ M := by
    intro w z hw hz
    have hw' : r₁ ≤ dist w c := by
      by_contra h
      exact hw (hG0 w (mem_ball.2 (lt_of_not_ge h)))
    have hz' : dist z c < r₀ := mem_ball.1 (hψs (subset_tsupport ψ hz))
    refine norm_kernel_le hδ ?_
    have := dist_triangle w z c
    rw [← dist_eq_norm]
    linarith
  have hint : Integrable (Function.uncurry fun w z => G w * (PlaneK (w - z) * ψ z))
      (volume.prod volume) := by
    refine Integrable.mono' ((hG.norm.mul_prod hψi.norm).const_mul M) ?_ (Eventually.of_forall fun p => ?_)
    · exact (hG.aestronglyMeasurable.comp_fst (ν := volume)).mul
        ((measurable_kernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
          (hψ.comp continuous_snd).aestronglyMeasurable)
    · obtain ⟨w, z⟩ := p
      simp only [Function.uncurry_apply_pair, norm_mul]
      by_cases hw : G w = 0
      · simp [hw]
      by_cases hz : ψ z = 0
      · simp [hz]
      calc ‖G w‖ * (‖PlaneK (w - z)‖ * ‖ψ z‖) = ‖PlaneK (w - z)‖ * (‖G w‖ * ‖ψ z‖) := by ring
        _ ≤ M * (‖G w‖ * ‖ψ z‖) := mul_le_mul_of_nonneg_right (key w z hw hz) (by positivity)
  have h1 : ∫ w, G w * ∫ z, PlaneK (w - z) * ψ z = ∫ w, ∫ z, G w * (PlaneK (w - z) * ψ z) := by
    congr 1
    funext w
    rw [integral_const_mul]
  rw [h1, integral_integral_swap hint, ← integral_neg]
  congr 1
  funext z
  rw [← integral_const_mul, ← integral_neg]
  congr 1
  funext w
  rw [kernel_sub_swap]
  ring

theorem differentiableOn_integral_mul_kernel {G : ℂ → ℂ} {c : ℂ} {r : ℝ} (hG : Integrable G)
    (hG0 : ∀ w ∈ ball c r, G w = 0) :
    DifferentiableOn ℂ (fun z => ∫ w, G w * PlaneK (z - w)) (ball c r) := by
  intro z₀ hz₀
  have hd : dist z₀ c < r := mem_ball.1 hz₀
  set δ : ℝ := (r - dist z₀ c) / 2 with hδd
  have hδ : 0 < δ := by rw [hδd]; linarith
  have far : ∀ x ∈ ball z₀ δ, ∀ a, G a ≠ 0 → δ ≤ ‖x - a‖ := by
    intro x hx a ha
    have ha' : r ≤ dist a c := by
      by_contra h
      exact ha (hG0 a (mem_ball.2 (lt_of_not_ge h)))
    have hx' : dist x z₀ < δ := mem_ball.1 hx
    have t1 := dist_triangle a x c
    have t2 := dist_triangle x z₀ c
    rw [← dist_eq_norm, dist_comm]
    linarith
  have hmeasK : ∀ x, AEStronglyMeasurable (fun a => PlaneK (x - a)) volume := fun x =>
    (measurable_kernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hderiv : ∀ a, ∀ x ∈ ball z₀ δ, HasDerivAt (fun x => G a * PlaneK (x - a))
      (G a * (-(π : ℂ) / ((π : ℂ) * (x - a)) ^ 2)) x := by
    intro a x hx
    by_cases ha : G a = 0
    · simp only [ha, zero_mul]
      exact hasDerivAt_const x (0 : ℂ)
    have hne : (π : ℂ) * (x - a) ≠ 0 := by
      have hxa := far x hx a ha
      have h0 : x - a ≠ 0 := by
        intro h
        rw [h, norm_zero] at hxa
        linarith
      exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) h0
    have h1 : HasDerivAt (fun x : ℂ => (π : ℂ) * (x - a)) (π : ℂ) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (π : ℂ)
    exact (h1.inv hne).const_mul (G a)
  have hbound : ∀ a, ∀ x ∈ ball z₀ δ,
      ‖G a * (-(π : ℂ) / ((π : ℂ) * (x - a)) ^ 2)‖ ≤ ‖G a‖ * (π / (π * δ) ^ 2) := by
    intro a x hx
    by_cases ha : G a = 0
    · simp [ha]
    have hxa := far x hx a ha
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have : (π * δ) ^ 2 ≤ (π * ‖x - a‖) ^ 2 := by gcongr
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
  have hFint : Integrable (fun a => G a * PlaneK (z₀ - a)) := by
    refine Integrable.mono' (hG.norm.mul_const (π⁻¹ * δ⁻¹)) (hG.aestronglyMeasurable.mul (hmeasK z₀))
      (Eventually.of_forall fun a => ?_)
    by_cases ha : G a = 0
    · simp [ha]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_kernel_le hδ (far z₀ (mem_ball_self hδ) a ha)) (norm_nonneg _)
  have hF'meas : AEStronglyMeasurable (fun a => G a * (-(π : ℂ) / ((π : ℂ) * (z₀ - a)) ^ 2)) volume :=
    hG.aestronglyMeasurable.mul (by fun_prop : Measurable fun a : ℂ => -(π : ℂ) / ((π : ℂ) * (z₀ - a)) ^ 2).aestronglyMeasurable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x a => G a * PlaneK (x - a))
    (F' := fun x a => G a * (-(π : ℂ) / ((π : ℂ) * (x - a)) ^ 2)) (x₀ := z₀)
    (bound := fun a => ‖G a‖ * (π / (π * δ) ^ 2)) (ball_mem_nhds z₀ hδ)
    (Eventually.of_forall fun x => hG.aestronglyMeasurable.mul (hmeasK x)) hFint hF'meas
    (Eventually.of_forall fun a x hx => hbound a x hx) (hG.norm.mul_const _)
    (Eventually.of_forall fun a x hx => hderiv a x hx)
  exact this.2.differentiableAt.differentiableWithinAt

end Abel.WeylCauchyKernel.KernelIntegral

end AbcNumberFields.Torelli
