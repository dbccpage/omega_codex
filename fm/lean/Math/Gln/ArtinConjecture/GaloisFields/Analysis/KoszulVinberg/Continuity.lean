import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergContinuity
open Filter Topology MeasureTheory

lemma int_exp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (r : ℝ) (hr : 0 < r) :
    Integrable (fun y : V => Real.exp (-(r * ‖y‖))) := by
  set N : ℕ := Module.finrank ℝ V + 1
  have h : (Module.finrank ℝ V : ℝ) < (N : ℝ) := by simp [N]
  refine ((integrable_one_add_norm (μ := (volume : Measure V)) h).const_mul
    (Real.exp r * (N.factorial : ℝ) / r ^ N)).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  have hy : 0 < 1 + ‖y‖ := by positivity
  have e := Real.pow_div_factorial_le_exp (r * (1 + ‖y‖)) (by positivity) N
  rw [mul_pow, mul_add, mul_one, Real.exp_add, div_le_iff₀ (by positivity)] at e
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, Real.rpow_neg hy.le,
    Real.rpow_natCast, inv_eq_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    ← div_eq_mul_inv, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma low (Ω : Set E) (x : E) (r : ℝ) (hr : 0 < r) (hb : Metric.ball x (2 * r) ⊆ Ω) (ξ : E)
    (hξ : ∀ z ∈ closure Ω, 0 ≤ inner ℝ ξ z) (y : E) (hy : y ∈ Metric.ball x r) :
    r * ‖ξ‖ ≤ inner ℝ ξ y := by
  rcases eq_or_ne ξ 0 with rfl | h0
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have hm : y - (r / ‖ξ‖) • ξ ∈ Ω := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have e : ‖(r / ‖ξ‖) • ξ‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    have := norm_sub_le (y - x) ((r / ‖ξ‖) • ξ)
    rw [show y - (r / ‖ξ‖) • ξ - x = y - x - (r / ‖ξ‖) • ξ by abel]
    linarith
  have := hξ _ (subset_closure hm)
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
  have e : r / ‖ξ‖ * ‖ξ‖ ^ 2 = r * ‖ξ‖ := by field_simp
  linarith

end ArtinGaloisProofs.KoecherVinbergContinuity

namespace ArtinGalois.TFanR
open ArtinGalois.TFan Filter Topology MeasureTheory

theorem kVCont_holds : ArtinGalois.TFanR.KoszulVinbergContinuous := by
  unfold ArtinGalois.TFanR.KoszulVinbergContinuous
  intro E _ _ _ Ω hΩ x hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hΩ.1 x hx
  apply ContinuousAt.continuousWithinAt
  unfold kv
  have hC : IsClosed {ξ : E | ∀ z ∈ closure Ω, 0 ≤ inner ℝ ξ z} := by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun z _ => isClosed_le continuous_const (by fun_prop)
  have hC' := (hC.preimage (coord E).symm.continuous).measurableSet
  have hsub : (coord E).symm ⁻¹' openDualCone Ω ⊆
      (coord E).symm ⁻¹' {ξ : E | ∀ z ∈ closure Ω, 0 ≤ inner ℝ ξ z} := by
    intro y hy z hz
    rcases eq_or_ne z 0 with rfl | h0
    · simp
    · exact (hy z hz h0).le
  refine continuousAt_of_dominated (bound := fun y => Real.exp (-(r / 2 * ‖y‖)))
    (Eventually.of_forall fun z => ?_) ?_ (ArtinGaloisProofs.KoecherVinbergContinuity.int_exp _ (half_pos hr)).restrict
    (Eventually.of_forall fun y => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with z hz
    refine ae_restrict_of_ae_restrict_of_subset hsub ((ae_restrict_mem hC').mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff,
      ← (coord E).symm.norm_map y]
    exact ArtinGaloisProofs.KoecherVinbergContinuity.low Ω x (r / 2) (half_pos hr) (by rwa [mul_div_cancel₀ r two_ne_zero]) _ hy z hz
  · fun_prop

end ArtinGalois.TFanR
