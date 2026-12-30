import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergAntitone
open MeasureTheory ArtinGalois.TFan ArtinGalois.TFanR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma openDualCone_nonneg {Ω : Set E} {ξ y : E} (hξ : ξ ∈ openDualCone Ω) (hy : y ∈ closure Ω) :
    0 ≤ inner ℝ ξ y := by
  rcases eq_or_ne y 0 with h | h
  · simp [h]
  · exact (hξ y hy h).le

omit [FiniteDimensional ℝ E] in
lemma openDualCone_lower {Ω : Set E} (hΩ : OpenCone Ω) {x : E} (hx : x ∈ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ openDualCone Ω, δ * ‖ξ‖ ≤ inner ℝ ξ x := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hΩ.1 x hx
  refine ⟨r / 2, half_pos hr, fun ξ hξ => ?_⟩
  rcases eq_or_ne ξ 0 with h | h
  · simp [h]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h
  have hm : x - ((r / 2) / ‖ξ‖) • ξ ∈ Ω := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    linarith
  have h0 := openDualCone_nonneg hξ (subset_closure hm)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h0
  have : r / 2 / ‖ξ‖ * ‖ξ‖ ^ 2 = r / 2 * ‖ξ‖ := by field_simp
  linarith

lemma exp_decay_bound {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(δ * t)) ≤ (m.factorial * Real.exp δ / δ ^ m) * (1 + t) ^ (-(m : ℝ)) := by
  have h1 : 0 < 1 + t := by linarith
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) m
  rw [Real.rpow_neg h1.le, Real.rpow_natCast]
  rw [mul_pow, div_le_iff₀ (by positivity), mul_add, mul_one, Real.exp_add] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith [h]

lemma integrable_exp_neg_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun v : V => Real.exp (-(δ * ‖v‖))) μ := by
  let m := Module.finrank ℝ V + 1
  have hI : Integrable (fun v : V => (1 + ‖v‖) ^ (-(m : ℝ))) μ :=
    integrable_one_add_norm (by simp [m])
  refine (hI.const_mul (m.factorial * Real.exp δ / δ ^ m)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_decay_bound hδ m (norm_nonneg v)

lemma integrableOn_koszulVinberg {Ω : Set E} (hΩ : OpenCone Ω) {x : E} (hx : x ∈ Ω) :
    IntegrableOn (fun y => Real.exp (-inner ℝ ((coord E).symm y) x))
      ((coord E).symm ⁻¹' openDualCone Ω) := by
  obtain ⟨δ, hδ, hb⟩ := openDualCone_lower hΩ hx
  refine (integrable_exp_neg_norm volume hδ).integrableOn.mono' (by fun_prop) ?_
  rw [ae_restrict_iff (isClosed_le (by fun_prop) (by fun_prop)).measurableSet]
  refine Filter.Eventually.of_forall fun y hy => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
  have := hb _ hy
  rwa [LinearIsometryEquiv.norm_map] at this

end ArtinGaloisProofs.KoecherVinbergAntitone

namespace ArtinGalois.TFanR
open MeasureTheory ArtinGalois.TFan ArtinGaloisProofs.KoecherVinbergAntitone

theorem kVAnti_holds : ArtinGalois.TFanR.KoszulVinbergAntitone := by
  unfold ArtinGalois.TFanR.KoszulVinbergAntitone
  intro E _ _ _ Ω hΩ x hx y hy
  unfold ArtinGalois.TFanR.kv
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrableOn_koszulVinberg hΩ hx) ?_
  refine (ae_restrict_iff (isClosed_le (by fun_prop) (by fun_prop)).measurableSet).2 ?_
  refine Filter.Eventually.of_forall fun z hz => ?_
  have := openDualCone_nonneg hz hy
  simp only [inner_add_right, Real.exp_le_exp]
  linarith

end ArtinGalois.TFanR
