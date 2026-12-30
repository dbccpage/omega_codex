import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.IntermediateStatements

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.CartanLemmaStrips
open NormedSpace Metric
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

theorem differentiable_banachExp : Differentiable ℂ (exp : E → E) := fun x => (exp_analytic (𝕂 := ℂ) x).differentiableAt

theorem banachExp_neg_mul_and_mul_neg (x : E) : exp (-x) * exp x = 1 ∧ exp x * exp (-x) = 1 := by
  letI : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  constructor
  · rw [← exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]
  · rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]

theorem isUnit_banachExp (x : E) : IsUnit (exp x) := ⟨⟨exp x, exp (-x), (banachExp_neg_mul_and_mul_neg x).2, (banachExp_neg_mul_and_mul_neg x).1⟩, rfl⟩

theorem exists_bound_norm_banachExp (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖x‖ ≤ R → ‖exp x‖ ≤ B := by
  set a : ℝ := max 1 ‖(1 : E)‖ with ha
  have ha0 : 0 ≤ a := le_trans zero_le_one (le_max_left _ _)
  refine ⟨a * Real.exp R, by positivity, fun x hx => ?_⟩
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (exp x) := exp_series_hasSum_exp' (𝕂 := ℂ) x
  have h2 : HasSum (fun n : ℕ => a * (R ^ n / n.factorial)) (a * Real.exp R) := by
    have := (expSeries_div_hasSum_exp (𝔸 := ℝ) R).mul_left a
    rwa [← Real.exp_eq_exp_ℝ] at this
  refine h1.norm_le_of_bounded h2 fun n => ?_
  have hp : ‖x ^ n‖ ≤ a * R ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha]
    · calc ‖x ^ n‖ ≤ ‖x‖ ^ n := norm_pow_le' x hn
        _ ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg _) hx n
        _ ≤ a * R ^ n := le_mul_of_one_le_left (pow_nonneg ((norm_nonneg _).trans hx) n) (le_max_left _ _)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (n.factorial : ℝ)⁻¹ * ‖x ^ n‖ ≤ (n.factorial : ℝ)⁻¹ * (a * R ^ n) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = a * (R ^ n / n.factorial) := by ring

theorem exists_lipschitz_bound_banachExp (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, ‖x‖ ≤ R → ‖y - x‖ < 1 → ‖exp y - exp x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨B, hB, h⟩ := exists_bound_norm_banachExp (E := E) (R + 1)
  refine ⟨2 * B, by positivity, fun x y hx hy => ?_⟩
  have hm : Set.MapsTo (exp : E → E) (ball x 1) (closedBall (exp x) (2 * B)) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm]
    have hz' : ‖z‖ ≤ R + 1 := by
      have := norm_add_le (z - x) x
      rw [sub_add_cancel] at this
      linarith
    have := norm_sub_le (exp z) (exp x)
    have := h z hz'
    have := h x (by linarith)
    linarith
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball differentiable_banachExp.differentiableOn hm
    (z := y) (by rwa [mem_ball, dist_eq_norm])
  rwa [div_one, dist_eq_norm, dist_eq_norm] at this

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.CartanLemmaStrips
