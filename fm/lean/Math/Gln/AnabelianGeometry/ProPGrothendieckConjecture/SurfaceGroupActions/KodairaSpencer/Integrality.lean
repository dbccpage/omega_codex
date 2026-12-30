import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem norm_prime_eq_inv : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
theorem inv_prime_pow_le_norm_succ (i : ℕ) : (p : ℝ)⁻¹ ^ i ≤ ‖(i + 1 : Qb p)‖ := by
  have hp : p.Prime := Fact.out
  have e : (i + 1 : Qb p) = algebraMap ℚ_[p] (Qb p) ((i + 1 : ℕ) : ℤ) := by simp
  rw [e, norm_algebraMap']
  by_contra n
  have h1 : ‖(((i + 1 : ℕ) : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
    rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using n
  have h2 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h1
  have h3 : p ^ (i + 1) ∣ i + 1 := by exact_mod_cast h2
  exact absurd (Nat.le_of_dvd i.succ_pos h3) (not_le.2 (Nat.lt_pow_self hp.one_lt))
theorem norm_eval_sub_eval_zero_le_of_derivative_le (P : (Qb p)[X]) {δ : ℝ} (h : ∀ z, ‖z‖ < 1 → ‖(derivative P).eval z‖ ≤ δ) {x : Qb p} (hx : ‖x‖ * p ^ 2 ≤ 1) : ‖P.eval x - P.eval 0‖ ≤ δ * ‖x‖ := by
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨z, z1, z2⟩ := exists_generic_point_on_circle (derivative P).roots.finite_toSet 0 (b := (p : Qb p)) (by exact_mod_cast hp.ne_zero)
  rw [sub_zero] at z1
  have g := gauss_norm_coeff_mul_pow_le_norm_eval_of_generic (derivative P) z fun a m => by rw [z2 a m, z1]; exact le_max_left _ _
  have e : P.eval x - P.eval 0 = P.divX.eval x * x := by
    have := congrArg (eval x) P.divX_mul_X_add
    rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at this
    linear_combination -this
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right (norm_eval_le_of_coeff_mul_pow_le _ _ fun i => le_trans ?_ ((g i).trans (h z (by rw [z1, norm_prime_eq_inv]; exact inv_lt_one_of_one_lt₀ p1)))) (norm_nonneg _)
  rw [coeff_divX, coeff_derivative, norm_mul, z1, norm_prime_eq_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right (inv_prime_pow_le_norm_succ i) (by positivity))) (norm_nonneg _)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ i
  rw [← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
  rwa [sq] at hx
theorem kodairaSpencer_ig_holds : SmallDerivativeBound := by
  intro p _ f g δ h x hx
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have x1 : ‖x‖ < 1 := by nlinarith [norm_nonneg x, one_lt_pow₀ p1 two_ne_zero]
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (h x x1).2.2
  obtain ⟨C, C0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖ < 1 → ‖(derivative g).eval z‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((derivative g).finite_range_coeff.image (‖·‖)).bddAbove
    exact ⟨max C 1, by positivity, fun z hz => norm_eval_le_of_coeff_mul_pow_le _ _ fun i => (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)).trans
      ((hC ⟨_, ⟨i, rfl⟩, rfl⟩).trans (le_max_left _ _))⟩
  refine le_of_forall_pos_le_add fun ε e0 => ?_
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos e0 C0) (inv_lt_one_of_one_lt₀ p1)
  obtain ⟨k, hk⟩ : ∃ k, p ^ (M + 1) = k + 2 := ⟨_, (Nat.sub_add_cancel (Nat.one_lt_pow M.succ_ne_zero hp.one_lt)).symm⟩
  have q : ‖(k + 2 : Qb p)‖ * C ≤ ε := by
    have : (k + 2 : Qb p) = p ^ (M + 1) := by exact_mod_cast hk.symm
    rw [this, norm_pow, norm_prime_eq_inv, ← le_div_iff₀ C0, pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ p1.le)).trans hM.le
  have q' (z) (hz : ‖z‖ < 1) : ‖(k + 2) * (derivative g).eval z‖ ≤ δ + ε := by
    rw [norm_mul]; exact ((mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)).trans q).trans (by linarith)
  have a1 := norm_eval_sub_eval_zero_le_of_derivative_le (f * g ^ (k + 1)) (δ := δ + ε) (fun z hz => by
    have e : (derivative (f * g ^ (k + 1))).eval z = g.eval z ^ k * ((derivative f * g - f * derivative g).eval z + f.eval z * ((k + 2) * (derivative g).eval z)) := by
      simp [derivative_pow]; ring
    rw [e, norm_mul, norm_pow, (h z hz).2.1, one_pow, one_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h z hz).2.2.trans (by linarith)) (by rw [norm_mul, (h z hz).1, one_mul]; exact q' z hz))) hx
  have a2 := norm_eval_sub_eval_zero_le_of_derivative_le (g ^ (k + 2)) (δ := δ + ε) (fun z hz => by
    have e : (derivative (g ^ (k + 2))).eval z = g.eval z ^ (k + 1) * ((k + 2) * (derivative g).eval z) := by
      simp [derivative_pow]; ring
    rw [e, norm_mul, norm_pow, (h z hz).2.1, one_pow, one_mul]
    exact q' z hz) hx
  have g1 := (h x x1).2.1
  obtain ⟨f0, g0, -⟩ := h 0 (by simp)
  have n1 : g.eval x ≠ 0 := fun e => by simp [e] at g1
  have n0 : g.eval 0 ≠ 0 := fun e => by simp [e] at g0
  have e : f.eval x / g.eval x - f.eval 0 / g.eval 0 = (((f * g ^ (k + 1)).eval x - (f * g ^ (k + 1)).eval 0) + -(f.eval 0 / g.eval 0 * ((g ^ (k + 2)).eval x - (g ^ (k + 2)).eval 0))) / g.eval x ^ (k + 2) := by
    simp only [eval_mul, eval_pow]; field_simp; ring
  rw [e, norm_div, norm_pow, g1, one_pow, div_one]
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le a1 (by rw [norm_neg, norm_mul, norm_div, f0, g0, div_one, one_mul]; exact a2))).trans ?_
  nlinarith
end ProPGrothendieck.SurfaceActionWeightCriterion
