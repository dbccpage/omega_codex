import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels

theorem pointCount_eventually_gt (q : ℕ) (hq : 2 ≤ q) (rts : Multiset ℂ) (hr : ∀ α ∈ rts, ‖α‖ ^ 2 = (q : ℝ))
    (c : ℕ → ℕ) (hc : ∀ j, 1 ≤ j → (c j : ℂ) = (q : ℂ) ^ j + 1 - (rts.map (· ^ j)).sum) :
    ∀ C : ℕ, ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ j, j0 ≤ j → C < c j := by
  intro C
  set r := Real.sqrt q with hrdef
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq0
  have hr1 : 1 < r := by
    rw [hrdef, Real.lt_sqrt (by norm_num)]
    exact_mod_cast (show 1 < q by omega)
  have hnα : ∀ α ∈ rts, ‖α‖ = r := by
    intro α hα
    rw [hrdef, ← hr α hα, Real.sqrt_sq (norm_nonneg _)]
  set d : ℝ := (Multiset.card rts : ℝ)
  obtain ⟨j0, hj0⟩ := exists_nat_gt ((d + C + 1) / (r - 1))
  refine ⟨j0 + 1, by omega, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := by omega
  set x := r ^ j with hx
  have hxge : d + C + 1 ≤ x := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) j
    rw [show 1 + (r - 1) = r by ring] at h1
    have h2 : (d + C + 1) / (r - 1) * (r - 1) ≤ (j : ℝ) * (r - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have : (j0 : ℝ) ≤ j := by exact_mod_cast (by omega : j0 ≤ j)
      linarith
    rw [div_mul_cancel₀ _ (by linarith)] at h2
    linarith
  have hS : ‖(rts.map (· ^ j)).sum‖ ≤ d * x := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have : ∀ α ∈ rts, ((norm ∘ fun α : ℂ => α ^ j) α) = x := by
      intro α hα
      simp [norm_pow, hnα α hα, hx]
    rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have hcr : ((q : ℝ) ^ j + 1 - c j) ≤ ‖(rts.map (· ^ j)).sum‖ := by
    have e : (rts.map (· ^ j)).sum = (((q : ℝ) ^ j + 1 - c j : ℝ) : ℂ) := by
      push_cast
      rw [hc j hj1]
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have hqx : (q : ℝ) ^ j = x ^ 2 := by rw [hx, ← pow_mul, mul_comm, pow_mul, hr2]
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have : (C : ℝ) < c j := by nlinarith
  exact_mod_cast this

end PadicSections.G.LocalCurveModels
