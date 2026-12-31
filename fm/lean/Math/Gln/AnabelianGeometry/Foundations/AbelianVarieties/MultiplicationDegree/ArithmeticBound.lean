import Mathlib

noncomputable section

namespace PadicSections.G.DegreeArithmeticInequality

open Filter Topology

theorem pow_two_mul_le_of_forall_le {p m d c h : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (H : ∀ j : ℕ, 1 ≤ j → (p * m * j - 1) ^ (2 * h) ≤ d * (m ^ 2 * (j ^ 2 + c)) ^ h) :
    p ^ (2 * h) ≤ d := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ j : ℕ, 1 ≤ j →
      (((p : ℝ) * m - 1 / j) ^ 2 / ((m : ℝ) ^ 2 * (1 + c / (j : ℝ) ^ 2))) ^ h ≤ d := by
    intro j hj
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 := H j hj
    have hpmj : 1 ≤ p * m * j := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hp hm) hj
      simpa using this
    have hcast : ((p * m * j - 1 : ℕ) : ℝ) = (p : ℝ) * m * j - 1 := by
      rw [Nat.cast_sub hpmj]; push_cast; ring
    have h2 : (((p * m * j - 1 : ℕ) : ℝ)) ^ (2 * h) ≤ (d : ℝ) * ((m : ℝ) ^ 2 * ((j : ℝ) ^ 2 + c)) ^ h := by
      exact_mod_cast h1
    rw [hcast, pow_mul] at h2
    have e : ((p : ℝ) * m - 1 / j) ^ 2 / ((m : ℝ) ^ 2 * (1 + c / (j : ℝ) ^ 2)) =
        ((p : ℝ) * m * j - 1) ^ 2 / ((m : ℝ) ^ 2 * ((j : ℝ) ^ 2 + c)) := by
      field_simp
    rw [e, div_pow, div_le_iff₀ (by positivity)]
    exact h2
  have t1 : Tendsto (fun j : ℕ => (1 : ℝ) / j) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t2 : Tendsto (fun j : ℕ => (c : ℝ) / (j : ℝ) ^ 2) atTop (𝓝 0) := by
    have := (t1.pow 2).const_mul (c : ℝ)
    simp only [zero_pow (two_ne_zero), mul_zero] at this
    refine this.congr (fun j => ?_)
    by_cases hj : (j : ℝ) = 0
    · simp [hj]
    · field_simp
  have t3 : Tendsto (fun j : ℕ =>
      (((p : ℝ) * m - 1 / j) ^ 2 / ((m : ℝ) ^ 2 * (1 + c / (j : ℝ) ^ 2))) ^ h) atTop
      (𝓝 ((((p : ℝ) * m - 0) ^ 2 / ((m : ℝ) ^ 2 * (1 + 0))) ^ h)) := by
    refine Tendsto.pow ?_ h
    refine Tendsto.div ((tendsto_const_nhds.sub t1).pow 2)
      (tendsto_const_nhds.mul (tendsto_const_nhds.add t2)) ?_
    positivity
  have lim : (((p : ℝ) * m - 0) ^ 2 / ((m : ℝ) ^ 2 * (1 + 0))) ^ h = (p : ℝ) ^ (2 * h) := by
    rw [pow_mul]; congr 1; field_simp; ring
  rw [lim] at t3
  have := le_of_tendsto t3 (eventually_atTop.2 ⟨1, key⟩)
  exact_mod_cast this

end PadicSections.G.DegreeArithmeticInequality
