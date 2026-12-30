import Gln.ForMathlib.Compatibility02.Lemmas

open Set NNReal Filter Topology

namespace Real

theorem exists_mul_sqrt_eq (s t : ℝ≥0) :
    ∃ a : Fin 2 → ℝ≥0, a 0 ^ 2 + a 1 ^ 2 = 1 ∧ a 0 * .sqrt (s + t) = .sqrt s ∧
      a 1 * .sqrt (s + t) = .sqrt t := by
  obtain zero | ne := eq_or_ne (s + t) 0
  · exact ⟨![1, 0], by simp_all⟩
  · exact ⟨![.sqrt (s / (s + t)), .sqrt (t / (s + t))], by simp [← add_div, ← NNReal.sqrt_mul, ne]⟩

theorem eq_mul_of_superadditive {g : ℝ≥0 → ℝ} {r : ℝ≥0} (nonneg : ∀ v, 0 ≤ g v)
    (le : ∀ s t, g s + g t ≤ g (s + t)) (one_lt : 1 < r) (ge : ∀ v, g (r * v) ≤ r * g v)
    (v : ℝ≥0) : g v = v * g 1 := by
  have multiples (d u : ℝ≥0) (n : ℕ) : n * g d ≤ g (n * d + u) := by
    induction n with
    | zero => simp [nonneg]
    | succ n ih =>
      simp only [n.cast_succ, add_one_mul, add_right_comm _ d]
      grw [← le, ← ih]
  have powers (d : ℝ≥0) (k : ℕ) : g (r ^ k * d) ≤ r ^ k * g d := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', mul_assoc]
      grw [ge, ih]
  have compare (a d : ℝ≥0) : a * g d ≤ g (a * d) := by
    let n (k : ℕ) := ⌊(a * r ^ k : ℝ)⌋₊
    have limit : Tendsto (fun k => (n k / r ^ k : ℝ)) atTop (𝓝 a) :=
      (tendsto_nat_floor_mul_div_atTop a.2).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt)
    refine le_of_tendsto' (limit.mul_const (g d)) fun k => ?_
    obtain ⟨d, rfl⟩ : ∃ d', d = r ^ k * d' := ⟨d / r ^ k, by field⟩
    obtain ⟨u, eq⟩ : ∃ u, a * r ^ k = n k + u :=
      exists_add_of_le (coe_le_coe.1 (Nat.floor_le (by positivity)))
    grw [← mul_assoc, eq, add_mul, ← multiples, powers]
    exact le_of_eq (by field)
  refine le_antisymm ?_ (by simpa using compare v 1)
  obtain rfl | pos := eq_zero_or_pos v
  · simpa using le 0 0
  · simpa [pos.ne', inv_mul_le_iff₀, pos] using compare v⁻¹ v

end Real
