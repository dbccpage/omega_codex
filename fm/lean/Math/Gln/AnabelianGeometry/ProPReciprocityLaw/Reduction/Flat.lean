import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction

variable {d : ℕ} {μ : (Fin d → ℚ) → ℝ}

theorem exists_nsmul_eq_intCast (x : Fin d → ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ n : Fin d → ℤ, N • x = Int.cast ∘ n := by
  refine ⟨∏ i, (x i).den, Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz,
    fun i => (∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) * (x i).num, funext fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Pi.smul_apply, nsmul_eq_mul, Function.comp_apply, Nat.cast_mul, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Rat.den_mul_eq_num]

namespace IsFlat
variable (h : IsFlat μ)
include h

theorem map_intCast (n : Fin d → ℤ) : μ (Int.cast ∘ n) = 0 := by
  simpa [h.map_zero] using h.periodic 0 n

theorem map_neg (x : Fin d → ℚ) : μ (-x) = μ x := by
  have h₁ := h.parallelogram_le 0 x
  have h₂ := h.parallelogram_le 0 (-x)
  simp only [zero_add, zero_sub, neg_neg, h.map_zero] at h₁ h₂
  linarith

theorem add_le (x y : Fin d → ℚ) : μ (x + y) ≤ 2 * (μ x + μ y) := by
  linarith [h.parallelogram_le x y, h.nonneg (x - y)]

theorem sub_le (x y : Fin d → ℚ) : μ (x - y) ≤ 2 * (μ x + μ y) := by
  linarith [h.parallelogram_le x y, h.nonneg (x + y)]

theorem add_nsmul_le (x y : Fin d → ℚ) (k : ℕ) :
    μ (x + k • y) ≤ μ x + k * (μ (x + y) - μ x - μ y) + k ^ 2 * μ y := by
  have step (k : ℕ) : μ (x + (k + 1) • y) - μ (x + k • y) ≤ μ (x + y) - μ x + 2 * k * μ y := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h.parallelogram_le (x + (k + 1) • y) y
      rw [show x + (k + 1) • y + y = x + (k + 1 + 1) • y by module,
        show x + (k + 1) • y - y = x + k • y by module] at this
      push_cast
      linarith
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    linarith [step k]

theorem nsmul_le (k : ℕ) (x : Fin d → ℚ) : μ (k • x) ≤ k ^ 2 * μ x := by
  simpa only [zero_add, h.map_zero, sub_zero, sub_self, mul_zero] using h.add_nsmul_le 0 x k

theorem zsmul_le (k : ℤ) (x : Fin d → ℚ) : μ (k • x) ≤ k ^ 2 * μ x := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg <;>
    simpa only [neg_smul, natCast_zsmul, h.map_neg, Int.cast_neg, Int.cast_natCast, neg_sq]
      using h.nsmul_le n x

theorem add_of_eq_zero (x : Fin d → ℚ) {y : Fin d → ℚ} (hy : μ y = 0) : μ (x + y) = μ x := by
  have le (x y : Fin d → ℚ) (hy : μ y = 0) : μ x ≤ μ (x + y) := by
    obtain ⟨N, hN, n, hn⟩ := exists_nsmul_eq_intCast y
    have := h.add_nsmul_le x y N
    rw [hn, h.periodic, hy] at this
    have hN' : (0 : ℝ) < N := by positivity
    nlinarith
  exact le_antisymm (by simpa using le (x + y) (-y) (by rwa [h.map_neg])) (le x y hy)

theorem exists_half (x : Fin d → ℚ) :
    ∃ n : Fin d → ℤ, μ x = 4 * μ ((2⁻¹ : ℚ) • (x + Int.cast ∘ n)) := by
  obtain ⟨n, hn⟩ := h.exists_parallelogram ((2⁻¹ : ℚ) • x) ((2⁻¹ : ℚ) • x)
  rw [sub_self, h.map_zero, show (2⁻¹ : ℚ) • x + (2⁻¹ : ℚ) • x = x by module, ← smul_add] at hn
  exact ⟨n, by linarith⟩

theorem le_half (x : Fin d → ℚ) (n : Fin d → ℤ) : μ x ≤ 4 * μ ((2⁻¹ : ℚ) • (x + Int.cast ∘ n)) := by
  have := h.nsmul_le 2 ((2⁻¹ : ℚ) • (x + Int.cast ∘ n))
  rw [show 2 • (2⁻¹ : ℚ) • (x + Int.cast ∘ n) = x + Int.cast ∘ n by module, h.periodic] at this
  push_cast at this
  linarith

theorem exists_inv_two_pow (k : ℕ) (x : Fin d → ℚ) :
    ∃ n : Fin d → ℤ, μ x = 4 ^ k * μ (((2 : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n)) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := h.exists_half (((2 : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n))
    refine ⟨fun i => n i + 2 ^ k * m i, ?_⟩
    rw [hn, hm, pow_succ, mul_assoc]
    congr 3
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

end IsFlat
end MainClauses.AnabelianReciprocity.ProP.Reduction
