import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open Filter Topology
namespace NonarchimedeanCriterion
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem absoluteValue_natCast_le_of_lt_two_pow (h : v 2 ≤ 1) (k : ℕ) : ∀ n : ℕ, n < 2 ^ k → v (n : K) ≤ k := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    rw [this, Nat.cast_zero, Nat.cast_zero, map_zero]
  | succ k ih =>
    intro n hn
    have e : (n : K) = 2 * ((n / 2 : ℕ) : K) + ((n % 2 : ℕ) : K) := by
      have := congrArg (Nat.cast : ℕ → K) (Nat.div_add_mod n 2)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
      exact this.symm
    have a1 := ih (n / 2) (by rw [pow_succ] at hn; omega)
    have a2 : v ((n % 2 : ℕ) : K) ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with r | r
      · rw [r, Nat.cast_zero, map_zero]; exact zero_le_one
      · rw [r, Nat.cast_one, v.map_one]
    have a3 : v 2 * v ((n / 2 : ℕ) : K) ≤ v ((n / 2 : ℕ) : K) := mul_le_of_le_one_left (v.nonneg _) h
    rw [e, Nat.cast_add, Nat.cast_one]
    refine (v.add_le _ _).trans ?_
    rw [v.map_mul]
    linarith

theorem absoluteValue_add_pow_le (h : v 2 ≤ 1) (a b : K) (N : ℕ) : v (a + b) ^ N ≤ ((N : ℝ) + 1) ^ 2 * max (v a) (v b) ^ N := by
  have M0 : 0 ≤ max (v a) (v b) := (v.nonneg a).trans (le_max_left _ _)
  rw [← v.map_pow, add_pow]
  refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (max (v a) (v b) ^ N * ((N : ℝ) + 1)) fun i hi => ?_).trans (le_of_eq ?_))
  · have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have c := absoluteValue_natCast_le_of_lt_two_pow v h (N + 1) (N.choose i) ((Nat.choose_le_two_pow N i).trans_lt (Nat.pow_lt_pow_right (by norm_num) N.lt_succ_self))
    rw [Nat.cast_add, Nat.cast_one] at c
    rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
    refine mul_le_mul ?_ c (v.nonneg _) (pow_nonneg M0 _)
    have e : max (v a) (v b) ^ N = max (v a) (v b) ^ i * max (v a) (v b) ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ (v.nonneg a) (le_max_left _ _) i) (pow_le_pow_left₀ (v.nonneg b) (le_max_right _ _) _)
      (pow_nonneg (v.nonneg b) _) (pow_nonneg M0 _)
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

end NonarchimedeanCriterion

theorem nonarchimedean_of_two_le_one : HilbertianFields.NonarchimedeanOfTwoLeOne := by
  intro K _ v h a b
  by_contra c
  have c1 : max (v a) (v b) < v (a + b) := not_le.mp c
  have M0 : 0 ≤ max (v a) (v b) := (v.nonneg a).trans (le_max_left _ _)
  have x0 : 0 < v (a + b) := M0.trans_lt c1
  have t := tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg M0 x0.le) ((div_lt_one x0).mpr c1)
  obtain ⟨N, h1, h2⟩ := ((t.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and (eventually_ge_atTop 1)).exists
  have h3 := NonarchimedeanCriterion.absoluteValue_add_pow_le v h a b N
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast h2
  have h4 : ((N : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
  have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg M0 N))
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos x0 N)] at h1
  linarith

end HilbertianFields.HilbertianProofs
