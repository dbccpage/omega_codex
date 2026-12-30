import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

theorem a_norm_sub_le {S : Type*} [SeminormedAddGroup S] [IsUltrametricDist S] (x y : S) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

section Ring

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]

theorem a_pow_sub_pow_le {y z : R} {r : ℝ} (hr : 0 ≤ r) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r)
    (j : ℕ) : ‖y ^ j - z ^ j‖ ≤ r ^ (j - 1) * ‖y - z‖ := by
  rw [← geom_sum₂_mul y z j]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) fun i hi => ?_
  have hi' : i < j := Finset.mem_range.mp hi
  calc ‖y ^ i * z ^ (j - 1 - i)‖ ≤ ‖y‖ ^ i * ‖z‖ ^ (j - 1 - i) :=
        (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le _ _) (norm_pow_le _ _) (norm_nonneg _)
          (pow_nonneg (norm_nonneg _) _))
    _ ≤ r ^ i * r ^ (j - 1 - i) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy _)
          (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hr _)
    _ = r ^ (j - 1) := by rw [← pow_add]; congr 1; omega

theorem a_one_add_pow (y : R) (n : ℕ) :
    (1 + y) ^ (n + 2) = 1 + ((n + 2 : ℕ) : R) * y +
      ∑ m ∈ Finset.range n, y ^ (m + 2) * ((n + 2).choose (m + 2) : R) + y ^ (n + 2) := by
  rw [add_comm (1 : R) y, add_pow, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have h : ∀ k : ℕ, k + 1 + 1 = k + 2 := fun _ => rfl
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
    pow_one, zero_add, Nat.choose_self, h]
  ring

theorem a_binom_rest_le {ε : ℝ} (n : ℕ)
    (hε : ∀ j : ℕ, j ≠ 0 → j < n + 2 → ‖((n + 2).choose j : R)‖ ≤ ε) (hε0 : 0 ≤ ε) {y : R}
    (hy : ‖y‖ ≤ 1) :
    ‖∑ m ∈ Finset.range n, y ^ (m + 2) * ((n + 2).choose (m + 2) : R)‖ ≤ ε * ‖y‖ ^ 2 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hε0 (sq_nonneg _)) fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  calc _ ≤ ‖y ^ (m + 2)‖ * ‖((n + 2).choose (m + 2) : R)‖ := norm_mul_le _ _
    _ ≤ ‖y‖ ^ 2 * ε := mul_le_mul ((norm_pow_le _ _).trans
          (pow_le_pow_of_le_one (norm_nonneg _) hy (by omega)))
          (hε _ (by omega) (by omega)) (norm_nonneg _) (sq_nonneg _)
    _ = ε * ‖y‖ ^ 2 := mul_comm _ _

theorem a_add_pow_sub_le {ε : ℝ} (n : ℕ)
    (hε : ∀ j : ℕ, j ≠ 0 → j < n + 2 → ‖((n + 2).choose j : R)‖ ≤ ε) (hε0 : 0 ≤ ε) (x y : R) :
    ‖(x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2)‖ ≤ ε * max ‖x‖ ‖y‖ ^ (n + 2) := by
  have e : (x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2) = ∑ k ∈ Finset.range (n + 1),
      x ^ (k + 1) * y ^ (n + 2 - (k + 1)) * ((n + 2).choose (k + 1) : R) := by
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_self, Nat.choose_self]
    ring
  rw [e]
  set M := max ‖x‖ ‖y‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hε0 (pow_nonneg hM _)) fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  calc _ ≤ ‖x ^ (k + 1)‖ * ‖y ^ (n + 2 - (k + 1))‖ * ‖((n + 2).choose (k + 1) : R)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ M ^ (k + 1) * M ^ (n + 2 - (k + 1)) * ε := by
        gcongr
        · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
        · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
        · exact hε _ (by omega) (by omega)
    _ = ε * M ^ (n + 2) := by rw [← pow_add, mul_comm]; congr 2; omega

theorem a_sum_pow_sub_le {ι : Type*} (s : Finset ι) (v : ι → R) {ε c : ℝ} (n : ℕ)
    (hε : ∀ j : ℕ, j ≠ 0 → j < n + 2 → ‖((n + 2).choose j : R)‖ ≤ ε) (hε0 : 0 ≤ ε) (hc : 0 ≤ c)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ c) :
    ‖(∑ i ∈ s, v i) ^ (n + 2) - ∑ i ∈ s, v i ^ (n + 2)‖ ≤ ε * c ^ (n + 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (by omega), sub_zero, norm_zero]
    exact mul_nonneg hε0 (pow_nonneg hc _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := ih (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    have hS : ‖∑ i ∈ s, v i‖ ≤ c := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc
      (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    have h2 := a_add_pow_sub_le n hε hε0 (v a) (∑ i ∈ s, v i)
    have hm : max ‖v a‖ ‖∑ i ∈ s, v i‖ ≤ c := max_le (hv a (Finset.mem_insert_self a s)) hS
    have e : (v a + ∑ i ∈ s, v i) ^ (n + 2) - (v a ^ (n + 2) + ∑ i ∈ s, v i ^ (n + 2)) =
        ((v a + ∑ i ∈ s, v i) ^ (n + 2) - v a ^ (n + 2) - (∑ i ∈ s, v i) ^ (n + 2)) +
          ((∑ i ∈ s, v i) ^ (n + 2) - ∑ i ∈ s, v i ^ (n + 2)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2.trans ?_) h1)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hm _) hε0

end Ring

theorem a_norm_choose {R : Type*} [NormedCommRing R] [NormOneClass R] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra K R] {p : ℕ} (hp : p.Prime) {j : ℕ} (h0 : j ≠ 0)
    (hj : j < p) : ‖(p.choose j : R)‖ ≤ ‖(p : K)‖ := by
  obtain ⟨c, hc⟩ := hp.dvd_choose_self h0 hj
  rw [← map_natCast (algebraMap K R), norm_algebraMap', hc, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K c)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
