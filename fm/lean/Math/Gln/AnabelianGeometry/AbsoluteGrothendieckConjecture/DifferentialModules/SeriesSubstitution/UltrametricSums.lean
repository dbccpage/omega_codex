import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.SeriesSubstitution.OneVariableSeries
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem norm_sum_mul_le_of_forall_le {α : Type} (s : Finset α) (f : α → CC) (t C : ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ‖f x‖ * t ≤ C) : ‖∑ x ∈ s, f x‖ * t ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact (mul_le_mul_of_nonneg_right hle ht).trans (h x hx)

theorem norm_sum_mul_lt_of_forall_lt {α : Type} (s : Finset α) (f : α → CC) (t C : ℝ) (ht : 0 ≤ t) (hC : 0 < C)
    (h : ∀ x ∈ s, ‖f x‖ * t < C) : ‖∑ x ∈ s, f x‖ * t < C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact (mul_le_mul_of_nonneg_right hle ht).trans_lt (h x hx)

theorem norm_finsum_mul_le {α : Type} (f : α → CC) (t C : ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ * t ≤ C) : ‖∑ᶠ x, f x‖ * t ≤ C := by
  by_cases hs : (Function.support f).Finite
  · rw [finsum_eq_sum f hs]
    exact norm_sum_mul_le_of_forall_le _ _ _ _ ht hC fun x _ => h x
  · rw [finsum_of_infinite_support hs]
    simpa using hC

theorem norm_sum_mul_eq_of_dominant_term {α : Type} (s : Finset α) (f : α → CC) (t C : ℝ) (ht : 0 ≤ t) (hC : 0 < C) (x0 : α)
    (hx0 : x0 ∈ s) (h0 : ‖f x0‖ * t = C) (h : ∀ x ∈ s, x ≠ x0 → ‖f x‖ * t < C) :
    ‖∑ x ∈ s, f x‖ * t = C := by
  classical
  have h1 : ‖∑ x ∈ s.erase x0, f x‖ * t < ‖f x0‖ * t := by
    rw [h0]
    exact norm_sum_mul_lt_of_forall_lt _ _ _ _ ht hC fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  have h2 : ‖∑ x ∈ s.erase x0, f x‖ < ‖f x0‖ := lt_of_mul_lt_mul_right h1 ht
  rw [← Finset.add_sum_erase s f hx0, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne',
    max_eq_left h2.le, h0]

theorem prod_lt_prod_of_le_of_lt_at {ι : Type} [Fintype ι] (x y : ι → ℝ) (h0 : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i)
    (hle : ∀ i, x i ≤ y i) (j : ι) (hj : x j < y j) : ∏ i, x i < ∏ i, y i := by
  classical
  rw [← Finset.mul_prod_erase _ x (Finset.mem_univ j), ← Finset.mul_prod_erase _ y (Finset.mem_univ j)]
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => hle i) (h0 j)).trans_lt
    (mul_lt_mul_of_pos_right hj (Finset.prod_pos fun i _ => hy i))

omit [IsUltrametricDist CC] in
theorem norm_mul_mul_pow_add (a b : CC) (i j : ℕ) (t : ℝ) : ‖a * b‖ * t ^ (i + j) = (‖a‖ * t ^ i) * (‖b‖ * t ^ j) := by
  rw [norm_mul, pow_add]
  ring

theorem norm_coeff_pow_mul_pow_le (u : PowerSeries CC) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : ∀ n, ‖PowerSeries.coeff n u‖ * t ^ n ≤ s) (k n : ℕ) :
    ‖PowerSeries.coeff n (u ^ k)‖ * t ^ n ≤ s ^ k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero u, pow_zero s, PowerSeries.coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ k ih =>
    rw [pow_succ u k, PowerSeries.coeff_mul]
    refine norm_sum_mul_le_of_forall_le _ _ _ _ (pow_nonneg ht n) (pow_nonneg hs _) fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul_mul_pow_add, pow_succ s k]
    exact mul_le_mul (ih x.1) (hb x.2) (mul_nonneg (norm_nonneg _) (pow_nonneg ht _)) (pow_nonneg hs _)

theorem pow_hi (u : PowerSeries CC) (hu : PowerSeries.constantCoeff u = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hb : ∀ n, ‖PowerSeries.coeff n u‖ * t ^ n ≤ s) (hl : ∀ n, 2 ≤ n → ‖PowerSeries.coeff n u‖ * t ^ n < s)
    (k a b : ℕ) (hb1 : b ≠ 1) :
    ‖PowerSeries.coeff a (u ^ k) * PowerSeries.coeff b u‖ * t ^ (a + b) < s ^ (k + 1) := by
  rw [norm_mul_mul_pow_add, pow_succ s k]
  by_cases h0 : b = 0
  · subst h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, norm_zero, zero_mul, mul_zero]
    exact mul_pos (pow_pos hs k) hs
  · exact (mul_le_mul_of_nonneg_right (norm_coeff_pow_mul_pow_le u hs.le ht hb k a)
      (mul_nonneg (norm_nonneg _) (pow_nonneg ht _))).trans_lt
      (mul_lt_mul_of_pos_left (hl b (by omega)) (pow_pos hs k))

theorem norm_coeff_pow_mul_pow_lt_of_ne (u : PowerSeries CC) (hu : PowerSeries.constantCoeff u = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hb : ∀ n, ‖PowerSeries.coeff n u‖ * t ^ n ≤ s) (hl : ∀ n, 2 ≤ n → ‖PowerSeries.coeff n u‖ * t ^ n < s)
    (k n : ℕ) (hkn : n ≠ k) : ‖PowerSeries.coeff n (u ^ k)‖ * t ^ n < s ^ k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero u, PowerSeries.coeff_one, if_neg hkn]
    simp
  | succ k ih =>
    rw [pow_succ u k, PowerSeries.coeff_mul]
    refine norm_sum_mul_lt_of_forall_lt _ _ _ _ (pow_nonneg ht n) (pow_pos hs _) fun x hx => ?_
    have hx1 : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← hx1]
    by_cases h1 : x.2 = 1
    · rw [norm_mul_mul_pow_add, pow_succ s k]
      exact (mul_le_mul_of_nonneg_left (hb x.2) (mul_nonneg (norm_nonneg _) (pow_nonneg ht _))).trans_lt
        (mul_lt_mul_of_pos_right (ih x.1 (by omega)) hs)
    · exact pow_hi u hu hs ht hb hl k x.1 x.2 h1

theorem norm_coeff_pow_self_mul_pow_eq (u : PowerSeries CC) (hu : PowerSeries.constantCoeff u = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hb : ∀ n, ‖PowerSeries.coeff n u‖ * t ^ n ≤ s) (hl : ∀ n, 2 ≤ n → ‖PowerSeries.coeff n u‖ * t ^ n < s)
    (h1 : ‖PowerSeries.coeff 1 u‖ * t = s) (k : ℕ) : ‖PowerSeries.coeff k (u ^ k)‖ * t ^ k = s ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ u k, PowerSeries.coeff_mul]
    refine norm_sum_mul_eq_of_dominant_term _ _ _ _ (pow_nonneg ht _) (pow_pos hs _) (k, 1)
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_ fun x hx hne => ?_
    · rw [norm_mul_mul_pow_add, ih, pow_one, h1, pow_succ s k]
    · have hx1 : x.1 + x.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have h2 : x.2 ≠ 1 := fun h => hne (Prod.ext (by simp only; omega) h)
      have h3 := pow_hi u hu hs ht hb hl k x.1 x.2 h2
      rwa [hx1] at h3

end
end AbsoluteGrothendieck.DifferentialModuleFamily
