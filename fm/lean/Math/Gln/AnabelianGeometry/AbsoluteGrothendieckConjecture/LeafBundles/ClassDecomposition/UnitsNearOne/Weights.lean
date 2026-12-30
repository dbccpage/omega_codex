import Mathlib

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open MvPowerSeries Finset.HasAntidiagonal

noncomputable section

variable {σ : Type*} {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem polyradius_pow_nonneg (c : σ → ℝ) (hc : ∀ i, 0 ≤ c i) (I : σ →₀ ℕ) :
    0 ≤ I.prod (c · ^ ·) :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hc i) _

theorem polyradius_pow_add (c : σ → ℝ) (I J : σ →₀ ℕ) :
    (I + J).prod (c · ^ ·) = I.prod (c · ^ ·) * J.prod (c · ^ ·) := by
  classical
  exact Finsupp.prod_add_index' (fun i => pow_zero (c i)) (fun i a b => pow_add (c i) a b)

theorem weight_mul_le_mul (c : σ → ℝ) (hc : ∀ i, 0 ≤ c i) {f g : MvPowerSeries σ K} {A B : ℝ}
    (hA : 0 ≤ A)
    (hf : ∀ I, ‖coeff I f‖ * I.prod (c · ^ ·) ≤ A)
    (hg : ∀ I, ‖coeff I g‖ * I.prod (c · ^ ·) ≤ B) (I : σ →₀ ℕ) :
    ‖coeff I (f * g)‖ * I.prod (c · ^ ·) ≤ A * B := by
  classical
  rw [coeff_mul]
  obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (nonempty_antidiagonal I) (fun q : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff q.1 f * coeff q.2 g)
  have hI : I = q.1 + q.2 := (mem_antidiagonal.mp hq).symm
  have h0 := polyradius_pow_nonneg c hc I
  calc ‖∑ q ∈ antidiagonal I, coeff q.1 f * coeff q.2 g‖ * I.prod (c · ^ ·)
      ≤ ‖coeff q.1 f * coeff q.2 g‖ * I.prod (c · ^ ·) := mul_le_mul_of_nonneg_right hle h0
    _ = (‖coeff q.1 f‖ * q.1.prod (c · ^ ·)) * (‖coeff q.2 g‖ * q.2.prod (c · ^ ·)) := by
        rw [hI, polyradius_pow_add, norm_mul]; ring
    _ ≤ A * B := mul_le_mul (hf _) (hg _)
        (mul_nonneg (norm_nonneg _) (polyradius_pow_nonneg c hc _)) hA

theorem weight_pow_le_half_pow (c : σ → ℝ) (hc : ∀ i, 0 ≤ c i) {g : MvPowerSeries σ K}
    (hg : ∀ I, ‖coeff I g‖ * I.prod (c · ^ ·) ≤ 1 / 2) (m : ℕ) (I : σ →₀ ℕ) :
    ‖coeff I (g ^ m)‖ * I.prod (c · ^ ·) ≤ (1 / 2 : ℝ) ^ m := by
  classical
  induction m generalizing I with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact weight_mul_le_mul c hc (pow_nonneg (by norm_num) m) ih hg I

theorem weight_sum_le (c : σ → ℝ) {ι : Type*} (s : Finset ι) (a : ι → MvPowerSeries σ K)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, 0 ≤ c i)
    (ha : ∀ j ∈ s, ∀ I, ‖coeff I (a j)‖ * I.prod (c · ^ ·) ≤ C) (I : σ →₀ ℕ) :
    ‖coeff I (∑ j ∈ s, a j)‖ * I.prod (c · ^ ·) ≤ C := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  rw [map_sum]
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs
    (fun j => coeff I (a j))
  exact (mul_le_mul_of_nonneg_right hle (polyradius_pow_nonneg c hc I)).trans (ha j hj I)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
