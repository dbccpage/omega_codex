import Mathlib

namespace AbsoluteGrothendieck.UniformWeights.LA
open MvPowerSeries
noncomputable section

theorem exists_mem_le_order_sub {σ K : Type} [Fintype σ] [Field K] (S : ℕ → Submodule K (MvPowerSeries σ K)) (h1 : (1 : MvPowerSeries σ K) ∈ S 0)
    (hm : ∀ a b, ∀ x ∈ S a, ∀ y ∈ S b, x * y ∈ S (a + b)) (ha : ∀ a b, a ≤ b → S b ≤ S a)
    (hy : ∀ i, ∃ y ∈ S 1, ((2 : ℕ) : ℕ∞) ≤ order (X i - y)) (k : ℕ) (f : MvPowerSeries σ K) (hf : (k : ℕ∞) ≤ order f)
    (j : ℕ) : ∃ s ∈ S k, (j : ℕ∞) ≤ order (f - s) := by
  classical
  have hsub : ∀ (n : ℕ∞) (x y : MvPowerSeries σ K), n ≤ order x → n ≤ order y → n ≤ order (x + y) :=
    fun n x y hx hy => (le_min hx hy).trans min_order_le_add
  have hmon : ∀ I : σ →₀ ℕ, ((I.degree : ℕ) : ℕ∞) ≤ order (monomial I (1 : K)) := fun I => by
    rw [order_monomial_of_ne_zero one_ne_zero]
  let P : (σ →₀ ℕ) → Prop := fun I => ∃ s ∈ S I.degree, ((I.degree + 1 : ℕ) : ℕ∞) ≤ order (monomial I (1 : K) - s)
  have P0 : P 0 := ⟨1, by simpa using h1, by simp⟩
  have Pa : ∀ I J, P I → P J → P (I + J) := by
    rintro I J ⟨s, hs, es⟩ ⟨t, ht, et⟩
    refine ⟨s * t, by rw [map_add]; exact hm _ _ _ hs _ ht, ?_⟩
    have os : ((I.degree : ℕ) : ℕ∞) ≤ order s := by
      have e : s = monomial I (1 : K) + -(monomial I (1 : K) - s) := by ring
      rw [e]
      refine hsub _ _ _ (hmon I) ?_
      rw [order_neg]
      exact le_trans (by exact_mod_cast Nat.le_succ _) es
    have e : monomial (I + J) (1 : K) - s * t =
        (monomial I (1 : K) - s) * monomial J (1 : K) + s * (monomial J (1 : K) - t) := by
      rw [← mul_one (1 : K), ← monomial_mul_monomial, mul_one]; ring
    rw [e, map_add]
    refine hsub _ _ _ (le_trans ?_ le_order_mul) (le_trans ?_ le_order_mul)
    · refine le_trans ?_ (add_le_add es (hmon J))
      exact_mod_cast (by omega)
    · refine le_trans ?_ (add_le_add os et)
      exact_mod_cast (by omega)
  have PA : ∀ I, P I := fun I => by
    induction I using Finsupp.induction_linear with
    | zero => exact P0
    | add I J hI hJ => exact Pa I J hI hJ
    | single i n =>
      induction n with
      | zero => rw [Finsupp.single_zero]; exact P0
      | succ n ih =>
        rw [Finsupp.single_add]
        refine Pa _ _ ih ?_
        obtain ⟨y, hy1, hy2⟩ := hy i
        exact ⟨y, by simpa using hy1, by simpa [X_def] using hy2⟩
  choose s hs es using PA
  have step : ∀ (n : ℕ) (g : MvPowerSeries σ K), (n : ℕ∞) ≤ order g → ∃ t ∈ S n, ((n + 1 : ℕ) : ℕ∞) ≤ order (g - t) := by
    intro n g hg
    let T := (Finsupp.finite_of_degree_lt (σ := σ) (n + 1)).toFinset.filter fun I => I.degree = n
    refine ⟨∑ I ∈ T, coeff I g • s I, sum_mem fun I hI => (S n).smul_mem _ ?_, nat_le_order fun J hJ => ?_⟩
    · have := (Finset.mem_filter.1 hI).2
      exact this ▸ hs I
    · have e : ∀ I ∈ T, coeff J (s I) = if J = I then 1 else 0 := fun I hI => by
        have h2 := (Finset.mem_filter.1 hI).2
        have h3 : coeff J (monomial I (1 : K) - s I) = 0 :=
          coeff_of_lt_order (lt_of_lt_of_le (by rw [h2]; exact_mod_cast hJ) (es I))
        rw [map_sub, sub_eq_zero, coeff_monomial] at h3
        exact h3.symm
      rw [map_sub, map_sum, Finset.sum_congr rfl fun I hI => by rw [map_smul, e I hI]]
      by_cases hT : J ∈ T
      · simp [hT]
      · have h4 : J.degree < n := by
          have : ¬ J.degree = n := fun h => hT (Finset.mem_filter.2 ⟨by simpa using hJ, h⟩)
          omega
        have h5 : coeff J g = 0 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h4) hg)
        simp [hT, h5]
  have main : ∀ n : ℕ, ∃ t ∈ S k, ((k + n : ℕ) : ℕ∞) ≤ order (f - t) := fun n => by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simpa using hf⟩
    | succ n ih =>
      obtain ⟨t, ht, et⟩ := ih
      obtain ⟨u, hu, eu⟩ := step _ _ et
      exact ⟨t + u, add_mem ht (ha _ _ (by omega) hu), by rw [← sub_sub]; exact eu⟩
  obtain ⟨t, ht, et⟩ := main j
  exact ⟨t, ht, le_trans (by exact_mod_cast (by omega)) et⟩

end
end AbsoluteGrothendieck.UniformWeights.LA
