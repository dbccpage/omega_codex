import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.CharacterSumBound

open Finset Real ArithmeticFunction Chebyshev

namespace MumfordTateTateForms.CharacterModFourSums

def primesModFourUpTo (X : ℕ) : Finset ℕ := ((Finset.Icc X (2 * X)).filter (· % 4 = 1)).filter Nat.Prime

lemma vonMangoldt_term_le₂ (X d : ℕ) (hX : 3 ≤ X) (hd : d ∈ Icc 1 (2 * X)) :
    Λ d * ((integerSequenceE (2 * X / d) : ℝ) + chiFourReal d * (integerSequenceB (2 * X / d) : ℝ))
      ≤ Λ d * (integerSequenceI (2 * X / d) : ℝ) + 2 * (if d ∈ primesModFourUpTo X then Real.log (2 * X : ℕ) else 0)
        + 2 * (Λ d - if d.Prime then Real.log d else 0) := by
  simp only [Finset.mem_Icc] at hd
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  have hpp : 0 ≤ Λ d - if d.Prime then Real.log d else 0 := by
    split_ifs with hp
    · rw [vonMangoldt_apply_prime hp, sub_self]
    · simpa using hΛ
  have hN : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hPi : 0 ≤ (if d ∈ primesModFourUpTo X then Real.log (2 * X : ℕ) else 0) := by
    split_ifs
    · exact hN
    · exact le_rfl
  by_cases hq : 2 ≤ 2 * X / d
  · obtain ⟨a, b, c⟩ := floor_weights_le_of_two_le _ hq
    have h : (integerSequenceE (2 * X / d) : ℝ) + chiFourReal d * (integerSequenceB (2 * X / d) : ℝ) ≤ (integerSequenceI (2 * X / d) : ℝ) := by
      rcases chiFourReal_cases d with h | h | h <;> rw [h]
      · have : (((integerSequenceE (2 * X / d) + integerSequenceB (2 * X / d) : ℤ)) : ℝ) ≤ integerSequenceI (2 * X / d) := by exact_mod_cast a
        push_cast at this; linarith
      · have : ((integerSequenceE (2 * X / d) : ℤ) : ℝ) ≤ integerSequenceI (2 * X / d) := by exact_mod_cast c
        linarith
      · have : (((integerSequenceE (2 * X / d) - integerSequenceB (2 * X / d) : ℤ)) : ℝ) ≤ integerSequenceI (2 * X / d) := by exact_mod_cast b
        push_cast at this; linarith
    have := mul_le_mul_of_nonneg_left h hΛ
    linarith
  · have hd0 : 0 < d := by omega
    have hlt : 2 * X < 2 * d := (Nat.div_lt_iff_lt_mul hd0).1 (by omega)
    have h1 : 2 * X / d = 1 := by
      have : 1 ≤ 2 * X / d := (Nat.le_div_iff_mul_le hd0).2 (by omega)
      omega
    rw [h1, floor_weights_one.1, floor_weights_one.2]
    have hI : integerSequenceI 1 = 0 := by simp [integerSequenceI]
    rw [hI]
    by_cases hp : d.Prime
    · rw [if_pos hp, vonMangoldt_apply_prime hp]
      by_cases h4 : d % 4 = 1
      · have hmem : d ∈ primesModFourUpTo X := by
          simp only [primesModFourUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨⟨by omega, by omega⟩, h4⟩, hp⟩
        rw [if_pos hmem]
        have hc : chiFourReal d = 1 := by simp [chiFourReal, h4]
        have : Real.log d ≤ Real.log ((2 * X : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hd0) (by exact_mod_cast hd.2)
        rw [hc]; push_cast at this ⊢; linarith
      · have hodd : d % 2 = 1 := by
          rcases hp.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        have hc : chiFourReal d = -1 := by
          simp only [chiFourReal]; rw [if_neg h4, if_pos (by omega)]
        rw [hc]; push_cast at hPi ⊢; linarith
    · rw [if_neg hp] at hpp ⊢
      have := chiFourReal_le_one d
      push_cast at hPi ⊢
      nlinarith

lemma sum_vonMangoldt_eq_psi (n : ℕ) : ∑ d ∈ Icc 1 n, Λ d = ψ (n : ℝ) := by
  rw [psi, Nat.floor_natCast]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

lemma sum_vonMangoldt_indicator_le_psi (N k : ℕ) (hk : 0 < k) :
    ∑ d ∈ Icc 1 N, Λ d * (if k ≤ N / d then (1 : ℝ) else 0) ≤ ψ ((N : ℝ) / k) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (Icc 1 N).filter (fun d => k ≤ N / d) = Icc 1 (N / k) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).1 h3
      exact ⟨h1, (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; exact this)⟩
    · rintro ⟨h1, h2⟩
      have h3 := (Nat.le_div_iff_mul_le hk).1 h2
      refine ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right d hk) h3⟩, ?_⟩
      exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).2 (by rw [mul_comm]; exact h3)
  rw [hf, sum_vonMangoldt_eq_psi]
  exact psi_mono (Nat.cast_div_le)

lemma sum_vonMangoldt_sub_eq_psi_sub_theta (N : ℕ) :
    ∑ d ∈ Icc 1 N, (Λ d - if d.Prime then Real.log d else 0) = ψ (N : ℝ) - θ (N : ℝ) := by
  rw [Finset.sum_sub_distrib, sum_vonMangoldt_eq_psi, theta, Nat.floor_natCast, Finset.sum_filter]
  congr 1

lemma sum_indicator_primesModFourUpTo (X : ℕ) (hX : 1 ≤ X) :
    ∑ d ∈ Icc 1 (2 * X), (if d ∈ primesModFourUpTo X then Real.log (2 * X : ℕ) else 0)
      = (primesModFourUpTo X).card * Real.log (2 * X : ℕ) := by
  rw [Finset.sum_ite_mem]
  have : Icc 1 (2 * X) ∩ primesModFourUpTo X = primesModFourUpTo X := by
    apply Finset.inter_eq_right.2
    intro d hd
    simp only [primesModFourUpTo, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    omega
  rw [this, Finset.sum_const, nsmul_eq_mul]

lemma vonMangoldt_chiFour_sum_upper_bound (X : ℕ) (hX : 3 ≤ X) :
    ∑ d ∈ Icc 1 (2 * X), Λ d * ((integerSequenceE (2 * X / d) : ℝ) + chiFourReal d * (integerSequenceB (2 * X / d) : ℝ))
      ≤ ψ (((2 * X : ℕ) : ℝ) / 5) + ψ (((2 * X : ℕ) : ℝ) / 11)
        + 2 * ((primesModFourUpTo X).card * Real.log (2 * X : ℕ)) + 2 * (ψ ((2 * X : ℕ) : ℝ) - θ ((2 * X : ℕ) : ℝ)) := by
  calc _ ≤ ∑ d ∈ Icc 1 (2 * X), (Λ d * (integerSequenceI (2 * X / d) : ℝ) + 2 * (if d ∈ primesModFourUpTo X then Real.log (2 * X : ℕ) else 0)
        + 2 * (Λ d - if d.Prime then Real.log d else 0)) := Finset.sum_le_sum fun d hd => vonMangoldt_term_le₂ X d hX hd
    _ = ∑ d ∈ Icc 1 (2 * X), (Λ d * (if 5 ≤ 2 * X / d then (1 : ℝ) else 0) + Λ d * (if 11 ≤ 2 * X / d then (1 : ℝ) else 0)
        + 2 * (if d ∈ primesModFourUpTo X then Real.log (2 * X : ℕ) else 0) + 2 * (Λ d - if d.Prime then Real.log d else 0)) := by
      apply Finset.sum_congr rfl; intro d _
      simp only [integerSequenceI, Int.cast_add]
      split_ifs <;> simp <;> ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_indicator_primesModFourUpTo X (by omega), sum_vonMangoldt_sub_eq_psi_sub_theta]
      have h5 := sum_vonMangoldt_indicator_le_psi (2 * X) 5 (by norm_num)
      have h11 := sum_vonMangoldt_indicator_le_psi (2 * X) 11 (by norm_num)
      linarith

lemma vonMangoldt_chiFour_sum_lower_bound (X : ℕ) (hX : 3 ≤ X) :
    (4 / 3 : ℝ) * X * Real.log 2 - 6 * Real.log (2 * X + 3)
      ≤ ∑ d ∈ Icc 1 (2 * X), Λ d * ((integerSequenceE (2 * X / d) : ℝ) + chiFourReal d * (integerSequenceB (2 * X / d) : ℝ)) := by
  rw [logFactorial_chiFourLogSum_identity]
  have e2 : 2 * X / 2 = X := by omega
  have e6 : 2 * X / 6 = 2 * X / 3 / 2 := by omega
  rw [e2, e6]
  have hA := le_logFactorial_two_mul_sub X (by omega)
  have hB := logFactorial_sub_half_le (2 * X / 3)
  have hM : ((2 * X / 3 : ℕ) : ℝ) ≤ 2 * X / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * X) (n := 3); push_cast at this; exact this
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : ∀ M : ℕ, M ≤ 2 * X → Real.log ((M : ℝ) + 3) ≤ Real.log (2 * X + 3) := fun M hM' =>
    Real.log_le_log (by positivity) (by have : (M : ℝ) ≤ 2 * X := (by exact_mod_cast hM'); linarith)
  have u1 := abs_chiFourLogSum_le (2 * X); have u2 := abs_chiFourLogSum_le (2 * X / 3); have u3 := abs_chiFourLogSum_le X
  have u4 := abs_chiFourLogSum_le (2 * X / 3 / 2)
  have l1 := hL (2 * X) le_rfl; have l2 := hL (2 * X / 3) (by omega); have l3 := hL X (by omega)
  have l4 := hL (2 * X / 3 / 2) (by omega)
  have l5 : Real.log (2 * X) ≤ Real.log (2 * X + 3) := Real.log_le_log (by positivity) (by linarith)
  have l6 : Real.log (((2 * X / 3 : ℕ) : ℝ) + 1) ≤ Real.log (2 * X + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [abs_le] at u1 u2 u3 u4
  rw [log_four_eq_two_mul_log_two] at hA
  push_cast at *
  nlinarith [u1.1, u2.1, u3.2, u4.2]

end MumfordTateTateForms.CharacterModFourSums
