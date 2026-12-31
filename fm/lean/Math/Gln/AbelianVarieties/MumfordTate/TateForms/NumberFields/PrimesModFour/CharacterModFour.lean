import Mathlib

open Finset Real ArithmeticFunction

namespace MumfordTateTateForms.CharacterModFourSums

noncomputable def chiFourReal (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chiFourReal_mul (m n : ℕ) : chiFourReal (m * n) = chiFourReal m * chiFourReal n := by
  unfold chiFourReal
  rw [Nat.mul_mod]
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize m % 4 = a at *
  generalize n % 4 = b at *
  interval_cases a <;> interval_cases b <;> norm_num

lemma chiFourReal_le_one (n : ℕ) : chiFourReal n ≤ 1 := by unfold chiFourReal; split_ifs <;> norm_num

lemma chiFourReal_cases (n : ℕ) : chiFourReal n = 1 ∨ chiFourReal n = 0 ∨ chiFourReal n = -1 := by
  unfold chiFourReal; split_ifs <;> simp

noncomputable def chiFourPartialSum (k : ℕ) : ℝ := ∑ j ∈ Icc 1 k, chiFourReal j

def chiFourPartialSumInt (k : ℕ) : ℤ := if k % 4 = 1 ∨ k % 4 = 2 then 1 else 0

lemma chiFourPartialSum_eq_cast (k : ℕ) : chiFourPartialSum k = (chiFourPartialSumInt k : ℝ) := by
  induction k with
  | zero => simp [chiFourPartialSum, chiFourPartialSumInt]
  | succ k ih =>
    rw [chiFourPartialSum, Finset.sum_Icc_succ_top (by omega), ← chiFourPartialSum, ih, chiFourReal, chiFourPartialSumInt, chiFourPartialSumInt]
    have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    rw [h1]
    generalize k % 4 = a at *
    interval_cases a <;> norm_num

lemma sum_divisors_eq_sum_multiples (a b : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Icc 1 M, ∑ d ∈ i.divisors, a d * b (i / d)
      = ∑ d ∈ Icc 1 M, a d * ∑ j ∈ Icc 1 (M / d), b j := by
  induction M with
  | zero => simp
  | succ M ih =>
    have key : ∀ d ∈ Icc 1 M, a d * ∑ j ∈ Icc 1 ((M + 1) / d), b j
        = a d * ∑ j ∈ Icc 1 (M / d), b j + if d ∣ M + 1 then a d * b ((M + 1) / d) else 0 := by
      intro d _
      rw [Nat.succ_div]
      split_ifs with h
      · rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (M / d))]; ring
      · simp
    have hD : ∑ d ∈ (M + 1).divisors, a d * b ((M + 1) / d)
        = ∑ d ∈ Icc 1 M, (if d ∣ M + 1 then a d * b ((M + 1) / d) else 0) + a (M + 1) * b 1 := by
      rw [Nat.divisors, Finset.sum_filter]
      have : Ico 1 (M + 1 + 1) = Icc 1 (M + 1) := by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [this, Finset.sum_Icc_succ_top (by omega), if_pos dvd_rfl, Nat.div_self (by omega)]
    rw [Finset.sum_Icc_succ_top (by omega), ih, hD, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_congr rfl key, Finset.sum_add_distrib, Nat.div_self (by omega)]
    simp
    ring

lemma sum_divisors_eq_sum_multiples_of_le (a b : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ i ∈ Icc 1 M, ∑ d ∈ i.divisors, a d * b (i / d)
      = ∑ d ∈ Icc 1 N, a d * ∑ j ∈ Icc 1 (M / d), b j := by
  rw [sum_divisors_eq_sum_multiples]
  apply Finset.sum_subset
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x hx hx'
    simp only [Finset.mem_Icc, not_and, not_le] at hx hx'
    rw [Nat.div_eq_of_lt (hx' hx.1)]
    simp

noncomputable def logFactorial (M : ℕ) : ℝ := ∑ i ∈ Icc 1 M, Real.log i

noncomputable def chiFourLogSum (M : ℕ) : ℝ := ∑ i ∈ Icc 1 M, chiFourReal i * Real.log i

lemma logFactorial_eq_sum_vonMangoldt {M N : ℕ} (h : M ≤ N) :
    logFactorial M = ∑ d ∈ Icc 1 N, Λ d * ((M / d : ℕ) : ℝ) := by
  have h1 : logFactorial M = ∑ i ∈ Icc 1 M, ∑ d ∈ i.divisors, Λ d * (fun _ => (1 : ℝ)) (i / d) := by
    unfold logFactorial
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [vonMangoldt_sum]
  rw [h1, sum_divisors_eq_sum_multiples_of_le (fun d => Λ d) (fun _ => (1 : ℝ)) h]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp

lemma chiFourLogSum_eq_sum_vonMangoldt {M N : ℕ} (h : M ≤ N) :
    chiFourLogSum M = ∑ d ∈ Icc 1 N, (Λ d * chiFourReal d) * chiFourPartialSum (M / d) := by
  have h1 : chiFourLogSum M = ∑ i ∈ Icc 1 M, ∑ d ∈ i.divisors, (Λ d * chiFourReal d) * chiFourReal (i / d) := by
    unfold chiFourLogSum
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ d ∈ i.divisors, (Λ d * chiFourReal d) * chiFourReal (i / d) = chiFourReal i * Λ d := by
      intro d hd
      have hdi : d ∣ i := Nat.dvd_of_mem_divisors hd
      conv_rhs => rw [← Nat.mul_div_cancel' hdi, chiFourReal_mul]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, vonMangoldt_sum]
  rw [h1, sum_divisors_eq_sum_multiples_of_le (fun d => Λ d * chiFourReal d) chiFourReal h]
  rfl

lemma logFactorial_succ (M : ℕ) : logFactorial (M + 1) = logFactorial M + Real.log (M + 1) := by
  rw [logFactorial, Finset.sum_Icc_succ_top (by omega), ← logFactorial]; push_cast; ring

lemma chiFourLogSum_succ (M : ℕ) : chiFourLogSum (M + 1) = chiFourLogSum M + chiFourReal (M + 1) * Real.log (M + 1) := by
  rw [chiFourLogSum, Finset.sum_Icc_succ_top (by omega), ← chiFourLogSum]; push_cast; ring

lemma logFactorial_eq_log_factorial (M : ℕ) : logFactorial M = Real.log (M.factorial : ℝ) := by
  induction M with
  | zero => simp [logFactorial]
  | succ M ih =>
    rw [logFactorial_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast; ring

end MumfordTateTateForms.CharacterModFourSums
