import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.CharacterModFour

open Finset Real ArithmeticFunction

namespace MumfordTateTateForms.CharacterModFourSums

def integerSequenceE (q : ℕ) : ℤ := (q : ℤ) - 2 * ((q / 2 : ℕ) : ℤ) - ((q / 3 : ℕ) : ℤ) + 2 * ((q / 6 : ℕ) : ℤ)
def integerSequenceB (q : ℕ) : ℤ := chiFourPartialSumInt q + chiFourPartialSumInt (q / 3) - chiFourPartialSumInt (q / 2) - chiFourPartialSumInt (q / 6)
def integerSequenceI (q : ℕ) : ℤ := (if 5 ≤ q then 1 else 0) + (if 11 ≤ q then 1 else 0)

lemma floor_weights_le_of_two_le (q : ℕ) (hq : 2 ≤ q) :
    integerSequenceE q + integerSequenceB q ≤ integerSequenceI q ∧ integerSequenceE q - integerSequenceB q ≤ integerSequenceI q ∧ integerSequenceE q ≤ integerSequenceI q := by
  unfold integerSequenceE integerSequenceB integerSequenceI chiFourPartialSumInt
  split_ifs <;> omega

lemma floor_weights_one : integerSequenceE 1 = 1 ∧ integerSequenceB 1 = 1 := by
  simp [integerSequenceE, integerSequenceB, chiFourPartialSumInt]

lemma logFactorial_chiFourLogSum_identity (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d * ((integerSequenceE (N / d) : ℝ) + chiFourReal d * (integerSequenceB (N / d) : ℝ))
      = logFactorial N - 2 * logFactorial (N / 2) - logFactorial (N / 3) + 2 * logFactorial (N / 6)
        + chiFourLogSum N + chiFourLogSum (N / 3) - chiFourLogSum (N / 2) - chiFourLogSum (N / 6) := by
  have e2 : ∀ d, N / 2 / d = N / d / 2 := fun d => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have e3 : ∀ d, N / 3 / d = N / d / 3 := fun d => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have e6 : ∀ d, N / 6 / d = N / d / 6 := fun d => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [logFactorial_eq_sum_vonMangoldt (le_refl N), logFactorial_eq_sum_vonMangoldt (N := N) (Nat.div_le_self N 2), logFactorial_eq_sum_vonMangoldt (N := N) (Nat.div_le_self N 3),
    logFactorial_eq_sum_vonMangoldt (N := N) (Nat.div_le_self N 6), chiFourLogSum_eq_sum_vonMangoldt (le_refl N), chiFourLogSum_eq_sum_vonMangoldt (N := N) (Nat.div_le_self N 2),
    chiFourLogSum_eq_sum_vonMangoldt (N := N) (Nat.div_le_self N 3), chiFourLogSum_eq_sum_vonMangoldt (N := N) (Nat.div_le_self N 6)]
  simp only [e2, e3, e6, chiFourPartialSum_eq_cast, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [integerSequenceE, integerSequenceB, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  ring

lemma log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

lemma logFactorial_sub_eq_log_centralBinom (m : ℕ) : logFactorial (2 * m) - 2 * logFactorial m = Real.log (m.centralBinom : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
  rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hcb : 0 < (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [logFactorial_eq_log_factorial, logFactorial_eq_log_factorial, ← h]
  push_cast
  rw [Real.log_mul (by positivity) hf.ne', Real.log_mul hcb.ne' hf.ne']
  ring

lemma le_logFactorial_two_mul_sub (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) * Real.log 4 - Real.log (2 * X) ≤ logFactorial (2 * X) - 2 * logFactorial X := by
  rw [logFactorial_sub_eq_log_centralBinom]
  have h := Nat.four_pow_le_two_mul_self_mul_centralBinom X (by omega)
  have h' : (4 : ℝ) ^ X ≤ (2 * X : ℝ) * X.centralBinom := by exact_mod_cast h
  have hcb : 0 < (X.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos X
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul (by positivity) hcb.ne'] at this
  linarith

lemma logFactorial_sub_half_le (M : ℕ) :
    logFactorial M - 2 * logFactorial (M / 2) ≤ M * Real.log 2 + Real.log (M + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, M = 2 * m ∨ M = 2 * m + 1 := ⟨M / 2, by omega⟩
  have hcb : 0 < (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hub : Real.log (m.centralBinom : ℝ) ≤ m * Real.log 4 := by
    have : (m.centralBinom : ℝ) ≤ 4 ^ m := by exact_mod_cast Nat.centralBinom_le_four_pow m
    have := Real.log_le_log hcb this
    rwa [Real.log_pow] at this
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases hm with rfl | rfl
  · rw [show 2 * m / 2 = m by omega, logFactorial_sub_eq_log_centralBinom]
    have : 0 ≤ Real.log ((2 * m : ℕ) + 1 : ℝ) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [log_four_eq_two_mul_log_two] at hub
    push_cast at this ⊢
    nlinarith
  · rw [show (2 * m + 1) / 2 = m by omega, logFactorial_succ]
    have hc := logFactorial_sub_eq_log_centralBinom m
    rw [log_four_eq_two_mul_log_two] at hub
    have h1 : Real.log ((2 * m : ℕ) + 1 : ℝ) ≤ Real.log (((2 * m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    push_cast at h1 hc ⊢
    nlinarith

lemma chiFourLogSum_four_mul_add (k : ℕ) :
    chiFourLogSum (4 * k + 1) = chiFourLogSum (4 * k) + Real.log (4 * k + 1) ∧ chiFourLogSum (4 * k + 2) = chiFourLogSum (4 * k + 1) ∧
    chiFourLogSum (4 * k + 3) = chiFourLogSum (4 * k + 2) - Real.log (4 * k + 3) ∧ chiFourLogSum (4 * k + 4) = chiFourLogSum (4 * k + 3) := by
  have c1 : chiFourReal (4 * k + 1) = 1 := by
    simp only [chiFourReal]; split_ifs <;> first | rfl | (exfalso; omega)
  have c2 : chiFourReal (4 * k + 1 + 1) = 0 := by
    simp only [chiFourReal]; split_ifs <;> first | rfl | (exfalso; omega)
  have c3 : chiFourReal (4 * k + 2 + 1) = -1 := by
    simp only [chiFourReal]; split_ifs <;> first | rfl | (exfalso; omega)
  have c4 : chiFourReal (4 * k + 3 + 1) = 0 := by
    simp only [chiFourReal]; split_ifs <;> first | rfl | (exfalso; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chiFourLogSum_succ, c1]; push_cast; ring
  · rw [show 4 * k + 2 = 4 * k + 1 + 1 from rfl, chiFourLogSum_succ, c2]; ring
  · rw [show 4 * k + 3 = 4 * k + 2 + 1 from rfl, chiFourLogSum_succ, c3]; push_cast; ring_nf
  · rw [show 4 * k + 4 = 4 * k + 3 + 1 from rfl, chiFourLogSum_succ, c4]; ring

lemma chiFourLogSum_four_mul_bounds (k : ℕ) : -Real.log (4 * k + 1) ≤ chiFourLogSum (4 * k) ∧ chiFourLogSum (4 * k) ≤ 0 := by
  induction k with
  | zero => simp [chiFourLogSum]
  | succ k ih =>
    obtain ⟨s1, s2, s3, s4⟩ := chiFourLogSum_four_mul_add k
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, s4, s3, s2, s1]
    have a : Real.log (4 * k + 1) ≤ Real.log (4 * k + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    have b : Real.log (4 * k + 3) ≤ Real.log (4 * ((k + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    constructor <;> linarith [ih.1, ih.2]

lemma abs_chiFourLogSum_le (M : ℕ) : |chiFourLogSum M| ≤ Real.log (M + 3) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ M = 4 * k + r := ⟨M / 4, M % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨s1, s2, s3, -⟩ := chiFourLogSum_four_mul_add k
  obtain ⟨f1, f2⟩ := chiFourLogSum_four_mul_bounds k
  have l0 : 0 ≤ Real.log (4 * k + 1) := Real.log_nonneg (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have a : Real.log (4 * k + 1) ≤ Real.log (4 * k + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have b : Real.log (4 * k + 3) ≤ Real.log (((4 * k + r : ℕ) : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by push_cast; have : (0:ℝ) ≤ r := Nat.cast_nonneg r; linarith)
  rw [abs_le]
  interval_cases r <;> simp only [add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at b ⊢
  · constructor <;> linarith
  · rw [s1]; constructor <;> linarith
  · rw [s2, s1]; constructor <;> linarith
  · rw [s3, s2, s1]; constructor <;> linarith

end MumfordTateTateForms.CharacterModFourSums
