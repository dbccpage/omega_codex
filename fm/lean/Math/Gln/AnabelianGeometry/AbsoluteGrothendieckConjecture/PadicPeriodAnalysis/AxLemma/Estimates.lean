import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma

open Polynomial

section Coeff

variable {L : Type*} [Field L]

theorem norm_coeff_prod_X_sub_C_le_pow (N : L → ℝ) (hN0 : N 0 = 0) (hN1 : N 1 ≤ 1)
    (hneg : ∀ a, N (-a) = N a) (hmul : ∀ a b, N (a * b) ≤ N a * N b)
    (hna : ∀ a b, N (a + b) ≤ max (N a) (N b)) (hnn : ∀ a, 0 ≤ N a)
    {ε : ℝ} (hε : 0 ≤ ε) (s : Multiset L) (hs : ∀ b ∈ s, N b ≤ ε) (m : ℕ) :
    N ((s.map (fun b => X - C b)).prod.coeff m) ≤ ε ^ (Multiset.card s - m) := by
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, zero_tsub, pow_zero]
    rcases m with _ | m
    · simpa using hN1
    · simp [coeff_one, hN0]
  | cons a s ih =>
    have hs' : ∀ b ∈ s, N b ≤ ε := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha : N a ≤ ε := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, Multiset.card_cons]
    set P := (s.map (fun b => X - C b)).prod with hP
    have hdeg : P.natDegree = Multiset.card s := by
      rw [hP, natDegree_multiset_prod_X_sub_C_eq_card]
    rcases m with _ | i
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, hneg]
      calc N (P.coeff 0 * a) ≤ N (P.coeff 0) * N a := hmul _ _
        _ ≤ ε ^ (Multiset.card s - 0) * ε :=
          mul_le_mul (ih hs' 0) ha (hnn _) (pow_nonneg hε _)
        _ = ε ^ (Multiset.card s + 1 - 0) := by simp [pow_succ]
    · rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (hna _ _).trans (max_le ?_ ?_)
      · calc N (P.coeff i) ≤ ε ^ (Multiset.card s - i) := ih hs' i
          _ = ε ^ (Multiset.card s + 1 - (i + 1)) := by congr 1; omega
      · rw [hneg]
        by_cases hi : i + 1 ≤ Multiset.card s
        · calc N (P.coeff (i + 1) * a) ≤ N (P.coeff (i + 1)) * N a := hmul _ _
            _ ≤ ε ^ (Multiset.card s - (i + 1)) * ε :=
              mul_le_mul (ih hs' (i + 1)) ha (hnn _) (pow_nonneg hε _)
            _ = ε ^ (Multiset.card s + 1 - (i + 1)) := by
              rw [← pow_succ]; congr 1; omega
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, hN0]
          exact pow_nonneg hε _

end Coeff

theorem pow_card_le_multiset_prod_map {α : Type*} (t : Multiset α) (g : α → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ t, c ≤ g z) : c ^ Multiset.card t ≤ (t.map g).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ, mul_comm]
    have ha := h a (Multiset.mem_cons_self a t)
    exact mul_le_mul ha (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))
      (pow_nonneg hc _) (hc.trans ha)

noncomputable def axExponent (p n : ℕ) : ℝ := 2 - 2 / (p : ℝ) ^ (Nat.log p n)

theorem axExponent_mono {p : ℕ} (hp : 1 < p) {n m : ℕ} (h : n ≤ m) : axExponent p n ≤ axExponent p m := by
  unfold axExponent
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have : (p : ℝ) ^ Nat.log p n ≤ (p : ℝ) ^ Nat.log p m := pow_le_pow_right₀ hp1 (Nat.log_mono_right h)
  have h0 : 0 < (p : ℝ) ^ Nat.log p n := by positivity
  have : 2 / (p : ℝ) ^ Nat.log p m ≤ 2 / (p : ℝ) ^ Nat.log p n :=
    div_le_div_of_nonneg_left (by norm_num) h0 this
  linarith

theorem axExponent_nonneg {p : ℕ} (hp : 1 < p) (n : ℕ) : 0 ≤ axExponent p n := by
  unfold axExponent
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have : 1 ≤ (p : ℝ) ^ Nat.log p n := one_le_pow₀ hp1
  have : 2 / (p : ℝ) ^ Nat.log p n ≤ 2 := div_le_self (by norm_num) this
  linarith

theorem axExponent_le_two (p n : ℕ) : axExponent p n ≤ 2 := by
  unfold axExponent
  have : 0 ≤ 2 / (p : ℝ) ^ Nat.log p n := by positivity
  linarith

theorem axExponent_step {p : ℕ} (hp : 2 ≤ p) (k d : ℕ) (hd : d ≤ p ^ (k + 1) - p ^ k) :
    1 / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) + axExponent p d ≤ axExponent p (p ^ (k + 1)) := by
  have hp1 : 1 < p := by omega
  have hpk : 0 < p ^ k := pow_pos (by omega) k
  have hle : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlog : Nat.log p d ≤ k := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : d < p ^ (k + 1) := by omega
      exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow h.ne' this)
  have hsd : axExponent p d ≤ 2 - 2 / (p : ℝ) ^ k := by
    unfold axExponent
    have h0 : 0 < (p : ℝ) ^ Nat.log p d := by positivity
    have : (p : ℝ) ^ Nat.log p d ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hp1.le) hlog
    have : 2 / (p : ℝ) ^ k ≤ 2 / (p : ℝ) ^ Nat.log p d := div_le_div_of_nonneg_left (by norm_num) h0 this
    linarith
  have hsn : axExponent p (p ^ (k + 1)) = 2 - 2 / (p : ℝ) ^ (k + 1) := by
    unfold axExponent; rw [Nat.log_pow hp1]
  rw [hsn]
  have hc : ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ k := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hc]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ht : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have key : 1 / (((p : ℝ) - 1) * (p : ℝ) ^ k) ≤ 2 / (p : ℝ) ^ k - 2 / (p : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    have e : 2 / (p : ℝ) ^ k - 2 / ((p : ℝ) ^ k * p) = 2 * ((p : ℝ) - 1) / ((p : ℝ) ^ k * p) := by
      field_simp
    rw [e, div_le_div_iff₀ (by nlinarith) (by positivity)]
    have : (0 : ℝ) ≤ (p : ℝ) ^ k := ht.le
    nlinarith [mul_nonneg this (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * p - 1) (by linarith : (0:ℝ) ≤ p - 2))]
  linarith

end AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma
