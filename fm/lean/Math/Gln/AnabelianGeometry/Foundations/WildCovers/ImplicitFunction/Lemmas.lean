import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.Reexpansion

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

open Polynomial

def ConstantTermDominates (σ : ℝ) (P : ℂ_[q][X]) : Prop :=
  ∀ n, 1 ≤ n → ‖P.coeff n‖ * σ ^ n < ‖P.coeff 0‖

theorem constantTermDominates_mul {σ : ℝ} (hσ : 0 ≤ σ) {P Q : ℂ_[q][X]} (hP : ConstantTermDominates σ P)
    (hQ : ConstantTermDominates σ Q) : ConstantTermDominates σ (P * Q) := by
  intro n hn
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_mul, norm_mul]
  have hne : (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)).Nonempty := ⟨(0, n), by simp⟩
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    hne (fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hP0 : 0 ≤ ‖P.coeff 0‖ := norm_nonneg _
  have hQ0 : 0 < ‖Q.coeff 0‖ := lt_of_le_of_lt (by positivity) (hQ 1 le_rfl)
  have hP0' : 0 < ‖P.coeff 0‖ := lt_of_le_of_lt (by positivity) (hP 1 le_rfl)
  have key : ‖P.coeff x.1 * Q.coeff x.2‖ * σ ^ n < ‖P.coeff 0‖ * ‖Q.coeff 0‖ := by
    rw [norm_mul, ← hx, pow_add]
    have e : ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ * (σ ^ x.1 * σ ^ x.2) =
      (‖P.coeff x.1‖ * σ ^ x.1) * (‖Q.coeff x.2‖ * σ ^ x.2) := by ring
    rw [e]
    have lP : ‖P.coeff x.1‖ * σ ^ x.1 ≤ ‖P.coeff 0‖ := by
      rcases Nat.eq_zero_or_pos x.1 with h | h
      · simp [h]
      · exact (hP _ h).le
    have lQ : ‖Q.coeff x.2‖ * σ ^ x.2 ≤ ‖Q.coeff 0‖ := by
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · simp [h]
      · exact (hQ _ h).le
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · have h2 : 1 ≤ x.2 := by omega
      calc _ ≤ ‖P.coeff 0‖ * (‖Q.coeff x.2‖ * σ ^ x.2) :=
            mul_le_mul_of_nonneg_right lP (by positivity)
        _ < _ := mul_lt_mul_of_pos_left (hQ _ h2) hP0'
    · calc _ ≤ (‖P.coeff x.1‖ * σ ^ x.1) * ‖Q.coeff 0‖ :=
            mul_le_mul_of_nonneg_left lQ (by positivity)
        _ < _ := mul_lt_mul_of_pos_right (hP _ h) hQ0
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by positivity)) key


theorem constantTermDominates_lin {σ : ℝ} (hσ : 0 ≤ σ) {r : ℂ_[q]} (hr : σ < ‖r‖) :
    ConstantTermDominates σ (X - C r) := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simpa [coeff_X, coeff_C] using hr
  · have h1 : (X - C r : ℂ_[q][X]).coeff n = 0 := by
      rw [coeff_sub, coeff_X, coeff_C]; simp [show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    rw [h1, norm_zero, zero_mul]
    simpa [coeff_X, coeff_C] using hσ.trans_lt hr

theorem constantTermDominates_C {σ : ℝ} {c : ℂ_[q]} (hc : c ≠ 0) : ConstantTermDominates σ (C c) := by
  intro n hn
  rw [coeff_C, if_neg (by omega), norm_zero, zero_mul, coeff_C_zero]
  exact norm_pos_iff.2 hc

theorem constantTermDominates_prod {σ : ℝ} (hσ : 0 ≤ σ) (s : Multiset ℂ_[q]) (hs : ∀ r ∈ s, σ < ‖r‖) :
    ConstantTermDominates σ (s.map (fun r => X - C r)).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using constantTermDominates_C (σ := σ) (one_ne_zero : (1 : ℂ_[q]) ≠ 0)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact constantTermDominates_mul hσ (constantTermDominates_lin hσ (hs a (Multiset.mem_cons_self a s)))
      (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))

theorem exists_root_norm_le_of_not_constantTermDominates {σ : ℝ} (hσ : 0 ≤ σ) {P : ℂ_[q][X]} (hP : P ≠ 0)
    (hD : ¬ ConstantTermDominates σ P) : ∃ r : ℂ_[q], P.IsRoot r ∧ ‖r‖ ≤ σ := by
  by_contra H
  push Not at H
  apply hD
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  rw [← e]
  exact constantTermDominates_mul hσ (constantTermDominates_C (leadingCoeff_ne_zero.2 hP))
    (constantTermDominates_prod hσ _ fun r hr => H r ((mem_roots hP).1 hr))

end Y
end PadicSections
