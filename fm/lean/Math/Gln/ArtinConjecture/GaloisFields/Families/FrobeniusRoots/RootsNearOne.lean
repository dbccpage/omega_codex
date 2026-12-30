import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.PrincipalUnitPowers
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.ResiduallyTrivial

set_option autoImplicit false

open scoped Classical Polynomial
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

def Near {p : ℕ} [Fact p.Prime] (D : (AutomorphyLiftingStatement.Ql p)[X]) : Prop := ∀ k, ‖D.coeff k‖ < 1

def HasIntegralCoeffs₇ {p : ℕ} [Fact p.Prime] (A : (AutomorphyLiftingStatement.Ql p)[X]) : Prop := ∀ k, ‖A.coeff k‖ ≤ 1

theorem sum_le {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (f : ι → AutomorphyLiftingStatement.Ql p) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem near_add {p : ℕ} [Fact p.Prime] {A B : (AutomorphyLiftingStatement.Ql p)[X]} (hA : Near A) (hB : Near B) : Near (A + B) :=
  fun k => by
    rw [coeff_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hA k) (hB k))

theorem near_mul {p : ℕ} [Fact p.Prime] {A D : (AutomorphyLiftingStatement.Ql p)[X]} (hA : HasIntegralCoeffs₇ A) (hD : Near D) :
    Near (A * D) := fun k => by
  rw [coeff_mul]
  refine sum_lt _ _ one_pos fun x _ => ?_
  rw [norm_mul]
  calc ‖A.coeff x.1‖ * ‖D.coeff x.2‖ ≤ 1 * ‖D.coeff x.2‖ :=
        mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hD _

theorem hasIntegralCoeffs_mul₄ {p : ℕ} [Fact p.Prime] {A B : (AutomorphyLiftingStatement.Ql p)[X]} (hA : HasIntegralCoeffs₇ A) (hB : HasIntegralCoeffs₇ B) : HasIntegralCoeffs₇ (A * B) :=
  fun k => by
    rw [coeff_mul]
    refine sum_le _ _ zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)

theorem intg_X_sub_C_of_norm_le_one {p : ℕ} [Fact p.Prime] {a : AutomorphyLiftingStatement.Ql p} (ha : ‖a‖ ≤ 1) : HasIntegralCoeffs₇ (X - C a) := fun k => by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases Nat.lt_trichotomy k 1 with h | rfl | h
  · have : k = 0 := by omega
    subst this; simp [ha]
  · simp
  · rw [if_neg (by omega), if_neg (by omega)]; simp

theorem intg_pow_of_intg {p : ℕ} [Fact p.Prime] {A : (AutomorphyLiftingStatement.Ql p)[X]} (hA : HasIntegralCoeffs₇ A) (n : ℕ) : HasIntegralCoeffs₇ (A ^ n) := by
  induction n with
  | zero => intro k; rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact hasIntegralCoeffs_mul₄ ih hA

theorem near_prod {p : ℕ} [Fact p.Prime] (s : Multiset (AutomorphyLiftingStatement.Ql p)) (hs : ∀ a ∈ s, ‖a - 1‖ < 1) :
    Near ((s.map fun a => X - C a).prod - (X - C 1) ^ s.card) := by
  induction s using Multiset.induction_on with
  | empty => intro k; simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have e : ((a ::ₘ s).map fun a => X - C a).prod - (X - C 1) ^ (a ::ₘ s).card =
        (X - C a) * ((s.map fun a => X - C a).prod - (X - C 1) ^ s.card) + C (1 - a) * (X - C 1) ^ s.card := by
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', C_sub, C_1]; ring
    rw [e]
    refine near_add (near_mul (intg_X_sub_C_of_norm_le_one (norm_eq_one_of_norm_sub_one_lt_one₃ ha).le) ih') fun k => ?_
    rw [coeff_C_mul, norm_mul, norm_sub_rev]
    calc ‖a - 1‖ * ‖(((X - C 1) ^ s.card : (AutomorphyLiftingStatement.Ql p)[X])).coeff k‖ ≤ ‖a - 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (intg_pow_of_intg (intg_X_sub_C_of_norm_le_one (by rw [norm_one])) _ k) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact ha

theorem eval_small {p : ℕ} [Fact p.Prime] {D : (AutomorphyLiftingStatement.Ql p)[X]} (hD : Near D) {w : AutomorphyLiftingStatement.Ql p} (hw : ‖w‖ ≤ 1) :
    ‖D.eval w‖ < 1 := by
  rw [eval_eq_sum_range]
  refine sum_lt _ _ one_pos fun k _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖D.coeff k‖ * ‖w‖ ^ k ≤ ‖D.coeff k‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hD k

theorem root_le_one {p : ℕ} [Fact p.Prime] {R : (AutomorphyLiftingStatement.Ql p)[X]} (hR : R.Monic) (hi : HasIntegralCoeffs₇ R) {w : AutomorphyLiftingStatement.Ql p}
    (hw : R.IsRoot w) : ‖w‖ ≤ 1 := by
  by_contra h
  push Not at h
  set n := R.natDegree
  have e : R.eval w = w ^ n + ∑ k ∈ Finset.range n, R.coeff k * w ^ k := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hR.coeff_natDegree, one_mul, add_comm]
  have hpos : 0 < ‖w‖ ^ n := pow_pos (lt_trans zero_lt_one h) n
  have hs : ‖∑ k ∈ Finset.range n, R.coeff k * w ^ k‖ < ‖w‖ ^ n := by
    refine sum_lt _ _ hpos fun k hk => ?_
    rw [norm_mul, norm_pow]
    calc ‖R.coeff k‖ * ‖w‖ ^ k ≤ 1 * ‖w‖ ^ k := mul_le_mul_of_nonneg_right (hi k) (by positivity)
      _ = ‖w‖ ^ k := one_mul _
      _ < ‖w‖ ^ n := pow_lt_pow_right₀ h (Finset.mem_range.1 hk)
  have h0 : w ^ n = -∑ k ∈ Finset.range n, R.coeff k * w ^ k := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← e]; exact hw
  have h1 := congrArg norm h0
  rw [norm_neg, norm_pow] at h1
  rw [← h1] at hs
  exact lt_irrefl _ hs

theorem root_near_one {p : ℕ} [Fact p.Prime] {R : (AutomorphyLiftingStatement.Ql p)[X]} (hR : R.Monic) (hi : HasIntegralCoeffs₇ R) (n : ℕ)
    (hn : Near (R - (X - C 1) ^ n)) {w : AutomorphyLiftingStatement.Ql p} (hw : R.IsRoot w) : ‖w - 1‖ < 1 := by
  have hw1 := root_le_one hR hi hw
  have e : (w - 1) ^ n = -(R - (X - C 1) ^ n).eval w := by
    rw [eval_sub, hw.eq_zero, eval_pow, eval_sub, eval_X, eval_C]; ring
  have h := eval_small hn hw1
  rw [← norm_neg, ← e, norm_pow] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp at h
  · exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hn0.ne').1 h

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
