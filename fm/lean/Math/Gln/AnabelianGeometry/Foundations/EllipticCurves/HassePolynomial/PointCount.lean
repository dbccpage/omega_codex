import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint

namespace PadicSections.G.LtHsC
open Polynomial Finset

variable {F : Type} [Field F]

theorem delta (b : F) : (PadicSections.G.LocalCurveModels.LegendreAffineCurve b).Δ = 16 * b ^ 2 * (b - 1) ^ 2 := by
  simp only [PadicSections.G.LocalCurveModels.LegendreAffineCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem eqn (b x y : F) : (PadicSections.G.LocalCurveModels.LegendreAffineCurve b).Equation x y ↔ y ^ 2 = x * (x - 1) * (x - b) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [PadicSections.G.LocalCurveModels.LegendreAffineCurve]
  constructor <;> intro h <;> linear_combination h

def ptE (W : WeierstrassCurve.Affine F) : W.Point ≃ Option {xy : F × F // W.Nonsingular xy.1 xy.2} where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun o := match o with
    | none => .zero
    | some xy => .some xy.1.1 xy.1.2 xy.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

section fin
variable [Fintype F]

theorem sum_pow_finiteField_of_lt_two_mul (k : ℕ) (hq : 2 ≤ Fintype.card F - 1) (hk : k < 2 * (Fintype.card F - 1)) :
    ∑ x : F, x ^ k = if k = Fintype.card F - 1 then -1 else 0 := by
  classical
  set q := Fintype.card F with hqd
  by_cases h1 : k < q - 1
  · rw [FiniteField.sum_pow_lt_card_sub_one (K := F) k h1, if_neg (by omega)]
  by_cases h2 : k = q - 1
  · rw [if_pos h2, h2]
    have e : ∀ x : F, x ^ (q - 1) = if x = 0 then 0 else 1 := by
      intro x; split_ifs with hx
      · rw [hx, zero_pow (by omega)]
      · exact FiniteField.pow_card_sub_one_eq_one x hx
    simp_rw [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (mem_univ 0), card_univ, ← hqd,
      Nat.cast_sub (by omega), FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  · have e : ∀ x : F, x ^ k = x ^ (k - (q - 1)) := by
      intro x
      by_cases hx : x = 0
      · rw [hx, zero_pow (by omega), zero_pow (by omega)]
      · rw [show k = (k - (q - 1)) + (q - 1) by omega, pow_add, FiniteField.pow_card_sub_one_eq_one x hx,
          mul_one, Nat.add_sub_cancel]
    simp_rw [e]
    rw [FiniteField.sum_pow_lt_card_sub_one (K := F) (k - (q - 1)) (by omega), if_neg h2]

theorem sum_eval (g : F[X]) (N : ℕ) (hg : g.natDegree ≤ N) (hq : 2 ≤ Fintype.card F - 1)
    (hN : N < 2 * (Fintype.card F - 1)) (hqN : Fintype.card F - 1 ≤ N) :
    ∑ x : F, g.eval x = - g.coeff (Fintype.card F - 1) := by
  have e : ∀ x : F, g.eval x = ∑ k ∈ range (N + 1), g.coeff k * x ^ k := fun x =>
    eval_eq_sum_range' (by omega) x
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [sum_pow_finiteField_of_lt_two_mul k hq (by have := Finset.mem_range.mp hk; omega)])]
  simp only [mul_ite, mul_neg, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (range (N + 1)) (Fintype.card F - 1), if_pos (Finset.mem_range.mpr (by omega))]

end fin
end PadicSections.G.LtHsC

namespace PadicSections.G.LtHsC
open Polynomial Finset
variable {F : Type} [Field F]

theorem sum_ite_sq_eq_pow_card_div_two_add_one [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) (c : F) :
    (∑ y : F, if y ^ 2 = c then (1 : F) else 0) = c ^ (Fintype.card F / 2) + 1 := by
  have h := quadraticChar_card_sqrts hF c
  have h' := quadraticChar_eq_pow_of_char_ne_two' hF c
  have e : (∑ y : F, if y ^ 2 = c then (1 : F) else 0) = ((#{x : F | x ^ 2 = c}.toFinset : ℕ) : F) := by
    rw [Set.toFinset_setOf, Finset.card_filter]; push_cast; rfl
  rw [e, ← Int.cast_natCast, h, Int.cast_add, h', Int.cast_one]

theorem count [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) (b : F) (hb : b ≠ 0) (hb1 : b ≠ 1) :
    (Nat.card (PadicSections.G.LocalCurveModels.LegendreAffineCurve b).Point : F) =
      1 - ((X * (X - 1) * (X - C b)) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) := by
  classical
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have hΔ : (PadicSections.G.LocalCurveModels.LegendreAffineCurve b).Δ ≠ 0 := by
    rw [delta]; exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hb)) (pow_ne_zero _ (sub_ne_zero.mpr hb1))
  set f : F[X] := X * (X - 1) * (X - C b) with hf
  have hev : ∀ x, f.eval x = x * (x - 1) * (x - b) := by intro x; simp [hf]
  have hns : ∀ xy : F × F, (PadicSections.G.LocalCurveModels.LegendreAffineCurve b).Nonsingular xy.1 xy.2 ↔ xy.2 ^ 2 = f.eval xy.1 := by
    intro xy; rw [hev, ← eqn]; exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm
  have hc1 : Nat.card (PadicSections.G.LocalCurveModels.LegendreAffineCurve b).Point = Fintype.card {xy : F × F // xy.2 ^ 2 = f.eval xy.1} + 1 := by
    rw [Nat.card_congr (ptE _), Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_congr (Equiv.subtypeEquivRight hns)]
  have hc2 : (Fintype.card {xy : F × F // xy.2 ^ 2 = f.eval xy.1} : F) =
      ∑ x : F, ∑ y : F, if y ^ 2 = f.eval x then (1 : F) else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
    push_cast; rfl
  set m := (Fintype.card F - 1) / 2 with hm
  have hm2 : Fintype.card F / 2 = m := by omega
  have hqm : Fintype.card F - 1 = 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  have hdf : f.natDegree ≤ 3 := by rw [hf]; compute_degree
  have hdfm : (f ^ m).natDegree ≤ 3 * m := by
    have := natDegree_pow_le_of_le m hdf; rw [mul_comm]; exact this
  have hs := sum_eval (f ^ m) (3 * m) hdfm (by omega) (by omega) (by omega)
  have hc3 : (∑ x : F, ∑ y : F, if y ^ 2 = f.eval x then (1 : F) else 0) = - (f ^ m).coeff (Fintype.card F - 1) := by
    simp_rw [sum_ite_sq_eq_pow_card_div_two_add_one hF, hm2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      FiniteField.cast_card_eq_zero, add_zero, ← hs]
    simp_rw [eval_pow]
  rw [hc1, Nat.cast_add, hc2, hc3, Nat.cast_one]; ring

end PadicSections.G.LtHsC
