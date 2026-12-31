import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.BaseAbsoluteValues
open Polynomial

noncomputable def intAbsoluteValue : AbsoluteValue ℤ ℝ where
  toFun n := |(n : ℝ)|
  map_mul' a b := by simp [abs_mul]
  nonneg' a := abs_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    show |((a + b : ℤ) : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)|
    push_cast
    exact abs_add_le _ _

open Classical in
noncomputable def twoPowNatDegree {k : Type} [Field k] (p : k[X]) : ℝ := if p = 0 then 0 else (2 : ℝ) ^ p.natDegree

theorem twoPowNatDegree_zero {k : Type} [Field k] : twoPowNatDegree (0 : k[X]) = 0 := by simp [twoPowNatDegree]

theorem twoPowNatDegree_of_ne_zero {k : Type} [Field k] {p : k[X]} (h : p ≠ 0) : twoPowNatDegree p = (2 : ℝ) ^ p.natDegree := by simp [twoPowNatDegree, h]

theorem twoPowNatDegree_nonneg {k : Type} [Field k] (p : k[X]) : 0 ≤ twoPowNatDegree p := by
  by_cases hp : p = 0
  · rw [hp, twoPowNatDegree_zero]
  · rw [twoPowNatDegree_of_ne_zero hp]; positivity

noncomputable def degreeAbsoluteValue (k : Type) [Field k] : AbsoluteValue k[X] ℝ where
  toFun p := twoPowNatDegree p
  map_mul' p q := by
    by_cases hp : p = 0
    · simp [hp, twoPowNatDegree_zero]
    by_cases hq : q = 0
    · simp [hq, twoPowNatDegree_zero]
    rw [twoPowNatDegree_of_ne_zero hp, twoPowNatDegree_of_ne_zero hq, twoPowNatDegree_of_ne_zero (mul_ne_zero hp hq), natDegree_mul hp hq, pow_add]
  nonneg' p := twoPowNatDegree_nonneg p
  eq_zero' p := by
    show twoPowNatDegree p = 0 ↔ p = 0
    by_cases hp : p = 0
    · simp [hp, twoPowNatDegree_zero]
    · rw [twoPowNatDegree_of_ne_zero hp]; simp [hp]
  add_le' p q := by
    show twoPowNatDegree (p + q) ≤ twoPowNatDegree p + twoPowNatDegree q
    by_cases hp : p = 0
    · simp [hp, twoPowNatDegree_zero]
    by_cases hq : q = 0
    · simp [hq, twoPowNatDegree_zero]
    by_cases hs : p + q = 0
    · rw [hs, twoPowNatDegree_zero]; exact add_nonneg (twoPowNatDegree_nonneg p) (twoPowNatDegree_nonneg q)
    rw [twoPowNatDegree_of_ne_zero hp, twoPowNatDegree_of_ne_zero hq, twoPowNatDegree_of_ne_zero hs]
    have h1 : (0 : ℝ) ≤ 2 ^ p.natDegree := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ q.natDegree := by positivity
    rcases le_max_iff.1 (natDegree_add_le p q) with h | h
    · have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h
      linarith
    · have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h
      linarith

end HilbertianFields.HilbertianProofs.BaseAbsoluteValues

open Polynomial in
theorem HilbertianFields.HilbertianProofs.rootlessHilbertianRatAndRatFunc_of_discreteSubring (h1 : HilbertianFields.RootlessHilbertianOfDiscreteSubring) (h2 : HilbertianFields.AbsoluteValueExtendsToFractionField) : HilbertianFields.RootlessHilbertianRatAndRatFunc := by
  refine ⟨?_, fun k _ => ?_⟩
  · obtain ⟨w, hw⟩ := h2 ℤ ℚ HilbertianFields.HilbertianProofs.BaseAbsoluteValues.intAbsoluteValue
    refine h1 ℤ ℚ w (fun r hr => ?_) ⟨2, ?_⟩
    · rw [hw]
      show (1 : ℝ) ≤ |(r : ℝ)|
      exact_mod_cast Int.one_le_abs hr
    · rw [hw]
      show (1 : ℝ) < |((2 : ℤ) : ℝ)|
      norm_num
  · obtain ⟨w, hw⟩ := h2 k[X] (RatFunc k) (HilbertianFields.HilbertianProofs.BaseAbsoluteValues.degreeAbsoluteValue k)
    refine h1 k[X] (RatFunc k) w (fun r hr => ?_) ⟨X, ?_⟩
    · rw [hw]
      show (1 : ℝ) ≤ HilbertianFields.HilbertianProofs.BaseAbsoluteValues.twoPowNatDegree r
      rw [HilbertianFields.HilbertianProofs.BaseAbsoluteValues.twoPowNatDegree_of_ne_zero hr]
      exact one_le_pow₀ (by norm_num)
    · rw [hw]
      show (1 : ℝ) < HilbertianFields.HilbertianProofs.BaseAbsoluteValues.twoPowNatDegree (X : k[X])
      rw [HilbertianFields.HilbertianProofs.BaseAbsoluteValues.twoPowNatDegree_of_ne_zero X_ne_zero, natDegree_X]
      norm_num
