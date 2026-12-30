import Gln.ForMathlib.Valuation.AbsoluteValue.Basic

namespace Tensor

class ValuedDomainWithHeight (K : Type) [CommRing K] extends IsDomain K where
  abv : AbsoluteValue K ℝ
  isNonarchimedean : IsNonarchimedean abv
  height : RingSeminorm K := 0
  height_one : height 1 ≤ 1

export ValuedDomainWithHeight (height)

section ValuedDomainWithHeight

variable (K : Type) [CommRing K] [ValuedDomainWithHeight K]

abbrev abv : AbsoluteValue K ℝ := ValuedDomainWithHeight.abv

noncomputable abbrev integers : Subring K :=
  ((abv K).toValuation ValuedDomainWithHeight.isNonarchimedean).integer

variable {K} in
theorem mem_integers {a : K} : a ∈ integers K ↔ abv K a ≤ 1 := .rfl

end ValuedDomainWithHeight

class NormedDomain (O : Type) extends NormedCommRing O, NormOneClass O, IsDomain O, CharZero O

section NormedDomain

variable {O : Type} [NormedDomain O] {a : O}

open Classical in
noncomputable instance : ValuedDomainWithHeight O where
  abv := .trivial
  isNonarchimedean a b := by by_cases a = 0 <;> by_cases a + b = 0 <;> simp [*]
  height := normRingSeminorm O
  height_one := norm_one.le

@[simp] theorem height_eq_norm : height a = ‖a‖ := rfl

theorem abv_eq_one (ha : a ≠ 0) : abv O a = 1 := by
  classical
  exact AbsoluteValue.trivial_apply ha

@[simp] theorem abv_lt_exp {t : ℝ} : abv O a < .exp t ↔ a = 0 ∨ 0 < t := by
  by_cases ha : a = 0 <;> simp [abv_eq_one, Real.exp_pos, ha]

@[simp] theorem integers_eq_top : integers O = ⊤ :=
  top_unique fun a _ => by by_cases ha : a = 0 <;> simp [mem_integers, abv_eq_one, ha]

end NormedDomain

end Tensor
