import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_const_le_one_at_place (x : HPlace k F) (c : k) : x.1.valuation (algebraMap k F c) ≤ 1 :=
  (x.1.valuation_le_one_iff _).2 (x.2.1 c)

theorem valuation_const_eq_one_at_place (x : HPlace k F) {c : k} (hc : c ≠ 0) :
    x.1.valuation (algebraMap k F c) = 1 := by
  have hm : x.1.valuation (algebraMap k F c) * x.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have hlt : x.1.valuation (algebraMap k F c) < 1 := lt_of_le_of_ne (valuation_const_le_one_at_place x c) hne
  have h3 := (mul_le_of_le_one_right' (valuation_const_le_one_at_place x c⁻¹)).trans_lt hlt
  rw [hm] at h3
  exact lt_irrefl _ h3

theorem valuation_le_one_of_sub_const_lt_one₂ (x : HPlace k F) {h : F} {c : k}
    (hh : x.1.valuation (h - algebraMap k F c) < 1) : x.1.valuation h ≤ 1 := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  calc x.1.valuation h = x.1.valuation ((h - algebraMap k F c) + algebraMap k F c) := by rw [← e]
    _ ≤ 1 := (x.1.valuation.map_add _ _).trans (max_le hh.le (valuation_const_le_one_at_place x c))

theorem place_valuation_add_lt_one (x : HPlace k F) {a b : F} (ha : x.1.valuation a < 1)
    (hb : x.1.valuation b < 1) : x.1.valuation (a + b) < 1 :=
  (x.1.valuation.map_add a b).trans_lt (max_lt ha hb)

theorem place_valuation_mul_lt_one (x : HPlace k F) {a b : F} (ha : x.1.valuation a < 1)
    (hb : x.1.valuation b ≤ 1) : x.1.valuation (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem value_at_place_unique₄ (x : HPlace k F) {h : F} {a a' : k}
    (ha : x.1.valuation (h - algebraMap k F a) < 1) (ha' : x.1.valuation (h - algebraMap k F a') < 1) :
    a = a' := by
  by_contra hne
  have e : algebraMap k F (a' - a) = (h - algebraMap k F a) + -(h - algebraMap k F a') := by
    rw [map_sub]; ring
  have h1 : x.1.valuation (algebraMap k F (a' - a)) < 1 := by
    rw [e]; exact place_valuation_add_lt_one x ha (by rw [Valuation.map_neg]; exact ha')
  rw [valuation_const_eq_one_at_place x (sub_ne_zero.2 (Ne.symm hne))] at h1
  exact lt_irrefl _ h1

theorem valuation_mul_sub_const_mul_lt_one (x : HPlace k F) {h1 h2 : F} {c1 c2 : k}
    (h1x : x.1.valuation (h1 - algebraMap k F c1) < 1)
    (h2x : x.1.valuation (h2 - algebraMap k F c2) < 1) :
    x.1.valuation (h1 * h2 - algebraMap k F (c1 * c2)) < 1 := by
  have e : h1 * h2 - algebraMap k F (c1 * c2) =
      (h1 - algebraMap k F c1) * h2 + (h2 - algebraMap k F c2) * algebraMap k F c1 := by
    rw [map_mul]; ring
  rw [e]
  exact place_valuation_add_lt_one x (place_valuation_mul_lt_one x h1x (valuation_le_one_of_sub_const_lt_one₂ x h2x)) (place_valuation_mul_lt_one x h2x (valuation_const_le_one_at_place x c1))

theorem valuation_add_sub_const_add_lt_one (x : HPlace k F) {h1 h2 : F} {c1 c2 : k}
    (h1x : x.1.valuation (h1 - algebraMap k F c1) < 1)
    (h2x : x.1.valuation (h2 - algebraMap k F c2) < 1) :
    x.1.valuation (h1 + h2 - algebraMap k F (c1 + c2)) < 1 := by
  have e : h1 + h2 - algebraMap k F (c1 + c2) =
      (h1 - algebraMap k F c1) + (h2 - algebraMap k F c2) := by
    rw [map_add]; ring
  rw [e]; exact place_valuation_add_lt_one x h1x h2x

def HasCommonValue (x y : HPlace k F) (h : F) : Prop :=
  ∃ c : k, x.1.valuation (h - algebraMap k F c) < 1 ∧ y.1.valuation (h - algebraMap k F c) < 1

def CommonValueSubalgebra (x y : HPlace k F) : Subalgebra k F where
  carrier := {h | HasCommonValue x y h}
  mul_mem' := by
    rintro a b ⟨c1, h1x, h1y⟩ ⟨c2, h2x, h2y⟩
    exact ⟨c1 * c2, valuation_mul_sub_const_mul_lt_one x h1x h2x, valuation_mul_sub_const_mul_lt_one y h1y h2y⟩
  add_mem' := by
    rintro a b ⟨c1, h1x, h1y⟩ ⟨c2, h2x, h2y⟩
    exact ⟨c1 + c2, valuation_add_sub_const_add_lt_one x h1x h2x, valuation_add_sub_const_add_lt_one y h1y h2y⟩
  algebraMap_mem' := fun c => ⟨c, by simp, by simp⟩

theorem mem_commonValueSubalgebra_iff (x y : HPlace k F) (h : F) : h ∈ CommonValueSubalgebra x y ↔ HasCommonValue x y h :=
  Iff.rfl

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_div_sub_const_div_lt_one (x : HPlace k F) {r s : F} {cr cs : k} (hcs : cs ≠ 0)
    (hr : x.1.valuation (r - algebraMap k F cr) < 1)
    (hs : x.1.valuation (s - algebraMap k F cs) < 1) :
    x.1.valuation (r / s - algebraMap k F (cr / cs)) < 1 := by
  have hcv : x.1.valuation (algebraMap k F cs) = 1 := valuation_const_eq_one_at_place x hcs
  have e1 : s = algebraMap k F cs + (s - algebraMap k F cs) := by ring
  have hsv : x.1.valuation s = 1 := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [hcv]; exact hs), hcv]
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, map_zero] at hsv; exact zero_ne_one hsv
  have hq : algebraMap k F (cr / cs) * algebraMap k F cs = algebraMap k F cr := by
    rw [← map_mul, div_mul_cancel₀ cr hcs]
  have e : r / s - algebraMap k F (cr / cs) =
      ((r - algebraMap k F cr) - algebraMap k F (cr / cs) * (s - algebraMap k F cs)) / s := by
    rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0, ← hq]; ring
  rw [e, map_div₀, hsv, div_one, sub_eq_add_neg]
  refine place_valuation_add_lt_one x hr ?_
  rw [Valuation.map_neg, mul_comm]
  exact place_valuation_mul_lt_one x hs (valuation_const_le_one_at_place x _)

theorem finite_places_valuation_lt_one₄ (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) : {x : HPlace k F | x.1.valuation f < 1}.Finite := by
  apply (D.support.finite_toSet).subset
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hu x
  rw [hD x t ht, h0, zpow_zero] at hx
  exact lt_irrefl _ hx

end G
end PadicSections
