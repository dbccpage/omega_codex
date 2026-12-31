import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem vEvVal_const (w : HPlace k F) {c : k} (hc : w.1.valuation (algebraMap k F c) < 1) :
    c = 0 := by
  by_contra h
  have h1 : w.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (w.1.valuation_le_one_iff _).2 (w.2.1 _)
  have h2 : w.1.valuation (algebraMap k F c) * w.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h, map_one, map_one]
  have h3 : w.1.valuation (algebraMap k F c) * w.1.valuation (algebraMap k F c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) hc
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem vEvVal_uniq (w : HPlace k F) {f : F} {a b : k}
    (ha : w.1.valuation (f - algebraMap k F a) < 1) (hb : w.1.valuation (f - algebraMap k F b) < 1) :
    a = b := by
  have : w.1.valuation (algebraMap k F (a - b)) < 1 := by
    rw [map_sub, show algebraMap k F a - algebraMap k F b =
      (f - algebraMap k F b) - (f - algebraMap k F a) by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ha)
  exact sub_eq_zero.1 (vEvVal_const w this)

def VEvValEx (w : HPlace k F) : Prop :=
  ∀ f : F, w.1.valuation f ≤ 1 → ∃ a : k, w.1.valuation (f - algebraMap k F a) < 1

def vEvValF (w : HPlace k F) (hres : VEvValEx w) (f : ↥w.1) : k :=
  Classical.choose (hres f (w.1.valuation_le_one f))

theorem vEvValF_spec (w : HPlace k F) (hres : VEvValEx w) (f : ↥w.1) :
    w.1.valuation ((f : F) - algebraMap k F (vEvValF w hres f)) < 1 :=
  Classical.choose_spec (hres f (w.1.valuation_le_one f))

def vEvVal (w : HPlace k F) (hres : VEvValEx w) : ↥w.1 →+* k where
  toFun := vEvValF w hres
  map_one' := vEvVal_uniq w (vEvValF_spec w hres 1) (by simp)
  map_mul' f g := by
    have hf := vEvValF_spec w hres f
    have hg := vEvValF_spec w hres g
    refine vEvVal_uniq w (vEvValF_spec w hres (f * g)) ?_
    have he : ((f * g : ↥w.1) : F) - algebraMap k F (vEvValF w hres f * vEvValF w hres g) =
        (f : F) * ((g : F) - algebraMap k F (vEvValF w hres g)) +
          algebraMap k F (vEvValF w hres g) * ((f : F) - algebraMap k F (vEvValF w hres f)) := by
      show (f : F) * (g : F) - _ = _
      rw [map_mul]; ring
    rw [he]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (w.1.valuation_le_one f)) hg
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.1.valuation_le_one_iff _).2 (w.2.1 _))) hf
  map_zero' := vEvVal_uniq w (vEvValF_spec w hres 0) (by simp)
  map_add' f g := by
    have hf := vEvValF_spec w hres f
    have hg := vEvValF_spec w hres g
    refine vEvVal_uniq w (vEvValF_spec w hres (f + g)) ?_
    rw [show ((f + g : ↥w.1) : F) - algebraMap k F (vEvValF w hres f + vEvValF w hres g) =
        ((f : F) - algebraMap k F (vEvValF w hres f)) +
        ((g : F) - algebraMap k F (vEvValF w hres g)) by
      show (f : F) + (g : F) - _ = _
      rw [map_add]; ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hf hg)

theorem vEvVal_spec (w : HPlace k F) (hres : VEvValEx w) (f : ↥w.1) :
    w.1.valuation ((f : F) - algebraMap k F (vEvVal w hres f)) < 1 :=
  vEvValF_spec w hres f

theorem vEvVal_eq (w : HPlace k F) (hres : VEvValEx w) (f : ↥w.1) {a : k}
    (ha : w.1.valuation ((f : F) - algebraMap k F a) < 1) : vEvVal w hres f = a :=
  vEvVal_uniq w (vEvVal_spec w hres f) ha

theorem vEvVal_alg (w : HPlace k F) (hres : VEvValEx w) (c : k) :
    vEvVal w hres ⟨algebraMap k F c, w.2.1 c⟩ = c :=
  vEvVal_eq w hres _ (by simp)

end G
end PadicSections

end
