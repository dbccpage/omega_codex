import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem valueAtPlace₂_uniq (V : HPlace k F) {g : F} {a b : k} (ha : V.1.valuation (g - algebraMap k F a) < 1)
    (hb : V.1.valuation (g - algebraMap k F b) < 1) : a = b := by
  by_contra hab
  have h1 : V.1.valuation (algebraMap k F (b - a)) = 1 := PadicSections.V.CPDeg1_vconst V (sub_ne_zero.2 (Ne.symm hab))
  have h2 : algebraMap k F (b - a) = (g - algebraMap k F a) - (g - algebraMap k F b) := by
    rw [map_sub]; ring
  rw [h2] at h1
  have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)
  rw [h1] at this
  exact lt_irrefl _ this

theorem valueAtPlace₂_mulAux (V : HPlace k F) {a b : F} {x y : k} (ha : a ∈ V.1) (hb : b ∈ V.1)
    (h1 : V.1.valuation (a - algebraMap k F x) < 1) (h2 : V.1.valuation (b - algebraMap k F y) < 1) :
    V.1.valuation (a * b - algebraMap k F (x * y)) < 1 := by
  have e : a * b - algebraMap k F (x * y) =
      a * (b - algebraMap k F y) + (a - algebraMap k F x) * algebraMap k F y := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 ha))
      (by simpa using h2)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (V.2.1 y))) h1

open Classical in
def ValueAtPlace₂ (hF : IsFunField k F) (V : HPlace k F) (g : F) : k :=
  if h : g ∈ V.1 then (PadicSections.V.CPDeg1_value hF V h).choose else 0

theorem valueAtPlace₂_spec (hF : IsFunField k F) (V : HPlace k F) {g : F} (hg : g ∈ V.1) :
    V.1.valuation (g - algebraMap k F (ValueAtPlace₂ hF V g)) < 1 := by
  unfold ValueAtPlace₂; rw [dif_pos hg]; exact (PadicSections.V.CPDeg1_value hF V hg).choose_spec

theorem valueAtPlace₂_eq (hF : IsFunField k F) (V : HPlace k F) {g : F} {a : k}
    (h : V.1.valuation (g - algebraMap k F a) < 1) : ValueAtPlace₂ hF V g = a := by
  have hg : g ∈ V.1 := by
    have : g = (g - algebraMap k F a) + algebraMap k F a := by ring
    rw [this]
    exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h.le) (V.2.1 a)
  exact valueAtPlace₂_uniq V (valueAtPlace₂_spec hF V hg) h

def ValueAtPlaceAlgHom (hF : IsFunField k F) (V : HPlace k F) (A : Subalgebra k F) (hA : ∀ a ∈ A, a ∈ V.1) :
    A →ₐ[k] k where
  toFun a := ValueAtPlace₂ hF V a
  map_one' := valueAtPlace₂_eq hF V (by simp)
  map_mul' a b := by
    apply valueAtPlace₂_eq hF V
    have h := valueAtPlace₂_mulAux V (hA a a.2) (hA b b.2) (valueAtPlace₂_spec hF V (hA a a.2))
      (valueAtPlace₂_spec hF V (hA b b.2))
    simpa [map_mul] using h
  map_zero' := valueAtPlace₂_eq hF V (by simp)
  map_add' a b := by
    apply valueAtPlace₂_eq hF V
    have h := lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (valueAtPlace₂_spec hF V (hA a a.2)) (valueAtPlace₂_spec hF V (hA b b.2)))
    have e : ((a + b : A) : F) - algebraMap k F (ValueAtPlace₂ hF V a + ValueAtPlace₂ hF V b) =
        ((a : F) - algebraMap k F (ValueAtPlace₂ hF V a)) + ((b : F) - algebraMap k F (ValueAtPlace₂ hF V b)) := by
      push_cast; ring
    rw [e]; exact h
  commutes' c := valueAtPlace₂_eq hF V (by simp)

end G
end PadicSections

end
