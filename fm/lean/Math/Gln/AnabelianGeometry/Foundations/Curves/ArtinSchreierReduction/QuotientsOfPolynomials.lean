import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.PolynomialIndependence

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def BivariateQuotientSubfield (K : Type) {Y : Type} [Field K] [Field Y] [Algebra K Y] (z y : Y) :
    Subfield Y where
  carrier := {a | ∃ P Q : Polynomial (Polynomial K), BivariateEval (algebraMap K Y) z y Q ≠ 0 ∧
    a = BivariateEval (algebraMap K Y) z y P / BivariateEval (algebraMap K Y) z y Q}
  mul_mem' := by
    rintro a b ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQ hQ']
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro a ⟨P, Q, hQ, rfl⟩
    by_cases hP : BivariateEval (algebraMap K Y) z y P = 0
    · refine ⟨0, 1, by simp, ?_⟩
      simp [hP]
    · exact ⟨Q, P, hP, by rw [inv_div]⟩

theorem exists_eq_bivariateEval_div {K Y : Type} [Field K] [Field Y] [Algebra K Y] {z y : Y}
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) (a : Y) :
    ∃ P Q : Polynomial (Polynomial K), BivariateEval (algebraMap K Y) z y Q ≠ 0 ∧
      a = BivariateEval (algebraMap K Y) z y P / BivariateEval (algebraMap K Y) z y Q := by
  let S : IntermediateField K Y := (BivariateQuotientSubfield K z y).toIntermediateField (fun c =>
    ⟨C (C c), 1, by simp, by rw [bivariateEval_CC, map_one, div_one]⟩)
  have hle : IntermediateField.adjoin K ({z, y} : Set Y) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨C X, 1, by simp, by rw [bivariateEval_C_X, map_one, div_one]⟩
    · exact ⟨X, 1, by simp, by rw [bivariateEval_X, map_one, div_one]⟩
  exact hle (hgen a)

end G
end PadicSections
