import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Statements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.Kronecker

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open Polynomial Matrix

theorem ofMultisetUnits_zero_eq_zero {F : Type} [Field F] : ofMultisetUnits (0 : Multiset F) = 0 := by
  simp [ofMultisetUnits]

theorem ofMultisetUnits_add_eq_add {F : Type} [Field F] (s t : Multiset F) :
    ofMultisetUnits (s + t) = ofMultisetUnits s + ofMultisetUnits t := by
  simp [ofMultisetUnits, Multiset.map_add, Multiset.sum_add]

theorem ofMultisetUnits_cons₂ {F : Type} [Field F] (a : F) (s : Multiset F) :
    ofMultisetUnits (a ::ₘ s) = ofMultisetUnits {a} + ofMultisetUnits s := by
  rw [← Multiset.singleton_add, ofMultisetUnits_add_eq_add]

theorem ofMultisetUnits_singleton_mul {F : Type} [Field F] (a b : F) :
    ofMultisetUnits {a * b} = ofMultisetUnits {a} * ofMultisetUnits {b} := by
  simp only [ofMultisetUnits, Multiset.map_singleton, Multiset.sum_singleton]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← map_mul]
      congr 1
      ext
      simp

theorem ofMultisetUnits_map_mul {F : Type} [Field F] (a : F) (t : Multiset F) :
    ofMultisetUnits (t.map (a * ·)) = ofMultisetUnits {a} * ofMultisetUnits t := by
  induction t using Multiset.induction_on with
  | empty => simp [ofMultisetUnits_zero_eq_zero]
  | cons b t ih =>
    rw [Multiset.map_cons, ofMultisetUnits_cons₂, ih, ofMultisetUnits_cons₂ (s := t), ofMultisetUnits_singleton_mul,
      mul_add]

theorem ofMultisetUnits_bind_mul {F : Type} [Field F] (s t : Multiset F) :
    ofMultisetUnits (s.bind fun a => t.map (a * ·)) = ofMultisetUnits s * ofMultisetUnits t := by
  induction s using Multiset.induction_on with
  | empty => simp [ofMultisetUnits_zero_eq_zero]
  | cons a s ih =>
    rw [Multiset.cons_bind, ofMultisetUnits_add_eq_add, ih, ofMultisetUnits_map_mul, ofMultisetUnits_cons₂ (s := s),
      add_mul]

theorem r1_holds : R1 := by
  intro F _ _ m n _ _ _ _ A B
  constructor
  · unfold matrixEigenvalues
    rw [charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul ((charpoly_monic A).mul (charpoly_monic B)).ne_zero,
      ofMultisetUnits_add_eq_add]
  · unfold matrixEigenvalues
    rw [charpoly_kronecker_eq_prod_roots, roots_multiset_prod_X_sub_C, ofMultisetUnits_bind_mul]

end VirtualEigenvalueFunctions₂
end G
end PadicSections
