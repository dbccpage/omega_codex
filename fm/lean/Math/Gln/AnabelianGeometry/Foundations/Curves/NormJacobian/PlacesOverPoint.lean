import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.PolynomialValuation
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem eq_of_valuation_sub_algebraMap_lt_one₄ (Q : HPlace k F) {t : F} {a b : k}
    (ha : Q.1.valuation (t - algebraMap k F a) < 1) (hb : Q.1.valuation (t - algebraMap k F b) < 1) :
    a = b := by
  by_contra h
  have h1 := place_valuation_algebraMap_eq_one₆ Q (b - a) (sub_ne_zero.2 (Ne.symm h))
  have e : algebraMap k F (b - a) = (t - algebraMap k F a) - (t - algebraMap k F b) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)
  rw [h1] at this
  exact lt_irrefl _ this

theorem valuation_aeval_div_eq_pow_rootMultiplicity (Q : HPlace k F) {t : F} {a : k}
    (ha : Q.1.valuation (t - algebraMap k F a) < 1) (r s : k[X]) (hr : r ≠ 0) (hs : s ≠ 0) :
    Q.1.valuation (aeval t r / aeval t s) =
      Q.1.valuation (t - algebraMap k F a) ^ rootMultiplicity a r /
        Q.1.valuation (t - algebraMap k F a) ^ rootMultiplicity a s := by
  rw [map_div₀, valuation_aeval_eq_pow_rootMultiplicity Q t a ha r hr, valuation_aeval_eq_pow_rootMultiplicity Q t a ha s hs]

theorem valuation_sub_algebraMap_pos (Q : HPlace k F) {t : F} (ht : Transcendental k t) {a : k} :
    0 < Q.1.valuation (t - algebraMap k F a) := by
  apply zero_lt_iff.2
  rw [Ne, Valuation.zero_iff, sub_eq_zero]
  intro h
  apply ht
  rw [h]
  exact isAlgebraic_algebraMap a

theorem aeval_div_mem_iff_rootMultiplicity_le (Q : HPlace k F) {t : F} (ht : Transcendental k t) {a : k}
    (ha : Q.1.valuation (t - algebraMap k F a) < 1) (r s : k[X]) (hs : s ≠ 0) :
    aeval t r / aeval t s ∈ Q.1 ↔ (r = 0 ∨ rootMultiplicity a s ≤ rootMultiplicity a r) := by
  by_cases hr : r = 0
  · subst hr; simp
  have h0 := valuation_sub_algebraMap_pos Q ht (a := a)
  have hsv : 0 < Q.1.valuation (t - algebraMap k F a) ^ rootMultiplicity a s := pow_pos h0 _
  rw [← Q.1.valuation_le_one_iff, valuation_aeval_div_eq_pow_rootMultiplicity Q ha r s hr hs, div_le_iff₀ hsv, one_mul,
    pow_le_pow_iff_right_of_lt_one₀ h0 ha]
  simp [hr]

theorem valuation_le_valuation_sub_of_mem_adjoin (Q : HPlace k F) {t : F} (ht : Transcendental k t) {a : k}
    (ha : Q.1.valuation (t - algebraMap k F a) < 1) (y : F)
    (hy : y ∈ IntermediateField.adjoin k ({t} : Set F)) (hy1 : Q.1.valuation y < 1) :
    Q.1.valuation y ≤ Q.1.valuation (t - algebraMap k F a) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k y).1 hy
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hr : r = 0
  · subst hr; simp
  have h0 := valuation_sub_algebraMap_pos Q ht (a := a)
  have hsv : 0 < Q.1.valuation (t - algebraMap k F a) ^ rootMultiplicity a s := pow_pos h0 _
  rw [valuation_aeval_div_eq_pow_rootMultiplicity Q ha r s hr hs] at hy1 ⊢
  rw [div_lt_iff₀ hsv, one_mul, pow_lt_pow_iff_right_of_lt_one₀ h0 ha] at hy1
  rw [div_le_iff₀ hsv, ← pow_succ', pow_le_pow_iff_right_of_lt_one₀ h0 ha]
  omega

end G
end PadicSections
