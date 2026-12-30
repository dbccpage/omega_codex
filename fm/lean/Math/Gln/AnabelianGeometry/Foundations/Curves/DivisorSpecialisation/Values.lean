import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Z2b
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L]

theorem place_valuation_algebraMap_le_one₅ (R : HPlace K L) (a : K) : R.1.valuation (algebraMap K L a) ≤ 1 :=
  (R.1.valuation_le_one_iff _).2 (R.2.1 a)

theorem valuation_le_one_of_val₃ {R : HPlace K L} {f : L} {a : K} (h : Val R f a) : R.1.valuation f ≤ 1 := by
  have e : f = (f - algebraMap K L a) + algebraMap K L a := by ring
  rw [e]
  exact le_trans (R.1.valuation.map_add _ _) (max_le (le_of_lt h) (place_valuation_algebraMap_le_one₅ R a))

theorem val_at_place_unique₂ {R : HPlace K L} {f : L} {a b : K} (ha : Val R f a) (hb : Val R f b) : a = b := by
  by_contra hne
  have h1 : R.1.valuation (algebraMap K L (a - b)) = 1 := valuation_constant_eq_one₄ R (sub_ne_zero.2 hne)
  have e : algebraMap K L (a - b) = (f - algebraMap K L b) - (f - algebraMap K L a) := by rw [map_sub]; ring
  have h2 : R.1.valuation (algebraMap K L (a - b)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (R.1.valuation.map_sub _ _) (max_lt hb ha)
  rw [h1] at h2; exact lt_irrefl _ h2

theorem valuation_eq_one_of_val_ne_zero₃ {R : HPlace K L} {f : L} {a : K} (h : Val R f a) (ha : a ≠ 0) : R.1.valuation f = 1 := by
  have h1 : R.1.valuation (algebraMap K L a) = 1 := valuation_constant_eq_one₄ R ha
  have e : f = algebraMap K L a + (f - algebraMap K L a) := by ring
  have h3 : R.1.valuation (f - algebraMap K L a) < R.1.valuation (algebraMap K L a) := by rw [h1]; exact h
  rw [e, Valuation.map_add_eq_of_lt_left _ h3, h1]

theorem val_at_place_inv {R : HPlace K L} {f : L} {a : K} (h : Val R f a) (ha : a ≠ 0) : Val R f⁻¹ a⁻¹ := by
  have hf := valuation_eq_one_of_val_ne_zero₃ h ha
  have hf0 : f ≠ 0 := by intro e; rw [e, map_zero] at hf; exact zero_ne_one hf
  have h1 : R.1.valuation (algebraMap K L a) = 1 := valuation_constant_eq_one₄ R ha
  have ha' : algebraMap K L a ≠ 0 := by intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
  show R.1.valuation (f⁻¹ - algebraMap K L a⁻¹) < 1
  have e : f⁻¹ - algebraMap K L a⁻¹ = -(f - algebraMap K L a) * (f⁻¹ * (algebraMap K L a)⁻¹) := by
    rw [map_inv₀]; field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_mul, map_inv₀, map_inv₀, hf, h1]
  simp only [inv_one, mul_one]; exact h

theorem val_at_place_mul {R : HPlace K L} {x y : L} {a b : K} (hx : Val R x a) (hy : Val R y b) :
    Val R (x * y) (a * b) := by
  show R.1.valuation (x * y - algebraMap K L (a * b)) < 1
  have e : x * y - algebraMap K L (a * b) =
      (x - algebraMap K L a) * y + algebraMap K L a * (y - algebraMap K L b) := by rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (R.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le hx (valuation_le_one_of_val₃ hy)
  · rw [Valuation.map_mul]
    exact Right.mul_lt_one_of_le_of_lt (place_valuation_algebraMap_le_one₅ R a) hy

theorem val_at_place_add {R : HPlace K L} {x y : L} {a b : K} (hx : Val R x a) (hy : Val R y b) :
    Val R (x + y) (a + b) := by
  show R.1.valuation (x + y - algebraMap K L (a + b)) < 1
  have e : x + y - algebraMap K L (a + b) = (x - algebraMap K L a) + (y - algebraMap K L b) := by
    rw [map_add]; ring
  rw [e]; exact lt_of_le_of_lt (R.1.valuation.map_add _ _) (max_lt hx hy)

theorem val_at_place_algebraMap₂ {R : HPlace K L} (c : K) : Val R (algebraMap K L c) c := by
  show R.1.valuation (algebraMap K L c - algebraMap K L c) < 1
  rw [sub_self, map_zero]; exact zero_lt_one

end Z2b
end PadicSections.G.LocalCurveModels
