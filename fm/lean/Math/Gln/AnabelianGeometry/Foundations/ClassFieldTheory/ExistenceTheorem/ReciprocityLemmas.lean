import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.TameReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_one_of_sub_one_lt_one₄ (x : B.HPlace ka K) {a : K} (ha : x.1.valuation (a - 1) < 1) :
    x.1.valuation a = 1 := by
  have h := Valuation.map_add_eq_of_lt_left x.1.valuation (x := 1) (y := a - 1)
    (by rw [map_one]; exact ha)
  simpa using h

theorem eq_zero_of_valuation_unif_zpow_eq_one₂ (x : B.HPlace ka K) {t : K} (ht : B.IsUnif x t) {k : ℤ}
    (h : x.1.valuation t ^ k = 1) : k = 0 :=
  (zpow_eq_one_iff_right₀ zero_le (ne_of_lt ht.1)).1 h

theorem divisor_apply_eq_zero_of_sub_one_lt_one {x : B.HPlace ka K} {a : K} {D : B.HDiv ka K} (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (hD : B.IsDivOf ka K a D)
    (ha : x.1.valuation (a - 1) < 1) : D x = 0 := by
  have h := hD x _ (hpi x)
  rw [valuation_eq_one_of_sub_one_lt_one₄ x ha] at h
  exact eq_zero_of_valuation_unif_zpow_eq_one₂ x (hpi x) h.symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
