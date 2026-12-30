import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_one_of_sub_one_lt {V : B.HPlace ka K} {y : K} (h : V.1.valuation (y - 1) < 1) :
    V.1.valuation y = 1 := by
  have := Valuation.map_one_add_of_lt V.1.valuation h
  simpa using this

theorem ne_zero_of_valuation_sub_one_lt_one {V : B.HPlace ka K} {y : K} (h : V.1.valuation (y - 1) < 1) : y ≠ 0 := by
  intro h0; have := valuation_eq_one_of_sub_one_lt h; rw [h0, map_zero] at this; exact zero_ne_one this

theorem valuation_mul_sub_one_lt_one₅ {V : B.HPlace ka K} {y z : K} (hy : V.1.valuation (y - 1) < 1)
    (hz : V.1.valuation (z - 1) < 1) : V.1.valuation (y * z - 1) < 1 := by
  have e : y * z - 1 = y * (z - 1) + (y - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ hy)
  rw [map_mul, valuation_eq_one_of_sub_one_lt hy, one_mul]; exact hz

theorem valuation_inv_sub_one_lt_one₂ {V : B.HPlace ka K} {y : K} (hy : V.1.valuation (y - 1) < 1) :
    V.1.valuation (y⁻¹ - 1) < 1 := by
  have h0 := ne_zero_of_valuation_sub_one_lt_one hy
  have e : y⁻¹ - 1 = -(y - 1) * y⁻¹ := by field_simp; ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, valuation_eq_one_of_sub_one_lt hy, inv_one, mul_one]; exact hy

theorem valuation_div_sub_one_lt_one₃ {V : B.HPlace ka K} {y z : K} (hy : V.1.valuation (y - 1) < 1)
    (hz : V.1.valuation (z - 1) < 1) : V.1.valuation (y / z - 1) < 1 := by
  rw [div_eq_mul_inv]; exact valuation_mul_sub_one_lt_one₅ hy (valuation_inv_sub_one_lt_one₂ hz)

theorem eq_zero_of_valuation_uniformizer_zpow_eq_one {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) {k : ℤ}
    (h : V.1.valuation t ^ k = 1) : k = 0 := by
  have h0 := B.Voc_unif_ne_zero V ht
  set g : (ValuationSubring.ValueGroup V.1)ˣ := Units.mk0 _ h0
  have hg : g < 1 := by
    show (g : ValuationSubring.ValueGroup V.1) < 1
    exact ht.1
  have hk : g ^ k = 1 := by
    ext; simpa [g] using h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · by_contra hne
    have hn : n ≠ 0 := fun h0 => hne (by simp [h0])
    have := (pow_lt_one_iff hn).mpr hg
    rw [zpow_natCast] at hk
    rw [hk] at this; exact lt_irrefl _ this
  · by_contra hne
    have hn : n ≠ 0 := fun h0 => hne (by simp [h0])
    have := Right.one_lt_inv_iff.mpr ((pow_lt_one_iff hn).mpr hg)
    rw [zpow_neg, zpow_natCast] at hk
    rw [hk] at this; exact lt_irrefl _ this

end FunctionFieldLFunctionRoots
end G
end PadicSections
