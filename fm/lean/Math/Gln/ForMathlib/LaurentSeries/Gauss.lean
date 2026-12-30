import Gln.ForMathlib.LaurentSeries.Basic
import Gln.ForMathlib.Valuation.LocalAt
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open scoped LaurentSeries

namespace LaurentSeries

variable {F : Type*} [Field F] {W : ValuationSubring F} {f g : F⸨X⸩}

theorem isGreatest_valuation_coeff_iff {a : W.ValueGroup} :
    IsGreatest (.range fun n ↦ W.valuation (f.coeff n)) a ↔ ∃ c f₀, W.valuation c = a ∧
      f = c • mapRingHom W.subtype f₀ ∧ mapRingHom (IsLocalRing.residue W) f₀ ≠ 0 := by
  constructor
  ·
    rintro ⟨⟨k, rfl⟩, largest⟩
    simp only [mem_upperBounds, Set.forall_mem_range] at largest
    obtain zero | ne := eq_or_ne (f.coeff k) 0
    · have f_eq : f = 0 := by simpa [zero, HahnSeries.ext_iff, funext_iff] using largest
      exact ⟨0, 1, by simp [f_eq]⟩
    have integral (n) : ((f.coeff k)⁻¹ • f).coeff n ∈ W := by
      simpa [← W.valuation_le_one_iff, inv_mul_le_one₀, zero_lt_iff, ne] using largest n
    obtain ⟨f₀, eq⟩ := exists_mapRingHom_subtype_eq integral
    have one : f₀.coeff k = 1 := Subtype.ext (by simpa [ne] using! congr(($eq).coeff k))
    exact ⟨f.coeff k, f₀, rfl, by simp [eq, ne],
      HahnSeries.ne_zero_of_coeff_ne_zero (g := k) (by simp [one])⟩
  ·
    rintro ⟨c, f₀, rfl, rfl, ne⟩
    obtain ⟨k, unit⟩ : ∃ k, IsUnit (f₀.coeff k) := by
      simpa [HahnSeries.ext_iff, funext_iff] using ne
    have le (n) : W.valuation c * W.valuation (f₀.coeff n) ≤ W.valuation c :=
      mul_le_of_le_one_right' (W.valuation_le_one _)
    exact ⟨⟨k, by simp [(W.valuation_eq_one_iff _).1 unit]⟩, by simpa [mem_upperBounds] using le⟩

theorem isGreatest_valuation_coeff_mul {a b : W.ValueGroup}
    (ha : IsGreatest (.range fun n ↦ W.valuation (f.coeff n)) a)
    (hb : IsGreatest (.range fun n ↦ W.valuation (g.coeff n)) b) :
    IsGreatest (.range fun n ↦ W.valuation ((f * g).coeff n)) (a * b) := by
  obtain ⟨c, f₀, rfl, rfl, f_ne⟩ := isGreatest_valuation_coeff_iff.1 ha
  obtain ⟨d, g₀, rfl, rfl, g_ne⟩ := isGreatest_valuation_coeff_iff.1 hb
  refine isGreatest_valuation_coeff_iff.2 ⟨c * d, f₀ * g₀, map_mul .., ?_, by simp [f_ne, g_ne]⟩
  simp only [smul_eq_algebraMap_mul, map_mul, mul_mul_mul_comm]

end LaurentSeries
