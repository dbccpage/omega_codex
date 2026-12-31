import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.LocalPartsSum
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem uniformizer_ne_zero_of_isUnif (y : B.HPlace k L) (u : L) (hu : B.IsUnif y u) : u ≠ 0 := by
  rintro rfl
  have hne : y.1 ≠ ⊤ := y.2.2
  obtain ⟨a, ha⟩ : ∃ a : L, a ∉ y.1 := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.2 fun a _ => h a)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ y.1.zero_mem)
  have hv : 1 < y.1.valuation a := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact ha
  have hvi : y.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
  have := hu.2 _ hvi
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact inv_ne_zero ha0 this

theorem place_valuation_const_eq_one₉ (y : B.HPlace k L) (c : k) (hc : c ≠ 0) :
    y.1.valuation (algebraMap k L c) = 1 := by
  have h1 : y.1.valuation (algebraMap k L c) ≤ 1 := (y.1.valuation_le_one_iff _).2 (y.2.1 c)
  have h2 : y.1.valuation (algebraMap k L c⁻¹) ≤ 1 := (y.1.valuation_le_one_iff _).2 (y.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have hne : y.1.valuation (algebraMap k L c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 (by simpa using (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)

theorem exists_weilDifferential_single_mul_eq_zero {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (y : B.HPlace k L) (f : L) : ∃ N : ℕ, ∀ e : L,
    (∀ u, B.IsUnif y u → y.1.valuation e ≤ y.1.valuation u ^ N) → om (Pi.single y (f * e)) = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun e _ => by simp [hf]⟩
  obtain ⟨D, hD⟩ := hW.2.2.2.1 f hf
  refine ⟨(-(K0 y) - D y).toNat, fun e he => single_kill hW y _ fun u hu => ?_⟩
  have hu0 : 0 < y.1.valuation u := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact uniformizer_ne_zero_of_isUnif y u hu
  have hu1 : y.1.valuation u ≤ 1 := hu.1.le
  rw [map_mul, hD y u hu]
  calc y.1.valuation u ^ D y * y.1.valuation e
      ≤ y.1.valuation u ^ D y * y.1.valuation u ^ ((-(K0 y) - D y).toNat : ℤ) := by
        gcongr
        rw [zpow_natCast]; exact he u hu
    _ = y.1.valuation u ^ (D y + ((-(K0 y) - D y).toNat : ℤ)) := by
        rw [zpow_add₀ hu0.ne']
    _ ≤ y.1.valuation u ^ (-(K0 y)) := by
        apply zpow_le_zpow_right_of_le_one₀ hu0 hu1
        have := Int.self_le_toNat (-(K0 y) - D y)
        omega

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
