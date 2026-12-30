import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.SeparatingTwoPlaces
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochSpan

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem place_valuation_algebraMap_eq_one₁₉ (V : B.HPlace ka K) {c : ka} (hc : c ≠ 0) :
    V.1.valuation (algebraMap ka K c) = 1 := by
  have h0 : algebraMap ka K c ≠ 0 := (map_ne_zero _).2 hc
  have hinv : (algebraMap ka K c)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
  exact valuation_eq_one_of_mem_of_inv_mem₂₀ V.1 _ h0 (V.2.1 c) hinv

theorem valuation_eq_one_of_valuation_sub_const_lt_one (V : B.HPlace ka K) {h : K} {c : ka} (hc : c ≠ 0)
    (hlt : V.1.valuation (h - algebraMap ka K c) < 1) : V.1.valuation h = 1 := by
  calc V.1.valuation h = V.1.valuation ((h - algebraMap ka K c) + algebraMap ka K c) := by
        rw [sub_add_cancel]
    _ = V.1.valuation (algebraMap ka K c) :=
        Valuation.map_add_eq_of_lt_right _ (by rw [place_valuation_algebraMap_eq_one₁₉ V hc]; exact hlt)
    _ = 1 := place_valuation_algebraMap_eq_one₁₉ V hc

theorem valuation_lt_one_of_isDivOf_of_one_le {V : B.HPlace ka K} {f : K} {E : B.HDiv ka K} (hu : ∃ t : K, B.IsUnif V t)
    (hE : B.IsDivOf ka K f E) (h1 : 1 ≤ E V) : V.1.valuation f < 1 := by
  obtain ⟨t, ht⟩ := hu
  rw [hE V t ht]
  calc V.1.valuation t ^ E V ≤ V.1.valuation t ^ (1 : ℤ) := (valuation_unif_zpow_le_iff₅ ht _ _).2 h1
    _ < 1 := by rw [zpow_one]; exact ht.1

theorem valuation_eq_one_of_divisor_apply_eq_zero {V : B.HPlace ka K} {f : K} {E : B.HDiv ka K} (hu : ∃ t : K, B.IsUnif V t)
    (hE : B.IsDivOf ka K f E) (h0 : E V = 0) : V.1.valuation f = 1 := by
  obtain ⟨t, ht⟩ := hu
  rw [hE V t ht, h0, zpow_zero]

def equalResidueFunctions (x z : B.HPlace ka K) : Submodule ka K where
  carrier := {h | ∃ c : ka, x.1.valuation (h - algebraMap ka K c) < 1 ∧
    z.1.valuation (h - algebraMap ka K c) < 1}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨c1, h1, h2⟩ ⟨c2, h3, h4⟩
    refine ⟨c1 + c2, ?_, ?_⟩
    · have e : a + b - algebraMap ka K (c1 + c2) =
          (a - algebraMap ka K c1) + (b - algebraMap ka K c2) := by rw [map_add]; ring
      rw [e]; exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h3)
    · have e : a + b - algebraMap ka K (c1 + c2) =
          (a - algebraMap ka K c1) + (b - algebraMap ka K c2) := by rw [map_add]; ring
      rw [e]; exact (Valuation.map_add _ _ _).trans_lt (max_lt h2 h4)
  smul_mem' := by
    rintro r a ⟨c, h1, h2⟩
    refine ⟨r * c, ?_, ?_⟩
    · have e : r • a - algebraMap ka K (r * c) = algebraMap ka K r * (a - algebraMap ka K c) := by
        rw [Algebra.smul_def, map_mul]; ring
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((x.1.valuation_le_one_iff _).2 (x.2.1 r))) h1
    · have e : r • a - algebraMap ka K (r * c) = algebraMap ka K r * (a - algebraMap ka K c) := by
        rw [Algebra.smul_def, map_mul]; ring
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((z.1.valuation_le_one_iff _).2 (z.2.1 r))) h2

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
