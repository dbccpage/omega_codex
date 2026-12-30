import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.ConstantGrowthStatements
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem ne_zero_of_isUnif₈ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (V : B.HPlace ka K)
    (t : K) (ht : B.IsUnif V t) : t ≠ 0 := by
  intro h0
  obtain ⟨-, h2⟩ := ht
  rw [h0] at h2
  obtain ⟨a, ha⟩ : ∃ a : K, a ∉ V.1 := by
    by_contra hc
    push Not at hc
    exact V.2.2 (eq_top_iff.2 fun a _ => hc a)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have hv : 1 < V.1.valuation a := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact ha
  have hlt : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
  have h3 := h2 a⁻¹ hlt
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at h3
  exact inv_ne_zero ha0 h3

theorem cFDUnifL_holds : ExistsUniformizer := by
  intro p _ ka K _ _ _ _ _ hK
  choose t ht using exists_isUnif_of_isFunField₃ hK
  exact ⟨fun V => Units.mk0 (t V) (ne_zero_of_isUnif₈ V (t V) (ht V)), fun V => by
    simpa using ht V⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
