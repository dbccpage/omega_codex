import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.IndicatorElement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem eq_of_le_of_comap_eq₂ {L M : Type} [Field L] [Field M] [Algebra L M]
    [FiniteDimensional L M] (v : ValuationSubring L) (w w' : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = v) (hw' : w'.comap (algebraMap L M) = v) (hle : w ≤ w') :
    w = w' := by
  refine le_antisymm hle ?_
  intro x hx
  by_contra hxw
  have hx0 : x ≠ 0 := by rintro rfl; exact hxw w.zero_mem
  obtain ⟨u, -, h2, h3⟩ := key_exists_indicator_element v x hx0 (Algebra.IsAlgebraic.isAlgebraic x)
  have a1 : w'.valuation (u - 1) < 1 := h2 w' hw' hx
  have a2 : w.valuation (u - 1) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff] at a1 ⊢
    exact (ValuationSubring.nonunits_le_nonunits.2 hle) a1
  have a3 : w.valuation u < 1 := h3 w hw hxw
  have a4 : w.valuation (u - (u - 1)) < 1 := by
    rw [sub_eq_add_neg]
    exact valuation_add_lt_one_of_lt_one w a3 (by rw [Valuation.map_neg]; exact a2)
  rw [sub_sub_cancel, map_one] at a4
  exact lt_irrefl _ a4

theorem exists_separating_element_of_places_above {L M : Type} [Field L] [Field M] [Algebra L M]
    [FiniteDimensional L M] (v : ValuationSubring L) (w w' : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = v) (hw' : w'.comap (algebraMap L M) = v) :
    ∃ b : M, (∀ w'' : ValuationSubring M, w''.comap (algebraMap L M) = v → b ∈ w'') ∧
      w.valuation (b - 1) < 1 ∧ (w ≠ w' → w'.valuation b < 1) := by
  by_cases hne : w = w'
  · refine ⟨1, fun w'' _ => w''.one_mem, by simp, fun h => absurd hne h⟩
  have hnle : ¬ w ≤ w' := fun h => hne (eq_of_le_of_comap_eq₂ v w w' hw hw' h)
  obtain ⟨x, hx, hxw'⟩ := SetLike.not_le_iff_exists.1 hnle
  have hx0 : x ≠ 0 := by rintro rfl; exact hxw' w'.zero_mem
  obtain ⟨u, h1, h2, h3⟩ := key_exists_indicator_element v x hx0 (Algebra.IsAlgebraic.isAlgebraic x)
  exact ⟨u, h1, h2 w hw hx, fun _ => h3 w' hw' hxw'⟩

end KummerReductionSourceData
end G
end PadicSections
