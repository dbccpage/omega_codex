import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem valuationRingExtendsFromTower_main : ValuationRingExtendsFromTower := by
  intro k L A _ _ _ _ _ l x _ _ W hW
  obtain ⟨O, hO⟩ := ptAvgVal_ext (F := twT k L A l (insert x (∅ : Set (HPlace k L)))) (E := A) W.1
  refine ⟨O, ?_, fun y₀ y _ => ?_⟩
  · rw [← hW, ← hO, ValuationSubring.comap_comap]
    rfl
  · rw [← hO]
    rfl

end G
end PadicSections
