import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem autFiltrationLimit_holds : AutFiltrationLimit := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch H _ _ _ _ r r' LD h0 q0 J ctx hP
  obtain ⟨hne, hD, -, -, -, -, -, -⟩ := ctx
  obtain ⟨hsep, -, hGen, hCe, hSep, hAb2, -, hpro⟩ := hD
  have hAb : AbelianizationIndependence x := (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hAb2 hne hsep).1 hpro
  have key : ∀ de : D ≃ₜ* D, (∀ j, 2 ≤ j → ExistsConjugatorAtDepth x i0 j de) → ∃ g : D, ∀ y, de y = g * y * g⁻¹ :=
    filtrationIntersectionInner_holds D I x i0 hGen hCe hAb hSep hne
  refine ⟨fun h => ?_, fun t ht => ?_⟩
  · obtain ⟨g, hg⟩ := key (zA r r' h) (fun j hj => (hP j (by omega)).1 h)
    refine ⟨g, fun y => ?_⟩
    have := hg (r h y)
    simpa [zA] using this
  · exact key t.2.1 (fun j hj => (hP j (by omega)).2 t ht)

end AutFiltrationInduction
end G
end PadicSections
