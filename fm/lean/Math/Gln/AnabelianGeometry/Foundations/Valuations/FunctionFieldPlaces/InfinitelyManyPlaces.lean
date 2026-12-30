import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ConstantsInValuationRing
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.InfinitelyManyPlaces

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem infPl_holds : InfinitelyManyPlacesOfFunField := by
  intro ka K _ _ _ _ hK
  have h := infinitelyManyPlaces_holds ka K hK
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  apply h
  refine (Set.finite_range (fun x : B.HPlace ka K => x.1)).subset ?_
  intro s hs
  exact ⟨⟨s, fun c => constantsMemValuationRing_holds ka K s c, hs⟩, rfl⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
