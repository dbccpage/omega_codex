import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.PlaceConjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.RestrictionSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.UniquePlaceTrace
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity

noncomputable section

namespace PadicSections.G

theorem galoisTransitiveOnValuationSubrings_holds : GenBCResConj.TransferStatement₂ := by
  intro M K _ _ _ hG W₁ W₂ h
  exact ValConjTrans.trans W₁ W₂ h

theorem genBCStepRes : GenBCGlue.StepRes :=
  GenBCResConj.genBCStepRes_of_parts GenBCOntoC.resOnto galoisTransitiveOnValuationSubrings_holds CompositumPlaceTrace.towerPlacesSameTraceOnCompositum_holds

end PadicSections.G
