import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.ActionAndCocycle
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionIsMinusOne

noncomputable section

open Polynomial

namespace PadicSections
namespace K

theorem liftsConjugationAction_holds : ActionThroughLifts := by
  intro p g L Om F E _ _ _ _ _ _ _ fL C _ s₀ h
  exact ⟨LiftConjugationCocycle.act (fun γ => γ.toRingEquiv) s₀ h, LiftConjugationCocycle.act_by _ s₀ h⟩

theorem liftsDifferByCocycle_holds : LiftFamiliesDifferByCocycle := by
  intro p g L Om F E _ _ _ _ _ _ _ fL C _ s₀ s α h₀ h hα
  exact ⟨LiftConjugationCocycle.liftCocycle₂ (fun γ => γ.toRingEquiv) s₀ s h₀ h, LiftConjugationCocycle.isSectionCocycle_of_lifts _ s₀ s h₀ h,
    LiftConjugationCocycle.isCocycle_of_two_lifts _ s₀ s h₀ h α hα⟩

theorem involutionActsAsNegOne_of (hSurj : EveryCharacterIsKummerCharacter) (hKer : KummerRootFixedIffPrincipal) (hDeg : HyperellipticPrincipalDegreeZero.{0})
    (hDiv : InvolutionNegatesDegreeZeroClasses.{0}) : InvolutionActsAsNegOne :=
  InvolutionNegOnCharacters.involutionActsAsNegOne_of_negates_classes hSurj hKer hDeg hDiv

end K
end PadicSections

end
