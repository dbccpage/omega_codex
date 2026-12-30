import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.UnipotentMatrix
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.ResidueDegree

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem placesOverConjugate_holds : PlacesOverConjugate := by
  intro K _ w w' h
  exact InfinitelyManyPlacesLemmas.conj w w' h

theorem residueFieldCardOverPlace_holds : ResidueFieldCardOverPlace := by
  intro ka K _ _ _ _ hK x w hw
  obtain ⟨p, hp⟩ := CharP.exists ka
  have hpp : p.Prime := CharP.char_is_prime ka p
  rw [FunctionFieldLFunctionRoots.qw, ResidueCardinalityDegree.card_res_congr hw]
  exact FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hpp hK x

theorem unipotentInertiaLevel_of_tame (hT : TameInertiaRelation) : UnipotentInertiaLevel :=
  unipotentInertiaLevel_of placesOverConjugate_holds residueFieldCardOverPlace_holds hT unipotentOfConjPow_holds

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
