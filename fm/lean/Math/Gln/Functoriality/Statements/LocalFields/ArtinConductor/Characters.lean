import Gln.Functoriality.Statements.LocalFields.ArtinConductor.CharacterInductionStep
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor

theorem chrOf : ChrOf := fun hE hR hQ hA x N χ hL hc hF =>
  let ⟨M, hM, ho⟩ := ConductorKernelDependence.CharacterConductorInduction.exists_ord hL hF
  ConductorKernelDependence.CharacterConductorInduction.artin_eq_conductor_of_powEqOneOnUnits hE hR hQ hA M hM x N χ hL hc hF ho

end WeilDeligneDictionary.EpsilonArtinConductor
