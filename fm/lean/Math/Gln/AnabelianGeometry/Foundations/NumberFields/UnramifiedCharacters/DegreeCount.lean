import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.InertPlace

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def PlaceDegreeCount : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)] (S : Finset AlgebraicClosurePlace), TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOrbitRepresentativeSet W S →
  #(RealPlacesOf S) = Module.finrank ℚ (RealQuadraticModularity.Fx W) ∧ ∑ w ∈ PS S, dg W w = Module.finrank ℚ (RealQuadraticModularity.Fx W)

def DegreeCountReduction : Prop := UnramifiedTowerFamily.Q1 → PlaceDegreeCount

end CharactersAndValuations
end G
end PadicSections
