import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.DegreeCount

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def UniformSubgroupFamilyExistsVariant : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace), TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOrbitRepresentativeSet W S → ∃ C, ∀ n,
  ∃ (W' : Subgroup (HE.GK ℚ)) (S' : Finset AlgebraicClosurePlace) (w₀ : AlgebraicClosurePlace)
    (A : HHp W' S' w₀ →ₗ[Z2] Matrix (RealPlacesOf S') (RealPlacesOf S') Z2) (p : RealPlacesOf S' → ℕ),
    RealQuadraticModularity.RealQuadraticChain W W' ∧ IsOrbitRepresentativeSet W' S' ∧ (∀ v ∈ S, v.Fn → ∀ v', SO W v v' → SO W' v v') ∧
    (∀ v : AlgebraicClosurePlace, v.Fn → (v ∈ S' ↔ v ∈ S)) ∧ BB W' S' ≤ BB W S ∧ w₀ ∈ PS S' ∧
    CharacterMatrixMapProperty W' S' w₀ C A ∧ (∀ μ, μ ≠ 0 → n ≤ o (BaseChangedMatrix A μ)) ∧ (∀ i, n ≤ #{j | p j = p i}) ∧
    ∀ z ∈ VanishingClassPairs W' S' w₀, ∃ f : ℕ → Z2, sg W' S' z.1 = f ∘ p

def FixedFieldPrimesAndOrbits : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  (∀ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ → (RealQuadraticModularity.pu W u).IsMaximal ∧ ∃ g ∈ W, RealQuadraticModularity.IsFrobeniusAtValuationSubring W g u) ∧
  (∀ 𝔮 : Ideal (NumberField.RingOfIntegers (RealQuadraticModularity.Fx W)), 𝔮.IsMaximal → ∃ u, u ≠ ⊤ ∧ RealQuadraticModularity.pu W u = 𝔮) ∧
  ∀ u u' : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ → u' ≠ ⊤ →
    (RealQuadraticModularity.pu W u = RealQuadraticModularity.pu W u' ↔ ∃ g ∈ W, HE.act g u = u')

def PrimesAndOrbitsFirstReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → K0 → O0 → EnlargedPlaceSetProperty → Up → AuxiliaryQuadraticStepExists → UniformSubgroupFamilyExistsVariant

def PrimesAndOrbitsFinalReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → K0 → MatrixPencilUniformBound → MarkedProTwoPresentation.MarkingAndUniversalMatrices → UniformSubgroupFamilyExistsVariant → ReindexedMatrixBound → Tm → FreeProTwoPresentations → PlaceDegreeCount → FixedFieldPrimesAndOrbits → RealQuadraticModularity.LA

end CharactersAndValuations
end G
end PadicSections
