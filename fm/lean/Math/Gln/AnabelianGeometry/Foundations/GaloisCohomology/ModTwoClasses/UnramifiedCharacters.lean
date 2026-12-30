import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.GysinSequence
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.LocalConditions
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.KummerCharacter

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoCohomologyClasses

open Classical Module Submodule Finset NumberField
open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup AlgebraicClosurePlace SO D InertiaSet₂ IsOrbitRepresentativeSet PS RealPlacesOf dg FixedFieldPrimesAndOrbits H1 OffOrbits CharacterKernelSubgroup₃ rs rs1 iv N3)

def CharactersUnramifiedOffOrbits : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ (S : Finset AlgebraicClosurePlace) (χ : W → Z2), χ ∈ H1 W S ↔
    χ ∈ ModTwoCharacters W ∧ ∀ v, OffOrbits W S v → v.Fn → ∀ g ∈ InertiaSet₂ W v, χ g.1 = 0

def IsTransversalMeetingOrbits (W : Subgroup (HE.GK ℚ)) (S S' : Finset AlgebraicClosurePlace) : Prop := IsOrbitRepresentativeSet W S' ∧ ∀ v ∈ S, ¬ OffOrbits W S' v

def GlobalCharacterCount : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  (∀ χ ∈ ModTwoCharacters W, ∃ S, χ ∈ H1 W S) ∧ ∃ S₁ : Finset AlgebraicClosurePlace, ∀ S, IsTransversalMeetingOrbits W S₁ S →
    Finite (H1 W S) ∧ 2 * finrank Z2 (H1 W S) = ∑ v ∈ S, finrank Z2 (ModTwoCharacters (D W v))

def P2 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ a ∈ ModTwoCharacters W, a ≠ 0 → ∀ S, IsOrbitRepresentativeSet W S → ∃ S', IsOrbitRepresentativeSet (CharacterKernelSubgroup₃ W a) S' ∧ (∀ v, OffOrbits W S v ↔ OffOrbits (CharacterKernelSubgroup₃ W a) S' v) ∧
    ∑ v ∈ S', finrank Z2 (ModTwoCharacters (D (CharacterKernelSubgroup₃ W a) v)) + 2 * #{v ∈ S | rs1 W v a ≠ 0} =
      2 * ∑ v ∈ S, finrank Z2 (ModTwoCharacters (D W v))

def CorestrictionImageRelation : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ a ∈ ModTwoCharacters W, a ≠ 0 → ∃ S₂ : Finset AlgebraicClosurePlace, ∀ S, IsTransversalMeetingOrbits W S₂ S → a ∈ H1 W S ∧
    ∃ C ≤ H1 W S, (∀ b ∈ C, IsLocallyConstantCoboundary₂ W (cup b a)) ∧
      finrank Z2 C + #{v ∈ S | rs1 W v a ≠ 0} = finrank Z2 (H1 W S) + 1

def LocalDualityAtEveryPlace : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ v : AlgebraicClosurePlace, LocalDualityDegreeTwo (D W v) ∧ Finite (ModTwoCharacters (D W v)) ∧
    ∀ κ, v.Fn → IsLocallyConstantTwoCocycle (D W v) κ →
      (∀ g g' h h', g⁻¹ * g' ∈ InertiaSet₂ W v → h⁻¹ * h' ∈ InertiaSet₂ W v → κ g h = κ g' h') → iv W v κ = 0

def HasseGlobalDualityApproximation : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  (∀ a ∈ ModTwoCharacters W, ∀ b ∈ ModTwoCharacters W, (∀ v, iv W v (rs W v (cup b a)) = 0) → IsLocallyConstantCoboundary₂ W (cup b a)) ∧
  ∀ S, IsOrbitRepresentativeSet W S →
    (Finite (H1 W S) ∧
      ∀ α : (v : S) → (D W v.1 → Z2), (∀ v, α v ∈ ModTwoCharacters (D W v.1)) →
        ((∀ χ ∈ H1 W S, ∑ v : S, iv W v.1 (cup (α v) (rs1 W v.1 χ)) = 0) ↔
          ∃ χ ∈ H1 W S, ∀ v : S, α v = rs1 W v.1 χ)) ∧
    ∀ α : (v : S) → (D W v.1 → Z2), (∀ v, α v ∈ ModTwoCharacters (D W v.1)) →
      ∃ χ ∈ ModTwoCharacters W, ∀ v : S, α v = rs1 W v.1 χ

def HassePrincipleDegreeTwo : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ κ, IsLocallyConstantTwoCocycle W κ → (∀ v, iv W v (rs W v κ) = 0) → IsLocallyConstantCoboundary₂ W κ

def GcOf : Prop := FixedFieldPrimesAndOrbits → KummerTheoryClosedSubgroup → SqrtUnramifiedIffEvenOrder → SelmerCardLargePrimeSet → CharactersUnramifiedOffOrbits → DecompositionGroupProperties → LocalCharacterDimension → Lo → GlobalCharacterCount

def ModTwoClassFirstImplication : Prop := ComplexConjugationCentralizer → DecompositionGroupProperties → LocalCharacterDimension → Lo → P2

def CoOf : Prop := GysinSequenceIndexTwo → CharactersUnramifiedOffOrbits → DecompositionGroupProperties → GlobalCharacterCount → P2 → CorestrictionImageRelation

def LocalDualityReduction : Prop := Lo → U0 → LocalCharacterDimension → UnramifiedCharactersLine → DecompositionGroupProperties → LocalDualityAtEveryPlace

def GlOf : Prop := HermiteFrobeniusOpenSubgroup → FixedFieldPrimesAndOrbits → GlobalDualityLinearAlgebra → GysinSequenceIndexTwo → CharactersUnramifiedOffOrbits → DecompositionGroupProperties → LocalCharacterDimension → UnramifiedCharactersLine → LocalDualityAtEveryPlace → GlobalCharacterCount → CorestrictionImageRelation → HasseGlobalDualityApproximation

def HassePrincipleDegreeTwoOfParts : Prop := GysinSequenceIndexTwo → OddRestrictionAndTwoTowerVanishing → HasseGlobalDualityApproximation → HassePrincipleDegreeTwo

def ModTwoClassSecondImplication : Prop := GysinSequenceIndexTwo → CharactersUnramifiedOffOrbits → DecompositionGroupProperties → Lo → LocalCharacterDimension → UnramifiedCharactersLine → LocalDualityAtEveryPlace → GlobalCharacterCount → HasseGlobalDualityApproximation → HassePrincipleDegreeTwo → N3

end ModTwoCohomologyClasses
end G
end PadicSections
