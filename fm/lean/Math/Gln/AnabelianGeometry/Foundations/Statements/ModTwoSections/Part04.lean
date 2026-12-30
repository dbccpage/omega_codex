import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ModTwoSections.Part02
import Gln.AnabelianGeometry.Foundations.Statements.ModTwoSections.TwoLetterWords
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.CuspGenerators
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.FinitelyManySections
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.DescentToRationals
import Gln.AnabelianGeometry.Foundations.Statements.Sections.PointedIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

open UnramifiedTowerFamily TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def CentralizesProjectionKernel {K : Type} [Field K] (e : TripodPairGroup K 2) : Prop := ∀ f ∈ (Tpi K 2).ker, e * f = f * e

def T0 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ f ∈ (Tpi K 2).ker, CentralizesProjectionKernel f ∨ f ^ 2 = 1 → f = 1) ∧
    ∀ (i : HE.GK K) (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → u.valuation (2 : HE.Cl K) = 1 →
      HE.InertAt i u → ∃ e, Tpi K 2 e = i ∧ CentralizesProjectionKernel e

def T1 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ (x : Bool → (Tpi K 2).ker) (S : ℕ → Subgroup (Tpi K 2).ker) (σ : ℕ → (Tpi K 2).ker → A), IsSymbolFiltration x S σ ∧
    ∀ (e : TripodPairGroup K 2) (u : Bool → Z2), (∀ i : HE.Cl K, i ^ 2 = -1 → Tpi K 2 e i = i) →
      (∀ (b : Bool) (y : TM K 2), y ^ 2 = (bif b then tM 2 (GenusZeroFrobeniusCriterion.a3 K) else 1 - tM 2 (GenusZeroFrobeniusCriterion.a3 K)) →
        (u b = 0 ↔ e.1.2 y = y)) →
      IsInnerModThirdFiltration S x σ (MulAut.conjNormal e) u ∧ ∀ f : (Tpi K 2).ker, e = f → l1 (σ 1 f) = u

def IsConjugateTwistSection {K : Type} [Field K] {W : Subgroup (HE.GK K)} (ι₀ : HE.GK K) (s s' : W →* TripodPairGroup K 2) : Prop :=
  ∃ c, Tpi K 2 c = ι₀ ∧ CentralizesProjectionKernel c ∧ ∀ g g' : W, g'.1 = ι₀ * g.1 * ι₀⁻¹ → s' g = c⁻¹ * s g' * c

def T2 : Prop := ForNumberFieldSections fun _K _ _ S W W₀ ι₀ s =>
  (∃ s', IsConjugateTwistSection ι₀ s s' ∧ IsSectionInertiaCommuting 2 W S s' ∧ (KeepsResiduePointAtDegreeOne 2 W S s → KeepsResiduePointAtDegreeOne 2 W S s')) ∧
    ∀ s', IsConjugateTwistSection ι₀ s s' → (SectionExtends S W₀ s ↔ IsConjugateSectionByKernel s s') ∧ (SectionExtends S W₀ s → s' = s)

def ModTwoSectionPairCondition {K : Type} [Field K] {W : Subgroup (HE.GK K)} (s s₁ : W →* TripodPairGroup K 2) : Prop :=
  ∃ (k : ℕ) (z la : TM K 2) (io : TM K 2 →+* TM K 2) (rs : Fin0St.Stab la →* TripodPairGroup K 2)
    (hf : ∀ g : W, s (Subgroup.inclusion le_rfl g) ∈ Fin0St.Stab la),
    k ≤ 1 ∧ Fin0St.IsTripodCoordinateStep 2 k z la ∧ Fin0St.IoP la io rs ∧ s₁ = Fin0St.stepRestrictedSection rs s le_rfl hf

def T3 : Prop := ForNumberFieldSections fun _K _ _ S W W₀ _ι₀ s =>
  KeepsResiduePointAtDegreeOne 2 W S s → ∀ s₁, ModTwoSectionPairCondition s s₁ → IsSectionInertiaCommuting 2 W S s₁ ∧ KeepsResiduePointAtDegreeOne 2 W S s₁ ∧ (SectionExtends S W₀ s₁ → SectionExtends S W₀ s)

def SubgroupSectionAuxiliary : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → ContainsPlacesOverPrime 2 S →
  ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) → ∀ ss : ℕ → (W →* TripodPairGroup K 2), (∀ i, IsSectionInertiaCommuting 2 W S (ss i)) →
    (∀ i, KeepsResiduePointAtDegreeOne 2 W S (ss i)) → ∃ i j, i ≠ j ∧ IsConjugateSectionByKernel (ss i) (ss j)

def ModTwoSubgroupSectionStatement : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K))
  (s : W →* TripodPairGroup K 2), S.Finite → ContainsPlacesOverPrime 2 S → IsOpen (W : Set (HE.GK K)) → IsSectionInertiaCommuting 2 W S s →
  ∀ (H : Subgroup (HE.GK K)) (X : Set (HE.Cl K)), IsOpen (H : Set (HE.GK K)) → H ≤ W → X.Finite →
    (∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl K)), p.Prime → Off S u → g.1 ∈ H → HE.Fr p g.1 u 1 →
      ∃ x ∈ X, ∃ V : ValuationSubring (TM K 2), LiesOverResiduePoint 2 u V x ∧ PreservesValuationSubring (s g) V) → SectionFixesPointValuation s

def OddPlacePointProperty : Prop := ∀ (p : ℕ) (e : TripodPairGroup ℚ 2) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2))
  (x : HE.Cl ℚ), p.Prime → IsOddPlace u → HE.Fr p (Tpi ℚ 2 e) u 1 → LiesOverResiduePoint 2 u V x → PreservesValuationSubring (e * e) V →
    ∃ (V' : ValuationSubring (TM ℚ 2)) (x' : HE.Cl ℚ), LiesOverResiduePoint 2 u V' x' ∧ PreservesValuationSubring e V'

def gp (i : HE.Cl ℚ) (k : Fin 12) : HE.Cl ℚ := ((pl.getD k (0, 0)).1 : HE.Cl ℚ) + ((pl.getD k (0, 0)).2 : HE.Cl ℚ) * i

def X1 : Prop := HoldsOverGaussianField fun i W₀ => ∀ (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)),
  δ ^ 2 = (1 + i) * (pl.map fun c => (c.1 : HE.Cl ℚ) + (c.2 : HE.Cl ℚ) * i).prod →
    (∀ g, g ∈ W ↔ g ∈ W₀ ∧ g δ = δ) →
    ∀ e : W → Z2, IsSmoothCharacterTrivialOn {i' : W | ∃ u, Off S₂ u ∧ HE.InertAt i'.1 u} e →
      ∃ (j l : ℕ) (m : Fin 12 → ℕ) (η : HE.Cl ℚ), η ^ 2 = i ^ j * (1 + i) ^ l * ∏ k, gp i k ^ m k ∧
        ∀ g, e g = 0 ↔ g.1 η = η

def X2t : List String := ["1000000100110", "1010111111111", "1001011100101", "1010110110001",
  "0111111101110", "0111010011101", "0111110111111", "0110101101101", "1110011111010", "1111011110110",
  "1110010101110", "1111101110001"]

def X2n (k : Fin 12) : Multiplicative (Fin 13 → Z2) :=
  Multiplicative.ofAdd (if k.1 = 0 then 0 else Pi.single (⟨k.1 + 1, by omega⟩ : Fin 13) 1)

def X2φ (k : Fin 12) : Multiplicative (Fin 13 → Z2) :=
  Multiplicative.ofAdd fun c => if (X2t.getD k "").toList.getD c '0' = '1' then 1 else 0

def X2 : Prop :=
  letI : TopologicalSpace (Multiplicative (Fin 13 → Z2)) := ⊥
  ModTwoCharacterCriterion (∅ : Set (Multiplicative (Fin 13 → Z2))) X2n X2φ

def ModTwoTwistFirstImplication : Prop := C1 → P0 → P1 → T0

def ModTwoTwistSecondImplication : Prop := F0 → TripodGeneratorsExist → TripodKernelFreeProL → CuspPlaceStabilisers → T1

def ModTwoTwistThirdImplication : Prop := T0 → T2

def SquareRootSectionPropertyOfParts : Prop := TwoGeneratorFiltrationProposition → T0 → T1 → T2 → SquareRootSectionProperty

def ModTwoTwistFourthImplication : Prop := StepResiduePointsAllPrimes → StepDescentConclusionAllPrimes → StepFinitenessAllPrimes → T0 → T2 → T3

def ModTwoSectionMainImplication : Prop := StepEmbeddingExistsAllPrimes → StepResiduePointsAllPrimes → ResiduePointUniqueAllPrimes → SubgroupSectionAuxiliary → ModTwoSubgroupSectionStatement → T3 → SquareRootSectionProperty → DK

def ModTwoSpecialisationImplication : Prop := TowerIsoOfFixedPlaces → ExistsSpecialisationIsomorphism → PointLiftsConjugate → T0 → OddPlacePointProperty

def ModTwoSectionConclusionReduction : Prop := Q1 → GaussianSectionsFixTowerPoint → OddPlacePointProperty → DK → ModTwoSectionConclusion

def ModTwoSectionFinalImplication₂ : Prop := Q1 → TwoPowerCocycleStatement → X1

def ModTwoSectionFinalImplication : Prop := Q1 → X1 → X2 → ModTwoSectionConclusion → QuadraticExtensionSectionProposition

end ModTwoSections
end G
end PadicSections
