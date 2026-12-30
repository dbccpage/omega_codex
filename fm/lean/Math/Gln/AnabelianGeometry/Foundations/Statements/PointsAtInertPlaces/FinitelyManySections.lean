import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.Part03
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CosetActionStatements

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def TwI : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2) (σ : W →* RingAut (TM ℚ 2)), W.index = 2 →
  PtS S₂ W s → PtI W s → (∀ g, σ g = (s g).1.2) →
    ∀ y : TM ℚ 2, y = tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) ∨ y = 1 - tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) ∨ y * tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) = tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) - 1 →
      SmallPrimesPlaceCondition ((algebraMap (RatFunc (HE.Cl ℚ)) (TM ℚ 2)).comp (algebraMap (HE.Cl ℚ) (RatFunc (HE.Cl ℚ)))) σ y

def WfF : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Set (ValuationSubring K)) (W G' : Subgroup (HE.GK K)) (s : W →* TripodPairGroup K l) (m : ℕ)
    (s' : Fin m → (W →* TripodPairGroup K l)),
    S.Finite → ContainsPlacesOverPrime l S → IsOpen (W : Set (HE.GK K)) → G' ≤ W → IsOpen (G' : Set (HE.GK K)) →
    Continuous s → (∀ k, Continuous (s' k)) →
    (∀ g, Tpi K l (s g) = (g : HE.GK K) ∧ ∀ k, Tpi K l (s' k g) = (g : HE.GK K)) →
    (∀ (p : ℕ) g (u : ValuationSubring (HE.Cl K)), p.Prime → u ≠ ⊤ → HE.below u ∉ S → g.1 ∈ G' →
      HE.Fr p g.1 u 1 → ∃ k, ∃ f ∈ (Tpi K l).ker, s' k g = f⁻¹ * s g * f) → ∃ k, IsConjugateSectionByKernel s (s' k)

def InertPlaceSectionStatement : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (γ c : HE.GK ℚ), IsIndexTwoSubgroupData W γ c → R5 W

def TwIOf : Prop := CyclotomicUnitValuationFacts → Q1 → TwI
def WfFOf : Prop := HermiteFrobeniusOpenSubgroup → CuspGeneratorsGenerateAllPrimes → CompactGroupCosetActionStatement → GoodOfDegreeOneFrobenius → TripodGeometricGroupAllPrimes → WfW → WfF
def InertPlaceSectionReduction : Prop := CyclotomicUnitValuationFacts → Q1 → HermiteFrobeniusOpenSubgroup → TwK → TwI → U3 → U7 → PointLiftsConjugate → P0W → P1 → WfW → WfF → InertPlaceSectionStatement
def InertPlaceSectionConsequence : Prop := G0 → InertPlaceSectionStatement → ImaginaryQuadraticStatement
def DegreeOnePlaceSectionReduction : Prop := CyclotomicUnitValuationFacts → Q1 → C1 → P0W → P1 → FixedPointSectionAtDegreeOnePlace

end UnramifiedTowerFamily
end G
end PadicSections
