import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ModTwoSections.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.FrobeniusFixedPoints

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

open UnramifiedTowerFamily TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

section
variable {K : Type} [Field K]

def InertPlacePairs (S : Set (ValuationSubring K)) (W W₀ : Subgroup (HE.GK K)) (ι₀ : HE.GK K) : Type :=
  {p : W × W // ∃ u, Off S u ∧ HE.InertAt (ι₀ * p.1.1) u ∧ HE.act p.2.1 u = u}

def IsModTwoSectionDatum (S : Set (ValuationSubring K)) (W W₀ : Subgroup (HE.GK K)) (ι₀ : HE.GK K) : Prop :=
  S.Finite ∧ ContainsPlacesOverPrime 2 S ∧ IsOpen (W : Set (HE.GK K)) ∧ W ≤ W₀ ∧ W.relIndex W₀ = 2 ∧ ι₀ ∈ W₀ ∧ ι₀ ∉ W ∧
    (∃ u, Off S u ∧ HE.InertAt ι₀ u) ∧ (∀ i : HE.Cl K, i ^ 2 = -1 → ∀ g ∈ W₀, g i = i) ∧
    ModTwoCharacterCriterion {i : W | ∃ u, Off S u ∧ HE.InertAt i.1 u} (fun j : InertPlacePairs S W W₀ ι₀ => j.1.1) (fun j => j.1.2)

def SectionExtends (S : Set (ValuationSubring K)) {W : Subgroup (HE.GK K)} (W₀ : Subgroup (HE.GK K))
    (s : W →* TripodPairGroup K 2) : Prop :=
  ∃ s₀ : W₀ →* TripodPairGroup K 2, IsSectionInertiaCommuting 2 W₀ S s₀ ∧ ∀ (g : W) (g₀ : W₀), g.1 = g₀.1 → s₀ g₀ = s g

def SectionFixesPointValuation {W : Subgroup (HE.GK K)} (s : W →* TripodPairGroup K 2) : Prop :=
  ∃ (x : HE.Cl K) (V : ValuationSubring (TM K 2)), (∀ g ∈ W, g x = x) ∧ LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

end

def ForNumberFieldSections (X : ∀ (K : Type) [Field K] [NumberField K] (_S : Set (ValuationSubring K))
    (W _W₀ : Subgroup (HE.GK K)) (_ι₀ : HE.GK K), (W →* TripodPairGroup K 2) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)) (W W₀ : Subgroup (HE.GK K))
    (ι₀ : HE.GK K), IsModTwoSectionDatum S W W₀ ι₀ → ∀ s : W →* TripodPairGroup K 2, IsSectionInertiaCommuting 2 W S s → X K S W W₀ ι₀ s

def SquareRootSectionProperty : Prop := ForNumberFieldSections fun K _ _ S _W W₀ _ι₀ s =>
  (∀ y : TM K 2, y ^ 2 = tM 2 (GenusZeroFrobeniusCriterion.a3 K) ∨ y ^ 2 = 1 - tM 2 (GenusZeroFrobeniusCriterion.a3 K) ∨
      y ^ 2 = tM 2 (GenusZeroFrobeniusCriterion.a3 K) * (1 - tM 2 (GenusZeroFrobeniusCriterion.a3 K)) → ∃ g, (s g).1.2 y ≠ y) → SectionExtends S W₀ s

def DK : Prop := ForNumberFieldSections fun _K _ _ S W W₀ _ι₀ s => PtS S W s ∨ KeepsResiduePointAtDegreeOne 2 W S s → SectionFixesPointValuation s ∨ SectionExtends S W₀ s

def RationalModTwoSectionCondition (W : Subgroup (HE.GK ℚ)) : Prop := ∀ s : W →* TripodPairGroup ℚ 2, IsSectionInertiaCommuting 2 W S₂ s →
  (∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → f ≤ 2 → Off S₂ u → HE.Fr p g.1 u f →
    ∃ (V : ValuationSubring (TM ℚ 2)) (x : HE.Cl ℚ), LiesOverResiduePoint 2 u V x ∧ PreservesValuationSubring (s g) V) → SectionFixesPointValuation s

def ModTwoSectionConclusion : Prop := HoldsOverGaussianField fun _i W₀ => ∀ W ι₀, IsModTwoSectionDatum S₂ W W₀ ι₀ → RationalModTwoSectionCondition W

def pl : List (ℤ × ℤ) :=
  [(1, -10), (7, 2), (11, 6), (5, -6), (9, 4), (5, -8), (5, 8), (9, -4), (3, 10), (7, -2), (1, -6), (11, -6)]

def QuadraticExtensionSectionProposition : Prop := HoldsOverGaussianField fun i W₀ => ∀ (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)),
  δ ^ 2 = (1 + i) * (pl.map fun c => (c.1 : HE.Cl ℚ) + (c.2 : HE.Cl ℚ) * i).prod →
    (∀ g, g ∈ W ↔ g ∈ W₀ ∧ g δ = δ) → (∃ ι₀, IsModTwoSectionDatum S₂ W W₀ ι₀) ∧ RationalModTwoSectionCondition W

end ModTwoSections
end G
end PadicSections
