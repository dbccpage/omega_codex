import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.CuspEigenvalue
import Gln.AnabelianGeometry.Foundations.Statements.ModTwoSections.Part02

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open Classical

def IsOpenContainingConjugations (W : Subgroup (HE.GK ℚ)) : Prop := IsOpen (W : Set (HE.GK ℚ)) ∧ ∀ c, IsComplexConjugation₇ c → c ∈ W

def FixedFieldTwoAdicHypothesis : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  IsOpenContainingConjugations W → S.Finite → Continuous r → (∀ g, M2 (r g) ∧ IsCyclotomicDeterminant g.1 (r g)) →
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u → HE.InertAt g.1 u →
    (r g).1.trace ^ 2 = 4 ∧ (Off S u → r g = 1)) →
  (∃ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u ∧ HE.InertAt g.1 u ∧ r g ^ 2 ≠ 1) →
  (∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → 1 ≤ f → Off S u → HE.Fr p g.1 u f →
    ∃ a : ℤ, (r g).1.trace = (a : ℤ_[2]) ∧ a ^ 2 ≤ 4 * (p : ℤ) ^ f) →
  ∃ (C : WeierstrassCurve.Affine (HE.Cl ℚ)) (P : ℕ → Fin 2 → C.Point), C.Δ ≠ 0 ∧
    (∀ g ∈ W, C.map (g : HE.Cl ℚ →+* HE.Cl ℚ) = C) ∧ Tq P ∧ ∀ g : W, ActsByTwoAdicMatrix P ⇑g.1 (r g)

def FixedFieldTwoAdicImplication : Prop := FixedFieldTwoAdicHypothesis → TraceWeightNamedInput

def IsTransitiveOnPlacesOverTwo (W₀ : Subgroup (HE.GK ℚ)) : Prop := ∀ u u' : ValuationSubring (HE.Cl ℚ),
  u.valuation (2 : HE.Cl ℚ) < 1 → u'.valuation (2 : HE.Cl ℚ) < 1 → ∃ h ∈ W₀, u' = HE.act h u

def ConjugationSquareRootCondition {W₀ : Subgroup (HE.GK ℚ)} (s : W₀ →* TripodPairGroup ℚ 2) : Prop :=
  ∀ c c' : W₀, IsComplexConjugation₇ c.1 → IsComplexConjugation₇ c'.1 → ∀ y : TM ℚ 2, y ^ 2 = (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) ∨ y ^ 2 = 1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) →
    (s c).1.2 y = (s c').1.2 y

def ForAllFixedFieldSections (X : ∀ (_S : Set (ValuationSubring ℚ)) (W₀ : Subgroup (HE.GK ℚ)), (W₀ →* TripodPairGroup ℚ 2) → Prop) : Prop :=
  ∀ (S : Set (ValuationSubring ℚ)) (W₀ : Subgroup (HE.GK ℚ)) (s : W₀ →* TripodPairGroup ℚ 2),
    S.Finite → ContainsPlacesOverPrime 2 S → IsOpenContainingConjugations W₀ → IsTransitiveOnPlacesOverTwo W₀ → IsSectionInertiaCommuting 2 W₀ S s → SectionFrobeniusCondition₂ S W₀ s → ConjugationSquareRootCondition s → X S W₀ s

def FixedFieldSectionInertiaStatement : Prop := ForAllFixedFieldSections fun _ W₀ s =>
  (∃ (g : W₀) (u : ValuationSubring (HE.Cl ℚ)), IsInertiaElementAt₂ u (s g) ∧ ¬ CentralizesProjectionKernel₂ (s g)) → ModTwoSections.SectionFixesPointValuation s

def FixedFieldElementStatement : Prop := ∀ (S : Set (ValuationSubring ℚ)) (W₀ : Subgroup (HE.GK ℚ)) (x : HE.Cl ℚ),
  ContainsPlacesOverPrime 2 S → IsOpenContainingConjugations W₀ → (∀ g ∈ W₀, g x = x) → (∀ ι : HE.Cl ℚ →+* ℂ, 0 < (ι x).re ∧ (ι x).re < 1) →
  (∀ u : ValuationSubring (HE.Cl ℚ), Off S u → u.valuation x = 1 ∧ u.valuation (1 - x) = 1) →
  (∃ u : ValuationSubring (HE.Cl ℚ), IsOddPlace u ∧ u.valuation x ≠ 1) →
  ∃ (s : W₀ →* TripodPairGroup ℚ 2) (V : ValuationSubring (TM ℚ 2)), IsSectionInertiaCommuting 2 W₀ S s ∧ SectionFrobeniusCondition₂ S W₀ s ∧ ConjugationSquareRootCondition s ∧
    (∃ (g : W₀) (u : ValuationSubring (HE.Cl ℚ)), IsInertiaElementAt₂ u (s g) ∧ ¬ CentralizesProjectionKernel₂ (s g)) ∧
    LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def SmallDegreeFixedFieldRankZero : Prop := ∀ (δ : HE.Cl ℚ) (W₀ : Subgroup (HE.GK ℚ)),
  δ ^ 2 = 2 ∨ δ ^ 2 = 5 ∨ δ ^ 3 = 3 * δ - 1 → (∀ g, g ∈ W₀ ↔ g δ = δ) → IsOpenContainingConjugations W₀ ∧ IsTransitiveOnPlacesOverTwo W₀

end TwoAdicTraceWeights
end G
end PadicSections
