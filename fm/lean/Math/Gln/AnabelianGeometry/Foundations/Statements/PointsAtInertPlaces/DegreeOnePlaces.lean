import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def PtI (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2) : Prop :=
  (PtS S₂ W s ∨ KeepsResiduePointAtDegreeOne 2 W S₂ s) ∧ ∀ p ∈ ({3, 5, 7} : Set ℕ), ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)),
    u ≠ ⊤ → HE.Fr p g.1 u 2 → (∀ φ ∈ W, ¬ HE.Fr p φ u 1) →
      ∃ (V : ValuationSubring (TM ℚ 2)) (x : HE.Cl ℚ), LiesOverResiduePoint 2 u V x ∧ PreservesValuationSubring (s g) V

def X5 : Set (HE.Cl ℚ) := {x | x = -1 ∨ x = 2 ∨ x = 2⁻¹ ∨ x ^ 2 - x + 1 = 0}

def R5 (W : Subgroup (HE.GK ℚ)) : Prop := ∀ s : W →* TripodPairGroup ℚ 2, IsSectionInertiaCommuting 2 W S₂ s → PtI W s →
  ∃ x ∈ X5, (∀ g ∈ W, g x = x) ∧ ∃ V : ValuationSubring (TM ℚ 2), LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def ImaginaryQuadraticStatement : Prop := ∀ (d : ℕ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), Squarefree d → 3 ≤ d → d % 8 ≠ 7 →
  δ ^ 2 = -(d : HE.Cl ℚ) → (∀ g, g ∈ W ↔ g δ = δ) → R5 W

def FixedPointSectionAtDegreeOnePlace : Prop := ∀ W : Subgroup (HE.GK ℚ), IsOpen (W : Set (HE.GK ℚ)) → ∀ x ∈ X5, (∀ g ∈ W, g x = x) →
  ∃ (s : W →* TripodPairGroup ℚ 2) (V : ValuationSubring (TM ℚ 2)), IsSectionInertiaCommuting 2 W S₂ s ∧ PtI W s ∧ LiesOverResiduePoint 2 ⊤ V x ∧
    ∀ g, PreservesValuationSubring (s g) V

end UnramifiedTowerFamily
end G
end PadicSections
