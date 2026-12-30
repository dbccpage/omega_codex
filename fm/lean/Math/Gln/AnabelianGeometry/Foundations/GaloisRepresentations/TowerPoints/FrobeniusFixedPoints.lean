import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.ResiduePoints

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0

def FrobeniusKeepsTowerPoint (R : ValuationSubring (HE.Cl ℚ) → ValuationSubring (TM ℚ 2) → HE.Cl ℚ → Prop)
    {W : Subgroup (HE.GK ℚ)} (s : W →* TripodPairGroup ℚ 2) : Prop :=
  ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → u ≠ ⊤ → HE.below u ∉ S₂ →
    HE.Fr p (g : HE.GK ℚ) u 1 → ∃ V x, R u V x ∧ PreservesValuationSubring (s g) V

def N9 (i : HE.Cl ℚ) : Set (HE.Cl ℚ) :=
  {i, -i, 1 + i, 1 - i, (1 + i) / 2, (1 - i) / 2, -1, 2, 2⁻¹}

def HoldsOverGaussianField (X : HE.Cl ℚ → Subgroup (HE.GK ℚ) → Prop) : Prop :=
  ∀ (i : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), i ^ 2 = -1 → (∀ g, g ∈ W ↔ g i = i) → X i W

def GaussianSectionsFixTowerPoint : Prop := HoldsOverGaussianField fun i W => ∀ s : W →* TripodPairGroup ℚ 2,
  IsSectionInertiaCommuting 2 W S₂ s → FrobeniusKeepsTowerPoint (LiesOverResiduePoint 2) s ∨ KeepsResiduePointAtDegreeOne 2 W S₂ s →
    ∃ x ∈ N9 i, ∃ V : ValuationSubring (TM ℚ 2), LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def GaussianFrobeniusKeptSectionExists : Prop := HoldsOverGaussianField fun i W => ∀ x ∈ N9 i, ∃ (s : W →* TripodPairGroup ℚ 2) (V : ValuationSubring (TM ℚ 2)),
  IsSectionInertiaCommuting 2 W S₂ s ∧ FrobeniusKeepsTowerPoint (LiesOverResiduePoint 2) s ∧ LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

end TwoAdicTowerPoints
end G
end PadicSections
