import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0

def LiesOverResiduePoint {K : Type} [Field K] (l : ℕ) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (TM K l))
    (x : HE.Cl K) : Prop :=
  (∀ c, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V ↔ c ∈ u) ∧ u.valuation x = 1 ∧ u.valuation (1 - x) = 1 ∧
    V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - cM l (GenusZeroFrobeniusCriterion.a3 K) x) < 1

def S₂ : Set (ValuationSubring ℚ) := {v | v.valuation 2 < 1}

def SectionTowerPointCondition (R : ValuationSubring (HE.Cl ℚ) → ValuationSubring (TM ℚ 2) → HE.Cl ℚ → Prop)
    (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 2) : Prop :=
  ∀ (p : ℕ) (g : (⊤ : Subgroup (HE.GK ℚ))) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → p % 4 = 1 →
    u ≠ ⊤ → HE.Fr p (g : HE.GK ℚ) u 1 → ∃ V x, R u V x ∧ PreservesValuationSubring (s g) V

def IsSectionOfNegOneTwoHalf (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 2) : Prop :=
  ∃ x ∈ ({-1, 2, 2⁻¹} : Set (HE.Cl ℚ)), ∃ V, LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def S2 : Prop := ∀ s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 2,
  IsSectionInertiaCommuting 2 ⊤ S₂ s → SectionTowerPointCondition (LiesOverResiduePoint 2) s ∨ SectionTowerPointCondition (IsOverResiduePoint 2) s → IsSectionOfNegOneTwoHalf s

def S2M : Prop :=
  (∀ x ∈ ({-1, 2, 2⁻¹} : Set (HE.Cl ℚ)), ∃ (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 2) (V : ValuationSubring (TM ℚ 2)),
    IsSectionInertiaCommuting 2 ⊤ S₂ s ∧ LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V) ∧
  ∀ s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 2, (∀ g, Tpi ℚ 2 (s g) = (g : HE.GK ℚ)) → IsSectionOfNegOneTwoHalf s →
    SectionTowerPointCondition (LiesOverResiduePoint 2) s

def S2R : Prop := ∀ s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 2,
  (∀ g, Tpi ℚ 2 (s g) = (g : HE.GK ℚ)) → IsSectionOfNegOneTwoHalf s → KeepsResiduePointAtDegreeOne 2 ⊤ S₂ s

end TwoAdicTowerPoints
end G
end PadicSections
