import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.FieldWithAction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.UnramifiedTwists

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def TwK : Prop := ForallOpenSubgroupPlaceData fun K _ _ S W => ∀ s : W →* TripodPairGroup K 2, IsSectionInertiaCommuting 2 W S s → PtS S W s →
  ∃ σ : W →* RingAut (TM K 2), (∀ g, σ g = (s g).1.2) ∧
    ∀ y : TM K 2, y = tM 2 (GenusZeroFrobeniusCriterion.a3 K) ∨ y = 1 - tM 2 (GenusZeroFrobeniusCriterion.a3 K) ∨
        y * tM 2 (GenusZeroFrobeniusCriterion.a3 K) = tM 2 (GenusZeroFrobeniusCriterion.a3 K) - 1 →
      IsCompatibleSmoothAction S ((algebraMap (RatFunc (HE.Cl K)) (TM K 2)).comp (algebraMap (HE.Cl K) (RatFunc (HE.Cl K))))
                                σ y ∧
        ∀ w : TM K 2, w ^ 2 = y → (∀ g, σ g w = w) →
          IsCompatibleSmoothAction S ((algebraMap (RatFunc (HE.Cl K)) (TM K 2)).comp
            (algebraMap (HE.Cl K) (RatFunc (HE.Cl K)))) σ w

def TwKOf : Prop := CyclotomicUnitValuationFacts → CuspPlaceStabilisers → TwK
def UnramifiedTwistFirstImplication : Prop := CyclotomicUnitValuationFacts → N2 → TwK → V3 → V7 → PointLiftsConjugate → P0W → P1 → WfW → SmallPrimeHypothesesImplication
def UnramifiedTwistSecondImplication : Prop := SmallPrimeHypothesesImplication → SmallPrimeImplicationFullGroup
def UnramifiedTwistFamilyReduction : Prop := CyclotomicUnitValuationFacts → C1 → P0W → P1 → SectionsExistAtHarmonicPoints

end UnramifiedTowerFamily
end G
end PadicSections
