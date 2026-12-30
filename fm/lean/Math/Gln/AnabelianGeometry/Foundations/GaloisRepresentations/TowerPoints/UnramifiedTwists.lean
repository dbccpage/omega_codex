import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.FrobeniusFixedPoints
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.RootOfUnityValues
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.Chains
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.LocallyCuspidal

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0

def TwQ : Prop := HoldsOverGaussianField fun _ W => ∀ s : W →* TripodPairGroup ℚ 2, IsSectionInertiaCommuting 2 W S₂ s → FrobeniusKeepsTowerPoint (LiesOverResiduePoint 2) s →
  ∃ σ : W →* RingAut (TM ℚ 2), (∀ g, σ g = (s g).1.2) ∧
    ∀ y : TM ℚ 2, y = tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) ∨ y = 1 - tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) ∨
        y * tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) = tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ) - 1 →
      IsSemilinearTowerAction ((algebraMap (RatFunc (HE.Cl ℚ)) (TM ℚ 2)).comp (algebraMap (HE.Cl ℚ) (RatFunc (HE.Cl ℚ))))
                               σ y ∧
        ∀ w : TM ℚ 2, w ^ 2 = y → (∀ g, σ g w = w) →
          IsSemilinearTowerAction ((algebraMap (RatFunc (HE.Cl ℚ)) (TM ℚ 2)).comp
            (algebraMap (HE.Cl ℚ) (RatFunc (HE.Cl ℚ)))) σ w

def P0W : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (x : HE.Cl K) (W : Subgroup (HE.GK K)), IsOpen (W : Set (HE.GK K)) → (∀ g ∈ W, g x = x) →
    x ≠ 0 → x ≠ 1 → ∃ (V : ValuationSubring (TM K l)) (s : W →* TripodPairGroup K l),
    LiesOverResiduePoint l ⊤ V x ∧ Continuous s ∧ ∀ g, Tpi K l (s g) = (g : HE.GK K) ∧ PreservesValuationSubring (s g) V

def WfW : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Set (ValuationSubring K)) (W G' : Subgroup (HE.GK K)) (s s' : W →* TripodPairGroup K l),
    S.Finite → ContainsPlacesOverPrime l S → IsOpen (W : Set (HE.GK K)) → G' ≤ W → IsOpen (G' : Set (HE.GK K)) →
    Continuous s → Continuous s' →
    (∀ g, Tpi K l (s g) = (g : HE.GK K) ∧ Tpi K l (s' g) = (g : HE.GK K)) →
    (∀ (p : ℕ) g (u : ValuationSubring (HE.Cl K)), p.Prime → u ≠ ⊤ → HE.below u ∉ S → g.1 ∈ G' →
      HE.Fr p g.1 u 1 → ∃ f ∈ (Tpi K l).ker, s' g = f⁻¹ * s g * f) → IsConjugateSectionByKernel s s'

def TwQOf : Prop := A0 → CuspPlaceStabilisers → TwQ
def UnramifiedTwistGaussianReduction : Prop := A0 → Q0 → TwQ → Z3 → Z7 → PointLiftsConjugate → P0W → P1 → WfW → GaussianSectionsFixTowerPoint
def UnramifiedTwistImplication : Prop := C1 → P0W → P1 → GaussianFrobeniusKeptSectionExists

end TwoAdicTowerPoints
end G
end PadicSections
