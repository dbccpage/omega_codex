import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Datum

noncomputable section

namespace PadicSections
namespace G

open SpecialisationDatum GenusZeroSpecialisation HR

def ValuationRingOverGaussUnique : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (w' : ValuationSubring (MarkedLineTower l a)),
      w'.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = D.Ot → w' = D.w

def StabiliserPreservesTowerPlace : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (e : TowerAutPairGroup l a),
      HE.act (towerPairProj l a e) u = u → ∀ x : MarkedLineTower l a, e.1.2 x ∈ D.w ↔ x ∈ D.w

def ResidueRangeLeReducedTower : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (m : IsLocalRing.ResidueField D.w),
      ∃ y : MarkedLineTower l (abar u a), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m

end G
end PadicSections
