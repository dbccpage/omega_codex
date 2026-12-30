import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.ActionOnKernel
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

noncomputable section

namespace PadicSections
namespace G
namespace Fin0

open B HR GenusZeroSpecialisation

attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup

variable {K : Type} [Field K]

def IsPlaceOverPoint₂ (l : ℕ) (W : ValuationSubring (TM K l)) (x : HE.Cl K) : Prop :=
  (∀ c : HE.Cl K, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ W) ∧ W.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - cM l (GenusZeroFrobeniusCriterion.a3 K) x) < 1

def cuspGeneratorPair {l : ℕ} (X Y : (Tpi K l).ker) : Bool → (Tpi K l).ker := fun b => bif b then X else Y

structure TripodCuspGenerators (l : ℕ) (ze : ℕ → HE.Cl K) (X Y : (Tpi K l).ker) (W0 W1 : ValuationSubring (TM K l)) :
    Prop where
  pv0 : IsPlaceOverPoint₂ l W0 0
  pv1 : IsPlaceOverPoint₂ l W1 1
  keep0 : ∀ f : (Tpi K l).ker, PreservesValuationSubring (f : TripodPairGroup K l) W0 ↔ f ∈ (Subgroup.zpowers X).topologicalClosure
  keep1 : ∀ f : (Tpi K l).ker, PreservesValuationSubring (f : TripodPairGroup K l) W1 ↔ f ∈ (Subgroup.zpowers Y).topologicalClosure
  mvX1 : MovesRootsByPowerOfUnity ze (X : TripodPairGroup K l) (tM l (GenusZeroFrobeniusCriterion.a3 K)) 1
  mvX2 : MovesRootsByPowerOfUnity ze (X : TripodPairGroup K l) (1 - tM l (GenusZeroFrobeniusCriterion.a3 K)) 0
  mvY1 : MovesRootsByPowerOfUnity ze (Y : TripodPairGroup K l) (tM l (GenusZeroFrobeniusCriterion.a3 K)) 0
  mvY2 : MovesRootsByPowerOfUnity ze (Y : TripodPairGroup K l) (1 - tM l (GenusZeroFrobeniusCriterion.a3 K)) 1
  gen : NrLE.Gen (cuspGeneratorPair X Y)
  ce : NrLE.Ce (cuspGeneratorPair X Y)

def FixesRootSequence {l : ℕ} (ze : ℕ → HE.Cl K) (e : TripodPairGroup K l) : Prop := ∀ n, Tpi K l e (ze n) = ze n

end Fin0

open HR in
def TripodGeneratorsExist : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
    ∃ (X Y : (Fin0.Tpi K l).ker) (W0 W1 : ValuationSubring (Fin0.TM K l)), Fin0.TripodCuspGenerators l ze X Y W0 W1

def TripodKernelFreeProL : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ (X Y : (Fin0.Tpi K l).ker) (W0 W1 : ValuationSubring (Fin0.TM K l)), Fin0.TripodCuspGenerators l ze X Y W0 W1 →
    IsPresented l (Fin0.Tpi K l).ker (Fin0.cuspGeneratorPair X Y) ∅

open HR in
def RootNearConstantFixedIff : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ (e : Fin0.TripodPairGroup K l) (W : ValuationSubring (Fin0.TM K l)), Fin0.PreservesValuationSubring e W →
    (∀ c : HE.Cl K, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ W) → Fin0.FixesRootSequence ze e →
  ∀ (n : ℕ) (y c : Fin0.TM K l) (b : HE.Cl K), y ^ (l ^ n) = c → e.1.2 c = c → b ≠ 0 →
    W.valuation (c - cM l (GenusZeroFrobeniusCriterion.a3 K) b) < 1 →
    ∃ r : HE.Cl K, r ^ (l ^ n) = b ∧ W.valuation (y - cM l (GenusZeroFrobeniusCriterion.a3 K) r) < 1 ∧
      (e.1.2 y = y ↔ Fin0.Tpi K l e r = r)

open HR in
def CuspGroupFaithfulOnRoots : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ (X Y : (Fin0.Tpi K l).ker) (W0 W1 : ValuationSubring (Fin0.TM K l)), Fin0.TripodCuspGenerators l ze X Y W0 W1 →
    (∀ z ∈ (Subgroup.zpowers X).topologicalClosure, Fin0.MovesRootsByPowerOfUnity ze (z : Fin0.TripodPairGroup K l) (tM l (GenusZeroFrobeniusCriterion.a3 K)) 0 →
      z = 1) ∧
    (∀ z ∈ (Subgroup.zpowers Y).topologicalClosure,
      Fin0.MovesRootsByPowerOfUnity ze (z : Fin0.TripodPairGroup K l) (1 - tM l (GenusZeroFrobeniusCriterion.a3 K)) 0 → z = 1)

open HR in
def NormalisedLiftAtZero : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ (X Y : (Fin0.Tpi K l).ker) (W0 W1 : ValuationSubring (Fin0.TM K l)), Fin0.TripodCuspGenerators l ze X Y W0 W1 →
  ∀ e : Fin0.TripodPairGroup K l, Fin0.FixesRootSequence ze e →
    (∃ f : (Fin0.Tpi K l).ker, Fin0.PreservesValuationSubring ((f : Fin0.TripodPairGroup K l)⁻¹ * e) W0 ∧
      (f : Fin0.TripodPairGroup K l)⁻¹ * e * X = X * ((f : Fin0.TripodPairGroup K l)⁻¹ * e) ∧
      Fin0.MovesRootsByPowerOfUnity ze ((f : Fin0.TripodPairGroup K l)⁻¹ * e) (1 - tM l (GenusZeroFrobeniusCriterion.a3 K)) 0) ∧
    (∃ f' : (Fin0.Tpi K l).ker, Fin0.PreservesValuationSubring ((f' : Fin0.TripodPairGroup K l)⁻¹ * e) W1 ∧
      (f' : Fin0.TripodPairGroup K l)⁻¹ * e * Y = Y * ((f' : Fin0.TripodPairGroup K l)⁻¹ * e) ∧
      Fin0.MovesRootsByPowerOfUnity ze ((f' : Fin0.TripodPairGroup K l)⁻¹ * e) (tM l (GenusZeroFrobeniusCriterion.a3 K)) 0)

open HR in
def CoordinateRootsInTower : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
    (∀ k : ℕ, ∃ z : Fin0.TM K l, z ^ (l ^ k) = tM l (GenusZeroFrobeniusCriterion.a3 K)) ∧
    (∀ (k : ℕ) (z : Fin0.TM K l), z ^ (l ^ k) = tM l (GenusZeroFrobeniusCriterion.a3 K) → ∀ c : HE.Cl K, c ^ (l ^ k) = 1 →
      ∀ n, ∃ y : Fin0.TM K l, y ^ (l ^ n) = z - cM l (GenusZeroFrobeniusCriterion.a3 K) c) ∧
    (∀ n, ∃ y : Fin0.TM K l, y ^ (l ^ n) = 1 - tM l (GenusZeroFrobeniusCriterion.a3 K))

def NoCentralisingLift : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K),
    GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze → ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∃ g ∈ W, (∀ n, g (ze n) = ze n) ∧ ∀ e : Fin0.TripodPairGroup K l, Fin0.Tpi K l e = g →
    ¬ ∀ f ∈ (Fin0.Tpi K l).ker, e * f = f * e

end G
end PadicSections
