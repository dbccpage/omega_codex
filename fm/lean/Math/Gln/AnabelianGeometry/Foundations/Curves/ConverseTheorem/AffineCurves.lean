import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CapF

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A]

def LiesOverCusp {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (W : ValuationSubring T) :
    Prop :=
  ∃ i, W.comap (algebraMap L T) = (S i).1

def IsUnitOffCusps₂ {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (z : T) : Prop :=
  z ≠ 0 ∧ ∀ W : ValuationSubring T, W ≠ ⊤ → (∀ c, constantsToIntermediateField (K := K) (p := p) T c ∈ W) → ¬ LiesOverCusp (K := K) (p := p) S T W →
    z ∈ W ∧ z⁻¹ ∈ W

def UnitsHavePrimeToPRoots₂ {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) : Prop :=
  ∀ z : T, IsUnitOffCusps₂ (K := K) (p := p) S T z → ∀ m : ℕ, 1 ≤ m → ¬ p ∣ m → ∃ r : T, r ^ m = z

variable {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

def AffineFrobeniusStablePlaces {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (om : HE.GK K →* TowerAutomorphismGroup L0 T) (S0 : Set (ValuationSubring K))
    (V : ValuationSubring (HE.Cl K) → ValuationSubring T) : Prop :=
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, V u ≠ ⊤ ∧ (∀ c, constantsToIntermediateField (K := K) (p := p) T c ∈ V u) ∧ ¬ LiesOverCusp (K := K) (p := p) S T (V u) ∧
    (∀ (g : HE.GK K) (m : ℕ), HE.Fr p g u m → ∀ t, om g t ∈ V u ↔ t ∈ V u) ∧
    ∀ f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T, (∀ t, f t ∈ V u ↔ t ∈ V u) → f = 1

def AffOut (om : HE.GK K →* TowerAutomorphismGroup L0 T) (S0 : Set (ValuationSubring K))
    (V : ValuationSubring (HE.Cl K) → ValuationSubring T) : Prop :=
  (∃ W : ValuationSubring T, (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, V u = W) ∧ ∀ g t, om g t ∈ W ↔ t ∈ W) ∨
  ∃ pi : T →+* HE.Cl K, (∀ g t, pi (om g t) = g (pi t)) ∧ ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ t, t ∈ V u ↔ pi t ∈ u

end CapF

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def HomFromPointsAffineCurve : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
    1 ≤ n → UnitsHavePrimeToPRoots₂ (K := K) (p := p) S T →
  ∀ om : HE.GK K →* TowerAutomorphismGroup L0 T, Continuous om → (∀ h, LiftsOnConstants (K := K) (p := p) (om h) h) →
  ∀ S0 : Set (ValuationSubring K), S0.Finite →
  ∀ V : ValuationSubring (HE.Cl K) → ValuationSubring T, AffineFrobeniusStablePlaces (K := K) (p := p) S om S0 V → AffOut (K := K) om S0 V

def RingMapOfPointsAffine : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
    1 ≤ n → UnitsHavePrimeToPRoots₂ (K := K) (p := p) S T →
  ∀ (S0 : Set (ValuationSubring K)), S0.Finite →
  ∀ (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L), (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, x u ∉ Set.range S) →
  ∀ F0 : Subgroup (TowerAutomorphismGroup L0 T), Eqv (K := K) (p := p) (L0 := L0) (T := T) (GenusZeroPrimeToP.closurePlacesOffSet S0) x →
    ArtinConditionConstantRelation (K := K) (p := p) L0 T (PlaceMapRelation (K := K) (p := p) L0 T (GenusZeroPrimeToP.closurePlacesOffSet S0) x) F0 → Out (K := K) (p := p) L0 T (GenusZeroPrimeToP.closurePlacesOffSet S0) x

end G
end PadicSections
