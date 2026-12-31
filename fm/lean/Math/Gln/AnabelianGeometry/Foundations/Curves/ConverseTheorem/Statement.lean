import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.RelationFamily

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

def RingMapOfDensePoints : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  ∀ (PL : Set (ValuationSubring (HE.Cl K))) (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L)
    (F0 : Subgroup (TowerAutomorphismGroup L0 T)), IsDensePlaceSet p PL → Eqv (K := K) (p := p) (L0 := L0) (T := T) PL x →
    ArtinConditionConstantRelation (K := K) (p := p) L0 T (PlaceMapRelation (K := K) (p := p) L0 T PL x) F0 → Out (K := K) (p := p) L0 T PL x

def ConverseTheoremForPoints : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  ∀ (PL : Set (ValuationSubring (HE.Cl K))) (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L),
    IsDensePlaceSet p PL → ∀ pi : L →+* HE.Cl K,
    (∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y)) →
    (∀ u ∈ PL, ∀ y : L, y ∈ (x u).1 ↔ pi y ∈ u) →
    (∀ u ∈ PL, ∀ f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T, ∀ V : ValuationSubring T, V ≠ ⊤ →
      (∀ y : L, algebraMap L T y ∈ V ↔ y ∈ (x u).1) → (∀ t, f t ∈ V ↔ t ∈ V) → f = 1) →
    Eqv (K := K) (p := p) (L0 := L0) (T := T) PL x ∧ ∃ F0, ArtinConditionConstantRelation (K := K) (p := p) L0 T (PlaceMapRelation (K := K) (p := p) L0 T PL x) F0

def ArtinConditionOfPrimitivePairs : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  ∀ (PL : Set (ValuationSubring (HE.Cl K))) (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L)
    (F0 : Subgroup (TowerAutomorphismGroup L0 T)), IsDensePlaceSet p PL → Eqv (K := K) (p := p) (L0 := L0) (T := T) PL x →
    ArtinConditionForRelation (K := K) (p := p) L0 T (PrimitiveFrobeniusPairs (K := K) (p := p) L0 T PL x) F0 → ArtinConditionConstantRelation (K := K) (p := p) L0 T (PlaceMapRelation (K := K) (p := p) L0 T PL x) F0

def ConverseSubgroupRegularity : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  Reg (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (DD (K := K) (p := p) L0 T)

def ConverseNormalSubgroupFacts : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T).Normal ∧ IsClosed ((ConstantFixingSubgroup₂ (K := K) (p := p) L0 T : Subgroup (TowerAutomorphismGroup L0 T)) : Set (TowerAutomorphismGroup L0 T)) ∧
    commutator (TowerAutomorphismGroup L0 T) ≤ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T ∧ CompactSpace (TowerAutomorphismGroup L0 T) ∧ TotallyDisconnectedSpace (TowerAutomorphismGroup L0 T) ∧
    CompactSpace (HE.GK K) ∧ TotallyDisconnectedSpace (HE.GK K)

def QuotientMapOverLifts : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  ∀ [(ConstantFixingSubgroup₂ (K := K) (p := p) L0 T).Normal],
  ∃ d : HE.GK K →* TowerAutomorphismGroup L0 T ⧸ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T, Continuous d ∧
    (∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), QuotientGroup.mk' (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) e = d g ↔ LiftsOnConstants (K := K) (p := p) e g) ∧
    (∀ g, d g = 1 ↔ g ∈ GeometricGaloisSubgroup₅ K p) ∧
    ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → (e ∈ DD (K := K) (p := p) L0 T ↔ g ∈ PositiveFrobeniusOnConstants K p)

def SystemConjUniqueContinuousHom : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  ∀ [(ConstantFixingSubgroup₂ (K := K) (p := p) L0 T).Normal] (d : HE.GK K →* TowerAutomorphismGroup L0 T ⧸ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (c : HE.GK K → TowerAutomorphismGroup L0 T)
    (F0 : Subgroup (TowerAutomorphismGroup L0 T)), Continuous d →
    (∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), QuotientGroup.mk' (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) e = d g ↔ LiftsOnConstants (K := K) (p := p) e g) →
    Sys (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) d c F0 →
    ∃ om : HE.GK K →* TowerAutomorphismGroup L0 T, Continuous om ∧ (∀ g, IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (c g) (om g)) ∧
      F0 ≤ d.ker.map om ∧ ∀ om' : HE.GK K →* TowerAutomorphismGroup L0 T, Continuous om' →
        (∀ g, IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (c g) (om' g)) → ∃ f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T, ∀ g, om' g = f * om g * f⁻¹

end G
end PadicSections
