import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.LevelLimitUniqueness
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.Statements.Sections.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Cap

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  (T : IntermediateField L A)

abbrev TowerAutomorphismGroup : Type := T ≃ₐ[L0] T

def ConstantFixingSubgroup₂ : Subgroup (TowerAutomorphismGroup L0 T) where
  carrier := {e | ∀ c, e (constantsToIntermediateField (K := K) (p := p) T c) = constantsToIntermediateField (K := K) (p := p) T c}
  mul_mem' := by
    intro a b ha hb c
    show a (b _) = _
    rw [hb c, ha c]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha c
    show a.symm _ = _
    rw [AlgEquiv.symm_apply_eq, ha c]

variable {L0 T}

def LiftsOnConstants (e : TowerAutomorphismGroup L0 T) (g : HE.GK K) : Prop :=
  ∀ c c' : kF (K := K) p, (c' : HE.Cl K) = g (c : HE.Cl K) →
    e (constantsToIntermediateField (K := K) (p := p) T c) = constantsToIntermediateField (K := K) (p := p) T c'

variable (L0 T)

def DD : Set (TowerAutomorphismGroup L0 T) :=
  {e | ∃ a : ℕ, 1 ≤ a ∧ ∀ c, e (constantsToIntermediateField (K := K) (p := p) T c) = constantsToIntermediateField (K := K) (p := p) T (c ^ (p ^ a))}

end Cap
end G
end PadicSections

namespace PadicSections
namespace G
namespace Cap

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  (T : IntermediateField L A)

structure CapSet (l g : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] {n : ℕ}
    (S : Fin n → HPlace (kF (K := K) p) L) : Prop where
  pPrime : p.Prime
  lPrime : l.Prime
  ne : p ≠ l
  funF : B.IsFunField ka K
  curve : IsHyperbolicCurveData (kF (K := K) p) L A g S
  gal : IsGalois L T
  tow : twT (kF (K := K) p) L A l (Set.range S) ≤ T
  cl0 : ∀ r : ℕ, r.Prime → r ≠ p → Cl0G (kF (K := K) p) r T
  gal0 : IsGalois L0 T
  gen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤
  lift : ∀ g : HE.GK K, ∃ e : TowerAutomorphismGroup L0 T, LiftsOnConstants (K := K) (p := p) e g

variable {L0 T}

def Eqv (PL : Set (ValuationSubring (HE.Cl K))) (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L) :
    Prop :=
  ∀ u ∈ PL, ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
    e (algebraMap L T y) = algebraMap L T y' → (y ∈ (x u).1 ↔ y' ∈ (x (HE.act g u)).1)

variable (L0 T)

def FrobeniusLiftPairs (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L) (u : ValuationSubring (HE.Cl K)) (n : ℕ) :
    Set (HE.GK K × TowerAutomorphismGroup L0 T) :=
  {q | HE.Fr p q.1 u n ∧ LiftsOnConstants (K := K) (p := p) q.2 q.1 ∧ ∃ V : ValuationSubring T, V ≠ ⊤ ∧
    (∀ y : L, algebraMap L T y ∈ V ↔ y ∈ (x u).1) ∧ ∀ t, q.2 t ∈ V ↔ t ∈ V}

def PlaceMapRelation (PL : Set (ValuationSubring (HE.Cl K))) (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L) :
    Set (HE.GK K × TowerAutomorphismGroup L0 T) :=
  {q | ∃ u ∈ PL, ∃ n : ℕ, q ∈ FrobeniusLiftPairs (K := K) (p := p) L0 T x u n}

def ArtinConditionForRelation (Rs : Subgroup (HE.GK K) → Set (HE.GK K × TowerAutomorphismGroup L0 T)) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) : Prop :=
  F0 ≤ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T ∧
  IsOpen ((F0.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : Subgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) :
    Set (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) ∧ F0.Normal ∧
  ∀ E' : Subgroup (TowerAutomorphismGroup L0 T), IsOpen (E' : Set (TowerAutomorphismGroup L0 T)) → ConstantFixingSubgroup₂ (K := K) (p := p) L0 T ≤ E' →
  ∀ G' : Subgroup (HE.GK K), (G' : Set (HE.GK K)) = {g | ∃ e ∈ E', LiftsOnConstants (K := K) (p := p) e g} →
  ∀ V : OpenKernelComplexRep E', ∃ rh : OpenKernelComplexRep G',
    (∀ q ∈ Rs G', ∀ hg : q.1 ∈ G', tr rh.r ⟨q.1, hg⟩ = trOn E' V.r q.2) ∧
    (NoInv V.r {z : E' | (z : TowerAutomorphismGroup L0 T) ∈ F0} → NoInv rh.r {h : G' | (h : HE.GK K) ∈ GeometricGaloisSubgroup₅ K p})

def ArtinConditionConstantRelation (R : Set (HE.GK K × TowerAutomorphismGroup L0 T)) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) : Prop :=
  ArtinConditionForRelation (K := K) (p := p) L0 T (fun _ => R) F0

def PrimitiveFrobeniusPairs (PL : Set (ValuationSubring (HE.Cl K))) (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L)
    (G' : Subgroup (HE.GK K)) : Set (HE.GK K × TowerAutomorphismGroup L0 T) :=
  {q | ∃ u ∈ PL, ∃ n : ℕ, q ∈ FrobeniusLiftPairs (K := K) (p := p) L0 T x u n ∧
    ∀ (h : HE.GK K) (m : ℕ), h ∈ G' → HE.Fr p h u m → n ≤ m}

def Out (PL : Set (ValuationSubring (HE.Cl K))) (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L) :
    Prop :=
  ∃ (pi : T →+* HE.Cl K) (om : HE.GK K →* TowerAutomorphismGroup L0 T), Continuous om ∧
    (∀ g, LiftsOnConstants (K := K) (p := p) (om g) g) ∧ (∀ g t, pi (om g t) = g (pi t)) ∧
    (∀ q ∈ PlaceMapRelation (K := K) (p := p) L0 T PL x, IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (om q.1) q.2) ∧
    ∀ u ∈ PL, ∀ y : L, y ∈ (x u).1 ↔ pi (algebraMap L T y) ∈ u

end Cap
end G
end PadicSections
