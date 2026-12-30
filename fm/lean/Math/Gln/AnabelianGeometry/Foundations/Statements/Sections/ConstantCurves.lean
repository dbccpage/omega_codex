import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.BirationalForm

noncomputable section

namespace PadicSections
namespace G
namespace ConstantCurveSections

open B HR SecGH

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A]

abbrev constantsToIntermediateField (T : IntermediateField L A) : kF (K := K) p →+* T :=
  (algebraMap L T).comp (algebraMap (kF (K := K) p) L)

def IsClosedUnderCuspFreeTowers (l : ℕ) (T : IntermediateField L A) : Prop :=
  ∀ L' : IntermediateField L A, L' ≤ T → FiniteDimensional L L' →
    letI := GenRigAlg (kF (K := K) p) L A L'
    ∀ y ∈ twT (kF (K := K) p) L' A l (∅ : Set (HPlace (kF (K := K) p) L')), (y : A) ∈ T

def HasLocalFrobeniusProperValuation (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (PL : Set (ValuationSubring (HE.Cl K))) :
    Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g₀ : HE.GK K, HE.Fr p g₀ u d ∧
    ∃ V : ValuationSubring T, V ≠ ⊤ ∧ (∀ x, constantsToIntermediateField (K := K) (p := p) T x ∈ V) ∧ ∀ y, s g₀ y ∈ V ↔ y ∈ V

def HomTHyps (l g : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] {n : ℕ}
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ B.IsFunField ka K ∧ IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
  IsGalois L T ∧ twT (kF (K := K) p) L A l (Set.range S) ≤ T ∧ IsClosedUnderCuspFreeTowers (K := K) (p := p) l T ∧
  (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) ∧
  (∀ g₁ (x y : kF (K := K) p), (y : HE.Cl K) = g₁ (x : HE.Cl K) → s g₁ (constantsToIntermediateField (K := K) (p := p) T x) = constantsToIntermediateField (K := K) (p := p) T y) ∧
  (∀ g₁ (y : L), ∃ y' : L, s g₁ (algebraMap L T y) = algebraMap L T y') ∧
  (∀ x : T, IsOpen {g₁ : HE.GK K | s g₁ x = x}) ∧
  IsDensePlaceSet p PL ∧ HasLocalFrobeniusProperValuation (K := K) (p := p) T s PL

def KeptPlaceResidueMap (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) : Prop :=
  ∃ W : ValuationSubring T, (∀ x, constantsToIntermediateField (K := K) (p := p) T x ∈ W) ∧ (∀ g₁ y, s g₁ y ∈ W ↔ y ∈ W) ∧
    ∃ ev : W →+* HE.Cl K, RingHom.ker ev = IsLocalRing.maximalIdeal W ∧
      ∀ g₁ (w w' : W), (w' : T) = s g₁ (w : T) → ev w' = g₁ (ev w)

def TowerSectionKeptPlace : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    HomTHyps (K := K) (p := p) l g ka S T s PL → KeptPlaceResidueMap (K := K) (p := p) T s

def CuspFreeSectionKeptPlace : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin 0 → HPlace (kF (K := K) p) L) (s : HE.GK K →
      (twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → l.Prime → p ≠ l → B.IsFunField ka K → IsHyperbolicCurveData (kF (K := K) p) L A g S →
    (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) →
    (∀ g₁ (x y : kF (K := K) p), (y : HE.Cl K) = g₁ (x : HE.Cl K) →
      s g₁ (constantsToIntermediateField (K := K) (p := p) _ x) = constantsToIntermediateField (K := K) (p := p) _ y) →
    (∀ g₁ (y : L), ∃ y' : L, s g₁ (algebraMap L _ y) = algebraMap L _ y') →
    (∀ x, IsOpen {g₁ : HE.GK K | s g₁ x = x}) →
    IsDensePlaceSet p PL → HasLocalFrobeniusProperValuation (K := K) (p := p) _ s PL →
      KeptPlaceResidueMap (K := K) (p := p) (twT (kF (K := K) p) L A l (Set.range S)) s

def StL (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (L' : IntermediateField L A) : Prop :=
  L' ≤ T ∧ FiniteDimensional L L' ∧ IsGalois L L' ∧
  (∀ g₁ (x : T), (x : A) ∈ L' → ((s g₁ x : T) : A) ∈ L') ∧
  letI := GenRigAlg (kF (K := K) p) L A L'
  ∃ g' : ℕ, 2 ≤ g' ∧ B.IsGenus (kF (K := K) p) L' (g' : ℤ)

def HasKeptValuationOnLayer (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (L' : IntermediateField L A) : Prop :=
  ∃ V : ValuationSubring T, V ≠ ⊤ ∧ (∀ x, constantsToIntermediateField (K := K) (p := p) T x ∈ V) ∧
    ∀ g₁ (x : T), (x : A) ∈ L' → (s g₁ x ∈ V ↔ x ∈ V)

def KeptPlaceOfAllStableLayers : Prop :=
  CuspFreeSectionKeptPlace →
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    HomTHyps (K := K) (p := p) l g ka S T s PL → (∀ L', StL (K := K) (p := p) T s L' → HasKeptValuationOnLayer (K := K) (p := p) T s L') → KeptPlaceResidueMap (K := K) (p := p) T s

def KeptPlaceOfStableLayerWithout : Prop :=
  CuspFreeSectionKeptPlace →
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    HomTHyps (K := K) (p := p) l g ka S T s PL → ∀ L0, StL (K := K) (p := p) T s L0 → ¬ HasKeptValuationOnLayer (K := K) (p := p) T s L0 → KeptPlaceResidueMap (K := K) (p := p) T s

theorem towerSectionKeptPlace_of_cuspFree (h0 : CuspFreeSectionKeptPlace) (hA : KeptPlaceOfAllStableLayers) (hB : KeptPlaceOfStableLayerWithout) : TowerSectionKeptPlace := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ n S T s PL hy
  by_cases hc : ∀ L', StL (K := K) (p := p) T s L' → HasKeptValuationOnLayer (K := K) (p := p) T s L'
  · exact hA h0 p l g ka K L A n S T s PL hy hc
  · push Not at hc
    obtain ⟨L0, h1, h2⟩ := hc
    exact hB h0 p l g ka K L A n S T s PL hy L0 h1 h2

end ConstantCurveSections
end G
end PadicSections
