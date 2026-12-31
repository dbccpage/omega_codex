import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.Main

noncomputable section

namespace PadicSections
namespace G
namespace ModelBaseChangeLemmas

open B HR TowerLiftExistence ModelTowerLift

def MarkedCurveBaseChange : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁ →
  ∃ (A₁ : Type) (_ : Field A₁) (_ : Algebra L₁ A₁) (io : twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S))
    (al₁ : towerGaloisGroup₂ (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃ₜ* F),
    IsHyperbolicCurveData (HR.kF (K := K) p) L₁ A₁ g S₁ ∧ IsInertiaMarking F c l S₁ al₁ ∧
    (∀ x : L₁, io (algebraMap L₁ _ x) = algebraMap L _ (jL x)) ∧
    (∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ ∃ y₁, io y₁ = y) ∧
    ∀ σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S), ∃ σ₁ : towerGaloisGroup₂ (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁),
      (∀ y₁, io (σ₁ y₁) = σ (io y₁)) ∧ al₁ σ₁ = al σ

def ModelTowerAutExtends : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁ →
  ∀ (A₁ : Type) (_ : Field A₁) (_ : Algebra L₁ A₁) (io : twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S)),
    (∀ x : L₁, io (algebraMap L₁ _ x) = algebraMap L _ (jL x)) →
    (∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ ∃ y₁, io y₁ = y) →
  ∀ (ps : twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃+* twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁)) (ta : HE.GK K),
    (∀ x : L₁, ∃ y : L₁, ps (algebraMap L₁ _ x) = algebraMap L₁ _ y) →
    (∀ x : L₁, ∃ y : L₁, ps.symm (algebraMap L₁ _ x) = algebraMap L₁ _ y) →
    (∀ a : HR.kF (K := K) p, io (ps (algebraMap L₁ _ (algebraMap _ L₁ a))) =
      algebraMap L _ (algebraMap (HE.Cl K) L (ta (a : HE.Cl K)))) →
  ∃ th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S), (∀ y₁, th (io y₁) = io (ps y₁)) ∧
    (∀ x : HE.Cl K, th (algebraMap L _ (algebraMap _ L x)) = algebraMap L _ (algebraMap _ L (ta x))) ∧
    (∀ x : L, ∃ y : L, th (algebraMap L _ x) = algebraMap L _ y) ∧
    (∀ x : L, ∃ y : L, th.symm (algebraMap L _ x) = algebraMap L _ y)

def ModelTowerRealizesKernel : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁ →
  ∀ (A₁ : Type) (_ : Field A₁) (_ : Algebra L₁ A₁) (io : twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S)),
    (∀ x : L₁, io (algebraMap L₁ _ x) = algebraMap L _ (jL x)) →
    (∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ ∃ y₁, io y₁ = y) →
  ∀ al₁ : towerGaloisGroup₂ (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃ₜ* F,
    IsHyperbolicCurveData (HR.kF (K := K) p) L₁ A₁ g S₁ → IsInertiaMarking F c l S₁ al₁ →
    (∀ σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S), ∃ σ₁ : towerGaloisGroup₂ (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁),
      (∀ y₁, io (σ₁ y₁) = σ (io y₁)) ∧ al₁ σ₁ = al σ) →
  ∃ B3 : Set (ValuationSubring K), B3.Finite ∧ ∀ u ∈ PL, HE.below u ∉ B3 →
    (∀ x ∈ π.ker, ∃ ps : twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃+* twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁),
      (∀ a : HR.kF (K := K) p, ps (algebraMap L₁ _ (algebraMap _ L₁ a)) = algebraMap L₁ _ (algebraMap _ L₁ a)) ∧
      (∀ y : L₁, ∃ z : L₁, ps (algebraMap L₁ _ y) = algebraMap L₁ _ z) ∧
      (∀ y : L₁, ∃ z : L₁, ps.symm (algebraMap L₁ _ y) = algebraMap L₁ _ z) ∧
      MarkingIntertwinesConj F l S₁ ps al₁ x) ∧
    ∃ (d : ℕ) (e : E), HE.DegIs p u d ∧ HE.Fr p (π e) u d ∧
      ∃ ph : twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃+* twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁), twFrob (p ^ d) ph ∧ MarkingIntertwinesConj F l S₁ ph al₁ e

end ModelBaseChangeLemmas
end G
end PadicSections
