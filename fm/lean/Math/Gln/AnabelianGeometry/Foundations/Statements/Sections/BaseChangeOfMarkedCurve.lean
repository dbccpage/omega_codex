import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.DescentOfMarkedCurve

noncomputable section

namespace PadicSections
namespace G
namespace SecGcBC0

open ProSigmaTower ProSigmaTower.CurveModelDescent B HR ModelTowerLift

def MarkedCurveBaseChange : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), IsHyperbolicCurveData (HE.Cl K) L A g S → IsInertiaMarking F c l S al →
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

end SecGcBC0
end G
end PadicSections
