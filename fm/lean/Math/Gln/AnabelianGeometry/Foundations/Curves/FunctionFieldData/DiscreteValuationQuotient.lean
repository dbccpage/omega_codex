import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

def HasDVR (X : FrobeniusLevelData) : Prop :=
  ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (π : W),
    Irreducible π ∧ ∃ e : TruncatedWittModel.PowerQuotientRing W π X.κ ≃+* X.Wk, e (Ideal.Quotient.mk _ π) = X.pk

def LevelSubmoduleStatementDVR : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → X.HasDVR → ∀ n0 x0, X.Good n0 x0 → ∀ n : ℕ, 1 ≤ n →
  ∀ E' : Submodule X.Wk (Fin n → X.A), (∀ m ∈ E', ∀ c, m c ∈ X.LevelThetaFixedPoints n0 x0) →
    (∀ l : List ℕ, (∀ i ∈ l, i < X.q ^ n0) → ∀ m ∈ E',
      (fun c => X.ThetaOperator₂ n0 x0 (x0 X.ist) (l.foldr (fun i a => X.ThetaOperator₂ n0 x0 i a) (m c))) ∈ E') →
  ∃ Is : Set (X.DeP → Fin n → X.Wk),
    (∀ i ∈ Is, ∀ et ∈ X.NN n0 x0, X.galoisSumAction i et ∈ E') ∧
    ∀ m ∈ E', ∃ D : Polynomial X.Wk, X.NzP D ∧
      (fun c => X.EvalAtCoordinate D * m c) ∈ AddSubmonoid.closure {z | ∃ i ∈ Is, ∃ a, z = X.galoisSumAction i a}

def StableSubmoduleGenerationDVR : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → X.HasDVR → ∀ n0 x0, X.Good n0 x0 → ∀ n : ℕ, 1 ≤ n →
  ∀ M : Submodule X.Wk (Fin n → X.A), (∀ m ∈ M, (fun c => X.Dt.y * m c) ∈ M) →
    (∀ m ∈ M, (fun c => X.ThetaOperator₂ n0 x0 0 (m c)) ∈ M) →
    ∀ m ∈ M, ∃ D : Polynomial X.Wk, X.NzP D ∧
      (fun c => X.EvalAtCoordinate D * m c) ∈ AddSubmonoid.closure {z | ∃ i : X.DeP → Fin n → X.Wk,
        (∀ a, ∃ D' : Polynomial X.Wk, X.NzP D' ∧ (fun c => X.EvalAtCoordinate D' * X.galoisSumAction i a c) ∈ M) ∧
        ∃ a, z = X.galoisSumAction i a}

def GenerationAbsorptionImplication : Prop := StableSubmoduleGenerationDVR → FiniteThetaAbsorption → LevelSubmoduleStatementDVR

end FrobeniusLevelData
end Hzk
end G
end PadicSections
