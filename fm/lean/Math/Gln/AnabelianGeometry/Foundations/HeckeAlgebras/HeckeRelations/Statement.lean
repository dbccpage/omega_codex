import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AutomorphicFunction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def HeckeEigenvalueRelations : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (R : Type) [CommRing R] (t : B.HPlace ka K → R)
    (E F : B.HDiv ka K), 0 ≤ E → 0 ≤ F →
    laW (1 : R) t E * laW 1 t F =
      ∑ᶠ (A : B.HDiv ka K) (_ : 0 ≤ A ∧ A ≤ E ∧ A ≤ F), (Nat.card ka : R) ^ A.deg.toNat * laW 1 t (E + F - 2 • A)

def RepartitionQuotientCard : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    (∀ V : B.HPlace ka K, ∃ t, B.IsUnif V t) →
    ∀ (D E : B.HDiv ka K) (R : Finset (B.HPlace ka K → K)), 0 ≤ E → (∀ r ∈ R, r ∈ PadicSections.K.RrA D) →
      (∀ η ∈ PadicSections.K.RrA D, ∃! r, r ∈ R ∧ η - r ∈ PadicSections.K.RrA (D - E)) → R.card = Nat.card ka ^ E.deg.toNat

def RepartitionCharacterSum : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ) [Fact l.Prime] (g : ℤ)
    (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka) (ψ : AddChar ka (EllAdicAlgClosure l)), WeilDifferentialData ka K g K0 om → ψ ≠ 1 →
    ∀ (D E : B.HDiv ka K) (R : Finset (B.HPlace ka K → K)), 0 ≤ E → (∀ r ∈ R, r ∈ PadicSections.K.RrA D) →
      (∀ η ∈ PadicSections.K.RrA D, ∃! r, r ∈ R ∧ η - r ∈ PadicSections.K.RrA (D - E)) →
      ∀ a : K, a ∈ B.LSp (K0 - (D - E)) →
        ∑ r ∈ R, ψ (om (a • r)) = if a ∈ B.LSp (K0 - D) then (R.card : EllAdicAlgClosure l) else 0

def HeckeIdentityReduction : Prop := HeckeEigenvalueRelations → RepartitionQuotientCard → RepartitionCharacterSum → WhittakerDataHeckeProperty

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
