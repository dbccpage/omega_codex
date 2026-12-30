import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Statement


noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def IdeleDivisorProperties : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    IsBasicWhittakerData d → (∀ (x : Ide ka K) (D : B.HDiv ka K), IsIdDiv x D → ideleDivisor₂ x = D ∧ ideleDivisor₂ x⁻¹ = -D) ∧
      (∀ x y : Ide ka K, (ideleDivisor₂ (x * y)).deg = (ideleDivisor₂ x).deg + (ideleDivisor₂ y).deg) ∧
      (ideleDivisor₂ (basePointIdele d)).deg = 1 ∧
      ∀ M : B.HDiv ka K, ∀ h ∈ principalMulCongruenceIdeles ka K M, (ideleDivisor₂ h).deg = 0

def IdeleBallFunctionInvariant : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    IsBasicWhittakerData d → ∀ M : B.HDiv ka K, 0 ≤ M → (∀ V, M V ≤ 1) →
      ∀ x : Ide ka K, ∀ h ∈ principalMulCongruenceIdeles ka K M, ideleBallFunction d M (x * h) = ideleBallFunction d M x

def RayClassQuotientFinite : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    IsBasicWhittakerData d → ∀ M : B.HDiv ka K, 0 ≤ M → Finite (Ide ka K ⧸ (principalMulCongruenceIdeles ka K M ⊔ Subgroup.zpowers (basePointIdele d)))

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
