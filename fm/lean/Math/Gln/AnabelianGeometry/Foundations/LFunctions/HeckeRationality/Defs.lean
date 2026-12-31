import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ExistsDivisorDegreeOne : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    ∃ D : B.HDiv ka K, D.deg = 1

def effectiveDivisorCount (ka K : Type) [Field ka] [Field K] [Algebra ka K] (j : ℤ) : ℕ :=
  {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j}.ncard

def ZetaRationalityFunctionalEquation : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0 om →
    0 ≤ g ∧ ∃ a : ℕ → ℤ,
      (∀ n : ℕ, a n = (effectiveDivisorCount ka K n : ℤ) - ((Nat.card ka : ℤ) + 1) * effectiveDivisorCount ka K ((n : ℤ) - 1) +
        (Nat.card ka : ℤ) * effectiveDivisorCount ka K ((n : ℤ) - 2)) ∧
      a 0 = 1 ∧ (∀ n : ℕ, 2 * g < n → a n = 0) ∧
      ∀ n : ℕ, (n : ℤ) ≤ 2 * g →
        (Nat.card ka : ℤ) ^ g.toNat * a n = (Nat.card ka : ℤ) ^ n * a (2 * g - n).toNat

end FunctionFieldLFunctionRoots
end G
end PadicSections
