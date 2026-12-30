import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SheafStatement

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def IsTripodSheafRepresentation (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Fintype F] {k' : Type} [Field k']
    (e : AlgebraicClosure F ≃+* k') (ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l))
    {E : Type} [Field E] [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (rh : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ ps₁ ps₂, FsPi l (Nat.card F) ps₁ → FsPi l (Nat.card F) ps₂ →
    rh (ps₁ * ps₂) = rh ps₁ * rh ps₂) ∧
  (∀ ps, FsPi l (Nat.card F) ps → ∀ i k, IsPadicIntIntegral l ((rh ps : Matrix (Fin 2) (Fin 2) E) i k)) ∧
  (∀ m : ℕ, ∃ X : Set (MarkedLineTower l (a0 k')), X.Finite ∧ ∀ ps, FsPi l (Nat.card F) ps →
    (∀ x ∈ X, ps x = x) →
    ∀ i k, IsPadicIntIntegral l (((rh ps : Matrix (Fin 2) (Fin 2) E) i k - (1 : Matrix (Fin 2) (Fin 2) E) i k) /
      (l : E) ^ m)) ∧
  ∀ ps, FsPi l (Nat.card F) ps → ∀ d : ℕ, 1 ≤ d → ActsAsPowOnConstants l (a0 k') (Nat.card F ^ d) ps →
  ∀ y : k', y ≠ 0 → y ≠ 1 →
  ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
    twOverSet k' (RatFunc k') {V | OverPt (some y) V} _ W.1 → (∀ x, ps x ∈ W.1 ↔ x ∈ W.1) →
    ∀ m : ℕ, 1 ≤ m →
      j (Matrix.trace ((rh ps ^ m : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)) =
        -KummerFamilyCharacterSum ch₀ ch₁ chₜ ((Nat.card F ^ d) ^ m) (e.symm y)

end FiniteSupportSections
end G
end PadicSections
