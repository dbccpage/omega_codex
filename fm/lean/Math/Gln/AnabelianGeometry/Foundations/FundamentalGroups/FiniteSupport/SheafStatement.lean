import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.GoodCharacters
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def a0 (k' : Type) [Field k'] : Fin 3 → Option k' := ![some 0, some 1, none]

def FsPi {k' : Type} [Field k'] (l Q : ℕ) (ps : MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) : Prop :=
  FixesLineCoordinate l (a0 k') ps ∧ ∀ c : k', c ^ Q = c → ps (cM l (a0 k') c) = cM l (a0 k') c

def trSqDet {E : Type} [Field E] (A : Matrix.GeneralLinearGroup (Fin 2) E) : E :=
  (Matrix.trace (A : Matrix (Fin 2) (Fin 2) E)) ^ 2 / Matrix.det (A : Matrix (Fin 2) (Fin 2) E)

def IsIntegralTowerRepresentation (l p Q : ℕ) [Fact l.Prime] (v : Valuation (EllAdicAlgClosure l) NNReal) {k' : Type} [Field k']
    {E : Type} [Field E] [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (rh : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ ps₁ ps₂, FsPi l Q ps₁ → FsPi l Q ps₂ → rh (ps₁ * ps₂) = rh ps₁ * rh ps₂) ∧
  (∀ ps, FsPi l Q ps → ∀ i k, IsPadicIntIntegral l ((rh ps : Matrix (Fin 2) (Fin 2) E) i k)) ∧
  (∀ m : ℕ, ∃ X : Set (MarkedLineTower l (a0 k')), X.Finite ∧ ∀ ps, FsPi l Q ps → (∀ x ∈ X, ps x = x) →
    ∀ i k, IsPadicIntIntegral l (((rh ps : Matrix (Fin 2) (Fin 2) E) i k - (1 : Matrix (Fin 2) (Fin 2) E) i k) /
      (l : E) ^ m)) ∧
  (∃ Z : Set k', Z.Finite ∧
    ∀ ps, FsPi l Q ps → ∀ d : ℕ, 1 ≤ d → ActsAsPowOnConstants l (a0 k') (p ^ d) ps →
    ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
      (∀ x, ps x ∈ W.1 ↔ x ∈ W.1) →
      (∀ y : k', y ∉ Z → y ≠ 0 → y ≠ 1 → twOverSet k' (RatFunc k') {V | OverPt (some y) V} _ W.1 →
        v (j (trSqDet (rh ps)) * (p : EllAdicAlgClosure l) ^ d) = 1) ∧
      (twOverSet k' (RatFunc k') (ptS (a0 k')) _ W.1 →
        v (j (trSqDet (rh ps)) * (p : EllAdicAlgClosure l) ^ d) ≠ 1)) ∧
  ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
    twOverSet k' (RatFunc k') (ptS (a0 k')) _ W.1 →
    ∀ σ ∈ twStab W, ∃ r : ℕ, rh (σ : MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) ^ (l ^ r) = 1

def ExistsTowerSheafRepresentation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → (l = 2 ∨ p % l = 1 ∨ p % l = l - 1) →
  ∀ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1 →
  ∀ (k' : Type) [Field k'] [CharP k' p] [IsAlgClosed k'], (∀ c : k', ∃ n : ℕ, 1 ≤ n ∧ c ^ (p ^ n) = c) →
  ∃ (D : ℕ) (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (rh : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → Matrix.GeneralLinearGroup (Fin 2) E),
    1 ≤ D ∧ IsIntegralTowerRepresentation l p (p ^ D) v j rh

end FiniteSupportSections
end G
end PadicSections
