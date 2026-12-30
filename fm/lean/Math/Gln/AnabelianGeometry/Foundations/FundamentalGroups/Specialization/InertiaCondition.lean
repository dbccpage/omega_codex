import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def InO (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] (l : ℕ) {n : ℕ}
    (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁) : Prop :=
  ∀ w : ValuationSubring (twT k₁ L A l (Set.range S)),
    (∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ w ↔ c ∈ O) →
    ∀ σ : towerGaloisGroup₂ k₁ L A l (Set.range S), (∀ y, σ y ∈ w ↔ y ∈ w) → (∀ y ∈ w, w.valuation (σ y - y) < 1) →
      σ = 1 ∨ ∃ W : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L (Set.range S) _ W.1 ∧ σ ∈ twStab W


end HR
end G
end PadicSections
