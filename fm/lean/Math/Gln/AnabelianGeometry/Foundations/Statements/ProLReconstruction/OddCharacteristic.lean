import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections

def ProLAnabelianOddChar : Prop :=
  ∀ (p l : ℕ), p.Prime → p ≠ 2 → l.Prime → l ≠ p →
  ∀ (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂] [Finite ka₂]
    [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    Nat.card ka₁ = Nat.card ka₂ → B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    ∀ al : G.Gal ka₂ K₂ l ≃ₜ* G.Gal ka₁ K₁ l,
      (∀ (g : G.Gal ka₂ K₂ l) (j : ℕ), j ≤ 1 →
        (G.ActsAs ka₂ K₂ l g j ↔ G.ActsAs ka₁ K₁ l (al g) j)) →
      ∃ th : G.M ka₂ K₂ l ≃+* G.M ka₁ K₁ l,
        ∀ (g : G.Gal ka₂ K₂ l) (x : G.M ka₂ K₂ l), al g (th x) = th (g x)

end PadicSections
