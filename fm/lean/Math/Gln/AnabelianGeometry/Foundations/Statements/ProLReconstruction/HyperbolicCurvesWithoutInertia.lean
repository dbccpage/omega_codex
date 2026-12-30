import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves

namespace PadicSections

def ProLAnabelianHyperbolic : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → l ≠ p →
  ∀ (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂] [Finite ka₂]
    [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ),
    Nat.card ka₁ = Nat.card ka₂ → B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    B.IsGenus ka₁ K₁ g₁ → B.IsGenus ka₂ K₂ g₂ →
    0 < 2 * g₁ - 2 + G.hcDegS S₁ → 0 < 2 * g₂ - 2 + G.hcDegS S₂ →
    ∀ al : G.hcGal ka₂ K₂ l S₂ ≃ₜ* G.hcGal ka₁ K₁ l S₁,
      (∀ (g : G.hcGal ka₂ K₂ l S₂) (j : ℕ), j ≤ 1 →
        (G.hcActsAs ka₂ K₂ l S₂ g j ↔ G.hcActsAs ka₁ K₁ l S₁ (al g) j)) →
      ∃ th : G.hcM ka₂ K₂ l S₂ ≃+* G.hcM ka₁ K₁ l S₁,
        ∀ (g : G.hcGal ka₂ K₂ l S₂) (x : G.hcM ka₂ K₂ l S₂), al g (th x) = th (g x)

end PadicSections
