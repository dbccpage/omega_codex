import Mathlib

namespace PadicSections.G.ParallelogramLawQuadraticMap

def ParallelogramLawImpliesQuadratic : Prop :=
  ∀ (H : Type) [AddCommGroup H] (q : H → ℤ), (∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) →
    ∃ Q : QuadraticMap ℤ H ℤ, ∀ x, Q x = q x

end PadicSections.G.ParallelogramLawQuadraticMap
