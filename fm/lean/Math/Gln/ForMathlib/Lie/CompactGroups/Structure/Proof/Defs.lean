import Gln.ForMathlib.Operators.QuantumControl.LieAlgebra.Defs
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open scoped RealInnerProductSpace

namespace Science.CompactGroups

attribute [local instance 100] LieRing.ofAssociativeRing in
def lieAlgebra {G n : Type*} [Group G] [Fintype n] [DecidableEq n] (σ : G →* Matrix n n ℝ) (H : Subgroup G) :
    LieSubalgebra ℝ (Matrix n n ℝ) :=
  .lieSpan ℝ _ (QuantumControl.lieAlgebraOf (H.toSubmonoid.map σ))

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

structure IsInvariantBracket (br : L →L[ℝ] L →L[ℝ] L) : Prop where
  anti : ∀ x y, br x y = -br y x
  jacobi : ∀ x y z, br x (br y z) = br (br x y) z + br y (br x z)
  skew : ∀ x y z, ⟪br x y, z⟫ = -⟪y, br x z⟫

structure IsCenterlessProjection (br : L →L[ℝ] L →L[ℝ] L) (P : L →L[ℝ] L) : Prop where
  symm : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫
  idem : ∀ x, P (P x) = P x
  closed : ∀ x y, P (br (P x) (P y)) = br (P x) (P y)
  center : ∀ z, P z = z → (∀ y, br z (P y) = 0) → z = 0

structure IsAdjointAction {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (br : L →L[ℝ] L →L[ℝ] L) (a : Γ →* (L →L[ℝ] L)) :
    Prop where
  continuous : Continuous a
  adjoint : ∀ g x y, ⟪a g x, y⟫ = ⟪x, a g⁻¹ y⟫
  map : ∀ g x y, a g (br x y) = br (a g x) (a g y)
  curve : ∀ n, ∃ u : ℝ → Γ, u 0 = 1 ∧ HasDerivAt (fun t => a (u t)) (br n) 0 ∧ HasDerivAt (fun t => a (u t)⁻¹) (-br n) 0

end Science.CompactGroups
