import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.TorsionAction
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
open ThetaGeometricPoints NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : Fld} (E : ℚ → Qb) (θ : RationalVectorPair n → Qb)
    (Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, Acts E θ g.1 N U ∧ ∀ a : RationalVectorPair n, N • a ∈ ThetaAlgebraization.IntegralVectors₂ n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset Qb, ∀ g : Gal M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure Iso {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n') (N : ℕ) : Prop where
  lin : ∀ i, Lin₂ Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, sy (φ i a) (φ i b) = sy a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ n, N • φ i a ∈ ThetaAlgebraization.IntegralVectors₂ n'

variable {k M : Fld} {e : Qb →+* ℂ} {E : ℚ → Qb}
end ConjugateThetaModels
