import Gln.GaussianModel.FiniteCovers.GenericPrime.Fibre.Defs
import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkedCombs
import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Isolation Set Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (c : Comb)

structure IsMark (R ε : ℝ) (m : Mark P) : Prop where
  bar (z) : bar c.b (m.y z) = m.y z
  bdl (z t) : Bdl (m.y z t) ∧ ht (m.y z t) ≤ 1
  mean {z} : c.profile z ≠ 0 → |(m.y z).mean| ≤ toleranceBound c.b
  norm (z) : ‖m.y z‖ ≤ 2
  cheap (i) : NearBoundedHeightFlag R ε (cellFlag (P.K (2 * c.b + 2)) (c.tooth i) m.y)

structure IsTest (i : Fin c.J) (p : Nat.Primes) (T : Finset Nat.Primes) (A : Set Z) (h δ ε x y : ℝ) (m m' : Mark P) (τ : Z → L.SubspaceFlag) : Prop where
  stepwise : Stepwise τ
  light (z) : Light P c.b 1 (τ z)
  mean (z) : (τ z).mean ≤ δ
  norm (z) : ‖τ z‖ ^ 2 ≤ y + δ
  cheap : P.IsTest (2 * c.b + 2) h (c.ξ i + log p) c.ℓ ε fun z => onFibre P (2 * c.b + 2) (τ z)
  silent : ∀ q ∈ P.good, q ∉ T → ∀ θ z, IsConj (P.cls q) θ → c.profile z ≠ 0 → Z.pos (z * θ) - log p ∈ c.interval i →
    ∀ k ∈ ({m, m'} : Set _), ∀ t, ∃ κ ≥ -δ, Meets P (ind (k.y z t)) (τ (z * θ)) κ ε
  marks {z} : Z.pos z ∈ c.interval i → ‖m.y z‖ ^ 2 ≤ x + y + δ ∧ ‖m'.y z‖ ^ 2 ≤ x + δ ∧ x - δ ≤ pair (m.y z) (m'.y z)
  next {z} : Z.pos z ∈ c.interval i → ∀ θ ∈ A, ∃ κ ≥ -δ, Meets P (m'.y z) (τ (z * θ)) κ ε
  audible {z} : Z.pos z ∈ c.interval i → ∀ θ ∈ A, ∃ κ ≤ δ - y, Meets P (m.y z) (τ (z * θ)) κ ε
  gates : ∃ e : Z → Z → Prop × Prop, ∀ z z₀, Z.pos z ∈ c.interval i → Z.pos z₀ ∈ c.interval i → ∀ θ ∈ A, ∀ θ₀ ∈ A, e z θ = e z₀ θ₀ →
    ∃ γ ∈ P.Gate, ∀ t, dist (γ • m.y z₀ t) (m.y z t) ≤ ε ∧ dist (γ • τ (z₀ * θ₀) t) (τ (z * θ) t) ≤ ε

end FiniteCoverTheory.Generic
