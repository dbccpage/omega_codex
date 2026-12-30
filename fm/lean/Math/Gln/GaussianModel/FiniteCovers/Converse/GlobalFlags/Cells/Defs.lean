import Gln.GaussianModel.FiniteCovers.Converse.NumberFieldTower

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' Y : Flow}

structure IsCells (E : (Y → ℝ) → ℝ≥0∞) (a b k : ℝ) {I : Type} [Fintype I] (U : I → Set Y) : Prop
    extends IsFine (Y.pos ⁻¹' Icc a b) (exp (2 * k)) U where
  subset (i) : U i ⊆ Y.pos ⁻¹' Ioo a b
  small (i) : ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ exp (-k)
  energy_le : ∑ i, E (constIndicatorProfile 1 (U i)) ≤ .ofReal (k ^ 4 * exp b)

structure Scene.IsCompositum (S : Scene L Z) (q : Onto Z Z') (j : ℕ) (H : Subgroup GalQ) (r : Onto Z Y) : Prop where
  lie : Y.Lie
  real (t) : r (Z.real t) = Y.real t
  near {u} : dist (r u) 1 < 1 → dist (q u) 1 ≤ j * dist (r u) 1 ∧ S.T.galois u ∈ H
  good {p : Nat.Primes} : j < p → ∀ u ∈ S.T.inertia p, r u = 1
  cells {a b k : ℝ} : b - a ∈ Icc (1 : ℝ) j → j ≤ k → ∃ (I : Type) (_ : Fintype I) (U : I → Set Y), IsCells (fun ψ => S.c.energy (ψ ∘ r)) a b k U

class Scene.HasCells (S : Scene L Z) : Prop where
  out {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∀ᶠ j : ℕ in atTop, ∀ H, Tame j H → ∃ (Y : Flow) (r : Onto Z Y), S.IsCompositum q j H r

end FiniteCoverTheory.Converse
