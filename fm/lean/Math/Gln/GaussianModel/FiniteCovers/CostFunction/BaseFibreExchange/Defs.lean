import Gln.GaussianModel.FiniteCovers.Probes.Basic
import Gln.GaussianModel.FiniteCovers.Square.Basic

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Probes Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

abbrev onStrip (w : ℕ) (h ξ ℓ : ℝ) (y : Z → L.SubspaceFlag) := cellFlag (P.K w) (strip h ξ ℓ) y

structure Sloped (s : ℝ) (A : L.Sub Unit) : Prop where
  rat : P.Rat A
  off : P.IsSubspaceOfW A
  bdl : Bdl A
  h1 : h1 ⊥ A s = 0

def IsTest (w : ℕ) (h ξ ℓ ε : ℝ) (τ : Z → L.SubspaceFlag) : Prop := ∃ τ', dist (P.onStrip w h ξ ℓ τ) τ' ≤ ε ∧
  ∀ t, Bdl (τ' t).1 ∧ ht (τ' t).1 ≤ comass (strip h ξ ℓ : Z → ℝ) * (1 - rk (τ' t) + ℓ + ε)

end FiniteCoverTheory.Plane
