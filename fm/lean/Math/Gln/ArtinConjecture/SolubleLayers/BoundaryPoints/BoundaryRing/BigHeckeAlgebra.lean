import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Defs

namespace ArtinSoluble.D

variable {p : ℕ} [Fact p.Prime] {D : Fields p} {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

structure Big (Y : Data D) (B : P.Boundary p C) extends BoundaryPointRing.Over Y.𝕋W B where
  isDomain : IsDomain Y.𝕋W
  consts : ∀ a : Y.O, ∃ w : W, (w : C) = algebraMap (PadicAlgCl p) C (algebraMap _ _ a) ∧
    algebraMap Y.𝕋 _ (algebraMap _ _ a) = str (.C w)
  idx : Fin Y.n ≃ Fin e
  vars : ∀ i, str (.X (idx i)) = algebraMap Y.𝕋 _ (Y.wt (.X i))
  lift : ∀ x : Y.Pt, (∀ i, ∃ n : ℕ, (1 + x (Y.wt (.X i))) ^ p ^ n = 1) →
    ∃ y : Y.𝕋W →+* C, (∀ w, y (str (.C w)) = w) ∧ ∀ a, y (algebraMap _ _ a) = algebraMap _ C (x a)
  axis : ∀ s : Seq Y, s.Monomial → ∀ j i, ∃ n : ℕ, (1 + s.x j (Y.wt (.X i))) ^ p ^ n = 1

end ArtinSoluble.D
