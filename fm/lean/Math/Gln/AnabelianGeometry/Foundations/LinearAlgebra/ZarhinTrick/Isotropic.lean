import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.PairSpace

namespace PadicSections.G.IsotropicAction

open Matrix PadicSections.G.SkewFormOrthogonal PadicSections.G.MatrixActionLinear PadicSections.G.BilinearActionGram PadicSections.G.IsotropicSubspaceForm

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem tt_act (I : Matrix (Fin 4) (Fin 4) F) (hI : I.transpose * I = -1) (w : Fin 4 → n → F) :
    matrixQuadrupleAction I.transpose (matrixQuadrupleAction I w) = -w := by
  rw [matrixQuadrupleAction_mul, hI, matrixQuadrupleAction_neg_one]

theorem iso (Ψ : Matrix n n F) (hΨ : Ψ.transpose = -Ψ) (I : Matrix (Fin 4) (Fin 4) F)
    (hI : I.transpose * I = -1) (W : Submodule F (n → F)) (z z' : (Fin 4 → n → F) × (Fin 4 → n → F))
    (hz : z ∈ ZarhinPairSpace Ψ I W) (hz' : z' ∈ ZarhinPairSpace Ψ I W) : QuadruplePairForm Ψ z' z = 0 := by
  obtain ⟨x', hx', y', hy', rfl⟩ := hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz'
  rw [pairForm_add_actL_sub, tt_act I hI]
  apply Finset.sum_eq_zero
  intro a _
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  exact iso_pt Ψ hΨ W (x a) (x' a) (y a) (y' a) (hx a) (hx' a) (hy a) (hy' a)

end PadicSections.G.IsotropicAction
