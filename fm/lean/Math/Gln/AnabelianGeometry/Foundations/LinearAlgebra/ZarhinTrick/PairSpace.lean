import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.DoubleOrthogonal
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.QuadrupleAction
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.GramMatrix

namespace PadicSections.G.IsotropicSubspaceForm

open Matrix PadicSections.G.SkewFormOrthogonal PadicSections.G.MatrixActionLinear PadicSections.G.BilinearActionGram

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

def ZarhinPairSpace (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F)) :
    Set ((Fin 4 → n → F) × (Fin 4 → n → F)) :=
  {z | ∃ x, (∀ i, x i ∈ W) ∧ ∃ y, (∀ i, ∀ w ∈ W, w ⬝ᵥ Ψ.mulVec (y i) = 0) ∧
    z = (x + y, matrixQuadrupleAction I (x - y))}

def QuadruplePairForm (Ψ : Matrix n n F) (z z' : (Fin 4 → n → F) × (Fin 4 → n → F)) : F :=
  ∑ i, (z.1 i ⬝ᵥ Ψ.mulVec (z'.1 i) + z.2 i ⬝ᵥ Ψ.mulVec (z'.2 i))

omit [DecidableEq n] in
theorem pairForm_add_actL_sub (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (x y u v : Fin 4 → n → F) :
    QuadruplePairForm Ψ (x + y, matrixQuadrupleAction I (x - y)) (u, v) =
      ∑ a, ((x a + y a) ⬝ᵥ Ψ.mulVec (u a) + (x a - y a) ⬝ᵥ Ψ.mulVec (matrixQuadrupleAction I.transpose v a)) := by
  unfold QuadruplePairForm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact bil_act Ψ I (x - y) v

omit [DecidableEq n] in
theorem iso_pt (Ψ : Matrix n n F) (hΨ : Ψ.transpose = -Ψ) (W : Submodule F (n → F))
    (x x' y y' : n → F) (hx : x ∈ W) (hx' : x' ∈ W)
    (hy : ∀ w ∈ W, w ⬝ᵥ Ψ.mulVec y = 0) (hy' : ∀ w ∈ W, w ⬝ᵥ Ψ.mulVec y' = 0) :
    (x + y) ⬝ᵥ Ψ.mulVec (x' + y') + (x - y) ⬝ᵥ Ψ.mulVec (-(x' - y')) = 0 := by
  have h1 := hy' x hx
  have h2 : y ⬝ᵥ Ψ.mulVec x' = 0 := by rw [skew_swap Ψ hΨ, hy x' hx', neg_zero]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_neg]
  linear_combination 2 * h1 + 2 * h2

end PadicSections.G.IsotropicSubspaceForm
