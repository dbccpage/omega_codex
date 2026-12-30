import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.OrthogonalTest

namespace PadicSections.G.LagrangianHalves

open Matrix PadicSections.G.SkewFormOrthogonal PadicSections.G.MatrixActionLinear PadicSections.G.BilinearActionGram PadicSections.G.IsotropicSubspaceForm PadicSections.G.IsotropicAction
  PadicSections.G.IsotropicTestVectors

variable {F : Type} [Field F] [CharZero F] {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem half_add (u t : Fin 4 → n → F) :
    (1 / 2 : F) • (u - t) + (1 / 2 : F) • (u + t) = u := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [← smul_add, show u - t + (u + t) = (2 : F) • u by module, smul_smul,
    one_div_mul_cancel h2, one_smul]

omit [Fintype n] [DecidableEq n] in
theorem half_sub (u t : Fin 4 → n → F) :
    (1 / 2 : F) • (u - t) - (1 / 2 : F) • (u + t) = -t := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [← smul_sub, show u - t - (u + t) = (-2 : F) • t by module, smul_smul,
    show (1 / 2 : F) * -2 = -1 by rw [mul_neg, one_div_mul_cancel h2], neg_one_smul]

theorem lag (Ψ : Matrix n n F) (hd : IsUnit Ψ.det) (hΨ : Ψ.transpose = -Ψ)
    (I : Matrix (Fin 4) (Fin 4) F) (hI : I.transpose * I = -1) (W : Submodule F (n → F)) :
    {z | ∀ z' ∈ ZarhinPairSpace Ψ I W, QuadruplePairForm Ψ z' z = 0} = ZarhinPairSpace Ψ I W := by
  ext z
  constructor
  · intro h
    set t := matrixQuadrupleAction I.transpose z.2 with ht
    refine ⟨(1 / 2 : F) • (z.1 - t), ?_, (1 / 2 : F) • (z.1 + t), ?_, ?_⟩
    · intro i
      apply W.smul_mem
      apply mem_of_orth_orth Ψ hd hΨ W
      intro y hy
      exact test_y Ψ I W z h i y hy
    · intro i w hw
      simp only [Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul]
      rw [show (z.1 + t) i = z.1 i + matrixQuadrupleAction I.transpose z.2 i from rfl, test_x Ψ I W z h i w hw,
        smul_zero]
    · rw [half_add, half_sub, map_neg, ht, matrixQuadrupleAction_mul, mul_tr I hI, matrixQuadrupleAction_neg_one, neg_neg]
  · intro hz z' hz'
    exact iso Ψ hΨ I hI W z z' hz hz'

end PadicSections.G.LagrangianHalves
