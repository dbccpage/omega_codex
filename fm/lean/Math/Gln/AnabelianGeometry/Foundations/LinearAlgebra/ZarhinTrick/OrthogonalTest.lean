import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.Isotropic

namespace PadicSections.G.IsotropicTestVectors

open Matrix PadicSections.G.SkewFormOrthogonal PadicSections.G.MatrixActionLinear PadicSections.G.BilinearActionGram PadicSections.G.IsotropicSubspaceForm PadicSections.G.IsotropicAction

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

theorem test_x (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F))
    (z : (Fin 4 → n → F) × (Fin 4 → n → F)) (h : ∀ z' ∈ ZarhinPairSpace Ψ I W, QuadruplePairForm Ψ z' z = 0)
    (a : Fin 4) (w : n → F) (hw : w ∈ W) :
    w ⬝ᵥ Ψ.mulVec (z.1 a + matrixQuadrupleAction I.transpose z.2 a) = 0 := by
  have hm : ((Pi.single a w : Fin 4 → n → F) + 0, matrixQuadrupleAction I (Pi.single a w - 0)) ∈ ZarhinPairSpace Ψ I W := by
    refine ⟨Pi.single a w, ?_, 0, ?_, rfl⟩
    · intro i
      by_cases hi : i = a
      · subst hi; simpa using hw
      · rw [Pi.single_eq_of_ne hi]; exact W.zero_mem
    · intro i u _
      simp
  have h1 := h _ hm
  rw [pairForm_add_actL_sub, Finset.sum_eq_single a] at h1
  · simpa [Matrix.mulVec_add, dotProduct_add] using h1
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem test_y (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F))
    (z : (Fin 4 → n → F) × (Fin 4 → n → F)) (h : ∀ z' ∈ ZarhinPairSpace Ψ I W, QuadruplePairForm Ψ z' z = 0)
    (a : Fin 4) (y : n → F) (hy : ∀ w ∈ W, w ⬝ᵥ Ψ.mulVec y = 0) :
    y ⬝ᵥ Ψ.mulVec (z.1 a - matrixQuadrupleAction I.transpose z.2 a) = 0 := by
  have hm : ((0 : Fin 4 → n → F) + Pi.single a y, matrixQuadrupleAction I (0 - Pi.single a y)) ∈ ZarhinPairSpace Ψ I W := by
    refine ⟨0, fun i => W.zero_mem, Pi.single a y, ?_, rfl⟩
    intro i u hu
    by_cases hi : i = a
    · subst hi; simpa using hy u hu
    · rw [Pi.single_eq_of_ne hi]; simp
  have h1 := h _ hm
  rw [pairForm_add_actL_sub, Finset.sum_eq_single a] at h1
  · simp only [Pi.zero_apply, zero_add, zero_sub, Pi.single_eq_same, neg_dotProduct] at h1
    rw [Matrix.mulVec_sub, dotProduct_sub]
    linear_combination h1
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

end PadicSections.G.IsotropicTestVectors
