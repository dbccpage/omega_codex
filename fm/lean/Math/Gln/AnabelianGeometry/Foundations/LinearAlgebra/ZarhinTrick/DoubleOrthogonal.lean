import Mathlib

namespace PadicSections.G.SkewFormOrthogonal

open Matrix

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem skew_swap (Ψ : Matrix n n F) (hΨ : Ψ.transpose = -Ψ) (y w : n → F) :
    y ⬝ᵥ Ψ.mulVec w = -(w ⬝ᵥ Ψ.mulVec y) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hΨ, Matrix.neg_mulVec,
    dotProduct_neg]

theorem mem_orth (Ψ : Matrix n n F) (W : Submodule F (n → F)) (y : n → F) :
    y ∈ Ψ.toBilin'.orthogonal W ↔ ∀ x ∈ W, x ⬝ᵥ Ψ.mulVec y = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  simp only [Matrix.toBilin'_apply']

theorem refl_of_skew (Ψ : Matrix n n F) (hΨ : Ψ.transpose = -Ψ) : Ψ.toBilin'.IsRefl := by
  intro x y h
  rw [Matrix.toBilin'_apply'] at h ⊢
  rw [skew_swap Ψ hΨ, h, neg_zero]

theorem nd (Ψ : Matrix n n F) (hd : IsUnit Ψ.det) : Ψ.toBilin'.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' Ψ hd.ne_zero

theorem finrank_sum (Ψ : Matrix n n F) (hd : IsUnit Ψ.det) (W : Submodule F (n → F)) :
    Module.finrank F W + Module.finrank F (Ψ.toBilin'.orthogonal W) = Fintype.card n := by
  have h := LinearMap.BilinForm.finrank_orthogonal (nd Ψ hd) W
  have hle : Module.finrank F W ≤ Module.finrank F (n → F) := Submodule.finrank_le W
  rw [Module.finrank_fintype_fun_eq_card] at h hle
  omega

theorem mem_of_orth_orth (Ψ : Matrix n n F) (hd : IsUnit Ψ.det) (hΨ : Ψ.transpose = -Ψ)
    (W : Submodule F (n → F)) (w : n → F)
    (hw : ∀ y, (∀ x ∈ W, x ⬝ᵥ Ψ.mulVec y = 0) → y ⬝ᵥ Ψ.mulVec w = 0) : w ∈ W := by
  have h := LinearMap.BilinForm.orthogonal_orthogonal (nd Ψ hd) (refl_of_skew Ψ hΨ) W
  rw [← h, mem_orth]
  intro y hy
  exact hw y ((mem_orth Ψ W y).1 hy)

end PadicSections.G.SkewFormOrthogonal
