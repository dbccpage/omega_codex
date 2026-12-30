import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.Lagrangian

namespace PadicSections.G.StableSubspaceImage

open Matrix PadicSections.G.SkewFormOrthogonal PadicSections.G.MatrixActionLinear PadicSections.G.BilinearActionGram PadicSections.G.IsotropicSubspaceForm PadicSections.G.IsotropicAction
  PadicSections.G.LagrangianHalves

variable {F : Type} [Field F] [CharZero F] {n : Type} [Fintype n] [DecidableEq n]

omit [CharZero F] in
theorem g_stab (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F))
    (g : Matrix n n F) (a : F) (hW : W.map (Matrix.toLin' g) = W)
    (hg : g.transpose * Ψ * g = a • Ψ) (z : (Fin 4 → n → F) × (Fin 4 → n → F))
    (hz : z ∈ ZarhinPairSpace Ψ I W) :
    ((fun i => g.mulVec (z.1 i), fun i => g.mulVec (z.2 i)) :
      (Fin 4 → n → F) × (Fin 4 → n → F)) ∈ ZarhinPairSpace Ψ I W := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  refine ⟨fun i => g.mulVec (x i), fun i => ?_, fun i => g.mulVec (y i), fun i w hw => ?_, ?_⟩
  · rw [← hW]
    exact ⟨x i, hx i, by rw [Matrix.toLin'_apply]⟩
  · rw [← hW] at hw
    obtain ⟨w1, hw1, rfl⟩ := hw
    rw [Matrix.toLin'_apply, PadicSections.G.BilinearActionGram.gram, hg, Matrix.smul_mulVec, dotProduct_smul, hy i w1 hw1,
      smul_zero]
  · refine Prod.ext ?_ ?_
    · funext i
      simp [Matrix.mulVec_add]
    · change (fun i => g.mulVec (matrixQuadrupleAction I (x - y) i)) = _
      rw [g_act]
      congr 1
      funext i
      simp [Matrix.mulVec_sub]

omit [DecidableEq n] in
theorem image_sub_matrixQuadrupleAction_sp (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (hI : I.transpose * I = -1)
    (W : Submodule F (n → F)) :
    (fun z : (Fin 4 → n → F) × (Fin 4 → n → F) => z.1 - matrixQuadrupleAction I.transpose z.2) '' ZarhinPairSpace Ψ I W =
      {x | ∀ i, x i ∈ W} := by
  ext w
  constructor
  · rintro ⟨z, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    intro i
    simp only [tt_act I hI]
    have : (x + y - -(x - y)) i = (2 : F) • x i := by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      module
    rw [this]
    exact W.smul_mem _ (hx i)
  · intro hw
    refine ⟨((1 / 2 : F) • w + 0, matrixQuadrupleAction I ((1 / 2 : F) • w - 0)),
      ⟨(1 / 2 : F) • w, fun i => W.smul_mem _ (hw i), 0, fun i u _ => by simp, rfl⟩, ?_⟩
    simp only [tt_act I hI, add_zero, sub_zero, sub_neg_eq_add]
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    rw [← add_smul, show (1 / 2 : F) + 1 / 2 = 1 by field_simp; norm_num, one_smul]

end PadicSections.G.StableSubspaceImage
