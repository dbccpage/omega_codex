import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.RationalMatrix
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D2 F L)

section C3
variable (ψ : D.W →ₗ[F] D.W') (Ψ : Matrix (Fin D.w') (Fin D.w) F)

theorem D2.intertwinerOverL_mulVec_embed (u : Fin D.w → D.K) : D.IntertwinerOverL Ψ *ᵥ em u = em (D.IntertwinerOverK Ψ *ᵥ u) := (em_mulVec Ψ u).symm

theorem D2.intertwinerOverL_mulVec_mem_eigenspace (hΨ : ∀ v, (ψ v).1 = Ψ *ᵥ v.1) (h1 : D.N • (ψ ∘ₗ D.g none) = D.g' none ∘ₗ ψ)
    (x : Fin D.w → L) (hx : x ∈ D.E) : D.IntertwinerOverL Ψ *ᵥ x ∈ D.E' := by
  have he : ∀ k, D.IntertwinerOverL Ψ *ᵥ D.e k ∈ D.E' := by
    intro k
    rw [D.intertwinerOverL_mulVec_embed Ψ]
    exact D.em_mem' ⟨_, D.intertwinerOverK_mulVec_mem_eigenspace ψ Ψ hΨ h1 (D.bK k)⟩
  obtain ⟨c, rfl⟩ := D.E_two x hx
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact D.E'.add_mem (D.E'.smul_mem _ (he 0)) (D.E'.smul_mem _ (he 1))

theorem D2.intertwinerOverL_mulVec_comm (hΨ : ∀ v, (ψ v).1 = Ψ *ᵥ v.1) (h2 : ∀ j, ψ ∘ₗ D.g (some j) = D.g' (some j) ∘ₗ ψ) (i : D.ι) (x : Fin D.w → L) (hx : x ∈ D.E) :
    D.ML' i *ᵥ (D.IntertwinerOverL Ψ *ᵥ x) = D.IntertwinerOverL Ψ *ᵥ (D.MatrixOverL i *ᵥ x) := by
  have he : ∀ k, D.ML' i *ᵥ (D.IntertwinerOverL Ψ *ᵥ D.e k) = D.IntertwinerOverL Ψ *ᵥ (D.MatrixOverL i *ᵥ D.e k) := by
    intro k
    rw [D.intertwinerOverL_mulVec_embed Ψ, ← em_mulVec, D.intertwinerOverK_mulVec_comm ψ Ψ hΨ h2 i (D.bK k), em_mulVec, em_mulVec]
  obtain ⟨c, rfl⟩ := D.E_two x hx
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, he]

theorem D2.mulVec_mem_and_intertwines (hΨ : ∀ v, (ψ v).1 = Ψ *ᵥ v.1) (h2 : ∀ j, ψ ∘ₗ D.g (some j) = D.g' (some j) ∘ₗ ψ) (p : D.Fr) : ∀ x ∈ D.E, D.evL p *ᵥ x ∈ D.E ∧
    D.IntertwinerOverL Ψ *ᵥ (D.evL p *ᵥ x) = D.targetFreeAlgebraEvalOverL p *ᵥ (D.IntertwinerOverL Ψ *ᵥ x) := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    intro x hx
    simp only [AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one (A := Matrix (Fin D.w) (Fin D.w) L) c,
      Algebra.algebraMap_eq_smul_one (A := Matrix (Fin D.w') (Fin D.w') L) c, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact ⟨D.E.smul_of_tower_mem c hx, Matrix.mulVec_smul _ _ _⟩
  | grade1 x =>
    cases x with
    | none =>
      intro x hx
      simp only [EigenspaceMatrixDatum.evL, D2.targetFreeAlgebraEvalOverL, FreeAlgebra.lift_ι_apply, EigenspaceMatrixDatum.generatorMatrixOverL, D2.targetGeneratorMatrixOverL]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact ⟨D.E.smul_mem _ hx, Matrix.mulVec_smul _ _ _⟩
    | some i =>
      intro x hx
      simp only [EigenspaceMatrixDatum.evL, D2.targetFreeAlgebraEvalOverL, FreeAlgebra.lift_ι_apply, EigenspaceMatrixDatum.generatorMatrixOverL, D2.targetGeneratorMatrixOverL]
      exact ⟨D.ML_apply_mem_E i x hx, (D.intertwinerOverL_mulVec_comm ψ Ψ hΨ h2 i x hx).symm⟩
  | mul a b ha hb =>
    intro x hx
    obtain ⟨hb1, hb2⟩ := hb x hx
    obtain ⟨ha1, ha2⟩ := ha _ hb1
    rw [map_mul D.evL, map_mul D.targetFreeAlgebraEvalOverL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ⟨ha1, by rw [ha2, hb2]⟩
  | add a b ha hb =>
    intro x hx
    obtain ⟨ha1, ha2⟩ := ha x hx
    obtain ⟨hb1, hb2⟩ := hb x hx
    rw [map_add D.evL, map_add D.targetFreeAlgebraEvalOverL, Matrix.add_mulVec, Matrix.add_mulVec]
    exact ⟨D.E.add_mem ha1 hb1, by rw [Matrix.mulVec_add, ha2, hb2]⟩

end C3

end PadicSections.G.EigenspaceIntertwinerData
