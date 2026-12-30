import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.Defs
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D1 F L)

abbrev D1.MKm (i : D.ι) : Matrix (Fin D.w) (Fin D.w) D.K := (D.M i).map (algebraMap F D.K)

theorem D1.MK_mem (i : D.ι) (u : Fin D.w → D.K) (hu : u ∈ D.EigenspaceOverK) : Matrix.toLin' (D.MKm i) u ∈ D.EigenspaceOverK := by
  rw [Module.End.mem_eigenspace_iff] at hu ⊢
  have hc : D.OperatorMatrixOverK * D.MKm i = D.MKm i * D.OperatorMatrixOverK := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, D.cm i]
  simp only [Matrix.toLin'_apply] at hu ⊢
  rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]

def D1.EigenspaceAction (i : D.ι) : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK := (Matrix.toLin' (D.MKm i)).restrict (D.MK_mem i)

def D1.EigenvalueScalarMap : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK := D.t • LinearMap.id

theorem D1.MK_apply (i : D.ι) (u : D.EigenspaceOverK) : (D.EigenspaceAction i u).1 = D.MKm i *ᵥ u.1 := rfl
theorem D1.TK_apply_coe (u : D.EigenspaceOverK) : (D.EigenvalueScalarMap u).1 = D.t • u.1 := rfl

theorem D1.map_eigenvalueScalarMap_eq_generator (u : D.EigenspaceOverK) : D.EigenspaceToSubspace (D.EigenvalueScalarMap u) = D.g none (D.EigenspaceToSubspace u) := by
  apply Subtype.ext
  rw [D.Lm_apply, D.TK_apply_coe, D.gn, D.Lm_apply]
  have := D.lv_t_pow_smul u 1
  rw [pow_one, pow_one] at this
  rw [this, Matrix.toLin'_apply]

theorem D1.Lm_MK (i : D.ι) (u : D.EigenspaceOverK) : D.EigenspaceToSubspace (D.EigenspaceAction i u) = D.g (some i) (D.EigenspaceToSubspace u) := by
  apply Subtype.ext
  rw [D.Lm_apply, D.MK_apply, D.gs, D.Lm_apply, lv_map_mulVec]

def D1.eigenspaceGeneratorOverK : Option D.ι → Module.End F D.EigenspaceOverK
  | none => D.EigenvalueScalarMap.restrictScalars F
  | some i => (D.EigenspaceAction i).restrictScalars F

abbrev D1.Fr := FreeAlgebra F (Option D.ι)
def D1.evK : D.Fr →ₐ[F] Module.End F D.EigenspaceOverK := FreeAlgebra.lift F D.eigenspaceGeneratorOverK
def D1.evW : D.Fr →ₐ[F] Module.End F D.W := FreeAlgebra.lift F D.g

theorem D1.Lm_gen (o : Option D.ι) (u : D.EigenspaceOverK) : D.EigenspaceToSubspace (D.eigenspaceGeneratorOverK o u) = D.g o (D.EigenspaceToSubspace u) := by
  cases o with
  | none => exact D.map_eigenvalueScalarMap_eq_generator u
  | some i => exact D.Lm_MK i u

theorem D1.Lm_ev (p : D.Fr) (u : D.EigenspaceOverK) : D.EigenspaceToSubspace (D.evK p u) = D.evW p (D.EigenspaceToSubspace u) := by
  induction p using FreeAlgebra.induction generalizing u with
  | grade0 c =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.map_smul]
  | grade1 x =>
    simp only [D1.evK, D1.evW, FreeAlgebra.lift_ι_apply]
    exact D.Lm_gen x u
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.map_add, ha, hb]

theorem D1.range_freeAlgebraEval_eq_adjoin : D.evW.range = Algebra.adjoin F (Set.range D.g) := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change D.evW p ∈ _
    induction p using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
    | grade1 x =>
      simp only [D1.evW, FreeAlgebra.lift_ι_apply]
      exact Algebra.subset_adjoin ⟨x, rfl⟩
    | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨FreeAlgebra.ι F x, by simp [D1.evW]⟩

end PadicSections.G.EigenspaceIntertwinerData
