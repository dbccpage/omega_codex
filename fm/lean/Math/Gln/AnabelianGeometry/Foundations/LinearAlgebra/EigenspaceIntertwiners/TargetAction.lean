import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.TargetDefs
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem EigenspaceMatrixDatum.evalRankTwo_eq_zero_of_eigenspaceEval_eq_zero (D : EigenspaceMatrixDatum F L) (p : D.Fr) (hp : D.evK p = 0) : D.evR p = 0 := by
  have he : ∀ k, D.evL p *ᵥ D.e k = 0 := by
    intro k
    rw [← D.em_ev, hp, LinearMap.zero_apply, Submodule.coe_zero, em_zero]
  have hE : ∀ v ∈ D.E, D.evL p *ᵥ v = 0 := by
    intro v hv
    obtain ⟨c, rfl⟩ := D.E_two v hv
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he, he, smul_zero, smul_zero, add_zero]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun c => ?_
  rw [map_zero, LinearMap.zero_apply, Matrix.toLin'_apply]
  apply D.A_inj
  rw [Matrix.mulVec_mulVec, ← D.evalOverL_mul_eq_mul_evalRankTwo, ← Matrix.mulVec_mulVec]
  apply hE
  rw [← D.SA_eq]
  exact ⟨c, rfl⟩

variable (D : D2 F L)

abbrev D2.ML' (i : D.ι) : Matrix (Fin D.w') (Fin D.w') L := (D.M' i).map (algebraMap F L)
abbrev D2.TargetMatrixOverK (i : D.ι) : Matrix (Fin D.w') (Fin D.w') D.K := (D.M' i).map (algebraMap F D.K)

theorem D2.em_mem' (u : D.EK') : em u.1 ∈ D.E' := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  have h := Module.End.mem_eigenspace_iff.mp u.2
  rw [Matrix.toLin'_apply] at h
  rw [← em_mulVec, h, em_smul, D.μ_coe]

theorem D2.E'_sum (c : Fin D.nB → Fin 2 → L) : (∑ n, D.B n *ᵥ c n) ∈ D.E' := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.mulVec_mulVec, D.ScaledEigenvectorEquation, Matrix.smul_mulVec]

theorem D2.targetMatrixOverL_mulVec_sum (i : D.ι) (c : Fin D.nB → Fin 2 → L) :
    D.ML' i *ᵥ (∑ n, D.B n *ᵥ c n) = ∑ n, D.B n *ᵥ (D.ρ i *ᵥ c n) := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.mulVec_mulVec, D.BM, Matrix.mulVec_mulVec]

theorem D2.targetMatrixOverK_mem_eigenspace (i : D.ι) (u : Fin D.w' → D.K) (hu : u ∈ D.EK') : Matrix.toLin' (D.TargetMatrixOverK i) u ∈ D.EK' := by
  have hE : em u ∈ D.E' := D.em_mem' ⟨u, hu⟩
  obtain ⟨c, hc⟩ := D.Bsp (em u) (Module.End.mem_eigenspace_iff.mp hE)
  have h1 : em (D.TargetMatrixOverK i *ᵥ u) ∈ D.E' := by
    rw [em_mulVec, hc, D.targetMatrixOverL_mulVec_sum]
    exact D.E'_sum _
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  apply em_inj
  have h2 := Module.End.mem_eigenspace_iff.mp h1
  rw [Matrix.toLin'_apply] at h2
  rw [em_mulVec, Matrix.toLin'_apply, h2, em_smul, D.μ_coe]

def D2.MK' (i : D.ι) : D.EK' →ₗ[D.K] D.EK' := (Matrix.toLin' (D.TargetMatrixOverK i)).restrict (D.targetMatrixOverK_mem_eigenspace i)
def D2.TK' : D.EK' →ₗ[D.K] D.EK' := D.t • LinearMap.id

theorem D2.targetEigenspaceAction_apply (i : D.ι) (u : D.EK') : (D.MK' i u).1 = D.TargetMatrixOverK i *ᵥ u.1 := rfl
theorem D2.targetEigenvalueScalar_apply (u : D.EK') : (D.TK' u).1 = D.t • u.1 := rfl

def D2.targetEigenspaceGenerator : Option D.ι → Module.End F D.EK'
  | none => D.TK'.restrictScalars F
  | some i => (D.MK' i).restrictScalars F
def D2.targetEigenspaceEval : D.Fr →ₐ[F] Module.End F D.EK' := FreeAlgebra.lift F D.targetEigenspaceGenerator

theorem D2.target_generator_map_eq_smul (u : D.EK') : D.g' none (D.Lm' u) = (D.N : F) • D.Lm' (D.TK' u) := by
  apply Subtype.ext
  rw [D.gn', D.Lm'_apply, SetLike.val_smul, D.Lm'_apply, D.targetEigenvalueScalar_apply, ← lv_map_mulVec]
  have h := Module.End.mem_eigenspace_iff.mp u.2
  rw [Matrix.toLin'_apply] at h
  rw [h, D2.μ, mul_smul, show ((D.N : D.K)) = algebraMap F D.K (D.N : F) by simp, algebraMap_smul,
    LinearMap.map_smul]

theorem D2.Lm'_MK' (i : D.ι) (u : D.EK') : D.Lm' (D.MK' i u) = D.g' (some i) (D.Lm' u) := by
  apply Subtype.ext
  rw [D.Lm'_apply, D.targetEigenspaceAction_apply, D.gs', D.Lm'_apply, lv_map_mulVec]

theorem D2.em_ev' (p : D.Fr) (u : D.EK') (c : Fin D.nB → Fin 2 → L) (hc : em u.1 = ∑ n, D.B n *ᵥ c n) :
    em (D.targetEigenspaceEval p u).1 = ∑ n, D.B n *ᵥ (D.evR p *ᵥ c n) := by
  induction p using FreeAlgebra.induction generalizing u c with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    show em (r • u.1) = _
    rw [embed_smul_base, hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) L) r, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, algebraMap_smul]
  | grade1 x =>
    cases x with
    | none =>
      simp only [D2.targetEigenspaceEval, EigenspaceMatrixDatum.evR, FreeAlgebra.lift_ι_apply, D2.targetEigenspaceGenerator, EigenspaceMatrixDatum.generatorRankTwoMatrix]
      rw [LinearMap.restrictScalars_apply, D.targetEigenvalueScalar_apply, em_smul, hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
      rfl
    | some i =>
      simp only [D2.targetEigenspaceEval, EigenspaceMatrixDatum.evR, FreeAlgebra.lift_ι_apply, D2.targetEigenspaceGenerator, EigenspaceMatrixDatum.generatorRankTwoMatrix]
      rw [LinearMap.restrictScalars_apply, D.targetEigenspaceAction_apply, em_mulVec, hc, D.targetMatrixOverL_mulVec_sum]
  | mul a b ha hb =>
    rw [map_mul D.targetEigenspaceEval, map_mul D.evR, Module.End.mul_apply, ha (D.targetEigenspaceEval b u) (fun n => D.evR b *ᵥ c n)
      (hb u c hc)]
    simp only [Matrix.mulVec_mulVec]
  | add a b ha hb =>
    rw [map_add D.targetEigenspaceEval, map_add D.evR, LinearMap.add_apply, Submodule.coe_add, em_add, ha u c hc,
      hb u c hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.add_mulVec, Matrix.mulVec_add]

theorem D2.ker_le (p : D.Fr) (hp : D.evK p = 0) : D.targetEigenspaceEval p = 0 := by
  have hR := D.evalRankTwo_eq_zero_of_eigenspaceEval_eq_zero p hp
  ext1 u
  apply Subtype.ext
  apply em_inj
  obtain ⟨c, hc⟩ := D.Bsp (em u.1) (Module.End.mem_eigenspace_iff.mp (D.em_mem' u))
  rw [D.em_ev' p u c hc, hR]
  simp [em_zero]

end PadicSections.G.EigenspaceIntertwinerData
