import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.Irreducible
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : EigenspaceMatrixDatum F L)

theorem EigenspaceMatrixDatum.g_some (i : D.ι) : D.g (some i) = D.EigenspaceEquivSubspace.conj ((D.EigenspaceAction i).restrictScalars F) := by
  have h := D.freeAlgebraEval_eq_conj (FreeAlgebra.ι F (some i))
  simpa [D1.evW, D1.evK, D1.eigenspaceGeneratorOverK] using h

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem EigenspaceMatrixDatum.det_g (i : D.ι) : LinearMap.det (D.g (some i)) = Algebra.norm F (LinearMap.det (D.EigenspaceAction i)) := by
  rw [D.g_some, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_restrictScalars]

theorem EigenspaceMatrixDatum.ML_apply_mem_E (i : D.ι) (v : Fin D.w → L) (hv : v ∈ D.E) : Matrix.toLin' (D.MatrixOverL i) v ∈ D.E := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hc : D.OperatorMatrixOverL * D.MatrixOverL i = D.MatrixOverL i * D.OperatorMatrixOverL := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, D.cm i]
  simp only [Matrix.toLin'_apply] at hv ⊢
  rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

def EigenspaceMatrixDatum.EigenspaceMatrixAction (i : D.ι) : D.E →ₗ[L] D.E := (Matrix.toLin' (D.MatrixOverL i)).restrict (D.ML_apply_mem_E i)

theorem EigenspaceMatrixDatum.eigenspaceMatrixAction_apply (i : D.ι) (v : D.E) : (D.EigenspaceMatrixAction i v).1 = D.MatrixOverL i *ᵥ v.1 := rfl

def EigenspaceMatrixDatum.IntertwinerEquivEigenspace : (Fin 2 → L) ≃ₗ[L] D.E :=
  LinearEquiv.ofBijective ((Matrix.toLin' D.A).codRestrict D.E fun c => by
      rw [← D.SA_eq]; exact ⟨c, rfl⟩)
    ⟨fun c c' h => by
      have h' := congrArg Subtype.val h
      simp only [LinearMap.codRestrict_apply, Matrix.toLin'_apply] at h'
      have := D.A_inj (c - c') (by rw [Matrix.mulVec_sub, h', sub_self])
      exact sub_eq_zero.mp this,
     fun v => by
      obtain ⟨c, hc⟩ := D.A_surj v.1 v.2
      exact ⟨c, Subtype.ext (by simp [hc])⟩⟩

theorem EigenspaceMatrixDatum.Ai_apply_coe (c : Fin 2 → L) : (D.IntertwinerEquivEigenspace c).1 = D.A *ᵥ c := by
  rfl

theorem EigenspaceMatrixDatum.det_eigenspaceMatrixAction (i : D.ι) : LinearMap.det (D.EigenspaceMatrixAction i) = (D.ρ i).det := by
  have : D.EigenspaceMatrixAction i = D.IntertwinerEquivEigenspace.conj (Matrix.toLin' (D.ρ i)) := by
    ext v
    obtain ⟨c, rfl⟩ := D.IntertwinerEquivEigenspace.surjective v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, D.eigenspaceMatrixAction_apply, D.Ai_apply_coe, D.Ai_apply_coe,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec, D.IntertwiningEquation, Matrix.mulVec_mulVec]
  rw [this, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_toLin']

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem EigenspaceMatrixDatum.alg_det (i : D.ι) : algebraMap D.K L (LinearMap.det (D.EigenspaceAction i)) = LinearMap.det (D.EigenspaceMatrixAction i) := by
  set X := LinearMap.toMatrix D.bK D.bK (D.EigenspaceAction i) with hX
  have hMK : ∀ k, D.EigenspaceAction i (D.bK k) = ∑ j, X j k • D.bK j := by
    intro k
    have := Matrix.toLin_self D.bK D.bK X k
    rwa [hX, Matrix.toLin_toMatrix] at this
  have hMLE : D.EigenspaceMatrixAction i = Matrix.toLin D.bE D.bE (X.map (algebraMap D.K L)) := by
    apply D.bE.ext
    intro k
    rw [Matrix.toLin_self]
    apply Subtype.ext
    rw [D.eigenspaceMatrixAction_apply, D.eigenspaceBasis_apply_eq_embed, ← em_mulVec, ← D.MK_apply, hMK k]
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, em_add, em_smul, D.eigenspaceBasis_apply_eq_embed,
      Matrix.map_apply]
    rfl
  rw [hMLE, LinearMap.det_toLin, ← LinearMap.det_toMatrix D.bK (D.EigenspaceAction i), RingHom.map_det]
  rfl

theorem EigenspaceMatrixDatum.det_clause (i : D.ι) (q : F) (hq : algebraMap F L q = (D.ρ i).det) :
    algebraMap F L (LinearMap.det (D.g (some i))) = (D.ρ i).det ^ D.d := by
  have h1 := D.alg_det i
  rw [D.det_eigenspaceMatrixAction, ← hq, IsScalarTower.algebraMap_apply F D.K L] at h1
  have h2 := (algebraMap D.K L).injective h1
  rw [D.det_g, h2, Algebra.norm_algebraMap, adjoin.finrank D.hθ, map_pow, hq]

end PadicSections.G.EigenspaceIntertwinerData
