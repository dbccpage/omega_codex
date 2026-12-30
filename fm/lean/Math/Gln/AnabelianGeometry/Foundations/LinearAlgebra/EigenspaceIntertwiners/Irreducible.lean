import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.Eigenvectors
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : EigenspaceMatrixDatum F L)

abbrev EigenspaceMatrixDatum.e (k : Fin 2) : Fin D.w → L := em (D.bK k).1

theorem EigenspaceMatrixDatum.E_two (v : Fin D.w → L) (hv : v ∈ D.E) : ∃ c : Fin 2 → L, v = c 0 • D.e 0 + c 1 • D.e 1 := by
  refine ⟨D.bE.repr ⟨v, hv⟩, ?_⟩
  have h := congrArg Subtype.val (D.bE.sum_repr ⟨v, hv⟩)
  rw [Fin.sum_univ_two] at h
  simp only [Submodule.coe_add, Submodule.coe_smul, D.eigenspaceBasis_apply_eq_embed] at h
  exact h.symm

theorem EigenspaceMatrixDatum.e_mem (k : Fin 2) : D.e k ∈ D.E := D.em_mem (D.bK k)

theorem EigenspaceMatrixDatum.exists_evL_mulVec_eq_smul_e (i j : Fin 2) : ∃ p, ∀ c : Fin 2 → L,
    D.evL p *ᵥ (c 0 • D.e 0 + c 1 • D.e 1) = c j • D.e i := by
  obtain ⟨p, hp⟩ := D.exists_evL_mulVec_em_bK i j
  refine ⟨p, fun c => ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp, hp]
  fin_cases j <;> simp

theorem EigenspaceMatrixDatum.irr (S : Submodule L (Fin D.w → L)) (hSE : S ≤ D.E)
    (hst : ∀ p, ∀ v ∈ S, D.evL p *ᵥ v ∈ S) (h0 : S ≠ ⊥) : D.E ≤ S := by
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨c, hc⟩ := D.E_two v (hSE hvS)
  have hall : ∀ i j : Fin 2, c j • D.e i ∈ S := by
    intro i j
    obtain ⟨p, hp⟩ := D.exists_evL_mulVec_eq_smul_e i j
    rw [← hp c, ← hc]
    exact hst p v hvS
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    rw [hc, h 0, h 1, zero_smul, zero_smul, add_zero]
  have he : ∀ i, D.e i ∈ S := by
    intro i
    have := S.smul_mem (c j)⁻¹ (hall i j)
    rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at this
  intro x hx
  obtain ⟨d, hd⟩ := D.E_two x hx
  rw [hd]
  exact S.add_mem (S.smul_mem _ (he 0)) (S.smul_mem _ (he 1))

abbrev EigenspaceMatrixDatum.IntertwinerColumnSpace : Submodule L (Fin D.w → L) := LinearMap.range (Matrix.toLin' D.A)

theorem EigenspaceMatrixDatum.SA_eq : D.IntertwinerColumnSpace = D.E := by
  have hle : D.IntertwinerColumnSpace ≤ D.E := by
    rintro _ ⟨c, rfl⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      D.EigenvectorEquation, Matrix.smul_mulVec]
  apply le_antisymm hle
  apply D.irr D.IntertwinerColumnSpace hle
  · rintro p _ ⟨c, rfl⟩
    refine ⟨D.evR p *ᵥ c, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, D.evalOverL_mul_eq_mul_evalRankTwo]
  · intro h
    apply D.A0
    rw [LinearMap.range_eq_bot] at h
    exact Matrix.toLin'.injective (by rw [h, map_zero])

theorem EigenspaceMatrixDatum.A_surj (v : Fin D.w → L) (hv : v ∈ D.E) : ∃ c, D.A *ᵥ c = v := by
  rw [← D.SA_eq] at hv
  obtain ⟨c, hc⟩ := hv
  exact ⟨c, hc⟩

theorem EigenspaceMatrixDatum.A_inj (c : Fin 2 → L) (hc : D.A *ᵥ c = 0) : c = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' D.A)
  have h2 : Module.finrank L D.IntertwinerColumnSpace = 2 := by rw [D.SA_eq, D.finrank_E]
  simp only [Module.finrank_fin_fun] at h1
  have h3 : Module.finrank L (LinearMap.ker (Matrix.toLin' D.A)) = 0 := by
    change Module.finrank L D.IntertwinerColumnSpace + _ = 2 at h1
    omega
  have h4 := Submodule.finrank_eq_zero.mp h3
  have : c ∈ LinearMap.ker (Matrix.toLin' D.A) := by rw [LinearMap.mem_ker, Matrix.toLin'_apply, hc]
  rw [h4] at this
  exact this

end PadicSections.G.EigenspaceIntertwinerData
