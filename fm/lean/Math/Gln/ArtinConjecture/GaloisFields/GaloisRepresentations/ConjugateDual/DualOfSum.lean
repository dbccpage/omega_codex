import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.RootsOfSum
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem nrm_inv' (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w⁻¹ = LocalCorrespondence.LF.nrm (-s) w := by
  unfold LocalCorrespondence.LF.nrm
  rw [deg_inv]
  push_cast; ring_nf

theorem isSum_dual {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) : WD.IsSum (fun i => dualWeilDeligne₃ (V i)) (fun i => -s i) (dualWeilDeligne₃ U) := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  obtain ⟨ψ, hψ, hN, hρ⟩ := sum_equivJ hn j hsp hj
  let π : ∀ i, Matrix (Fin (d i)) (Fin n) ℂ := fun i => LinearMap.toMatrix' ((LinearMap.proj (R := ℂ) (φ := fun i => Fin (d i) → ℂ) i) ∘ₗ ψ.symm.toLinearMap)
  have hπ : ∀ i y, π i *ᵥ y = ψ.symm y i := fun i y => by
    simp [π, LinearMap.toMatrix'_mulVec]
  have hsum : ∑ i, j i * π i = 1 := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    simp only [Matrix.toLin'_apply, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hπ, Matrix.one_mulVec]
    rw [← hψ, LinearEquiv.apply_symm_apply]
  have hπN : ∀ i, π i * U.N = (V i).N * π i := fun i => by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hπ]
    conv_lhs => rw [← ψ.apply_symm_apply y, hN, LinearEquiv.symm_apply_apply]
  have hπρ : ∀ i w, π i * U.ρ w = LocalCorrespondence.LF.nrm (s i) w • ((V i).ρ w * π i) := fun i w => by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hπ, Matrix.smul_mulVec]
    conv_lhs => rw [← ψ.apply_symm_apply y, hρ, LinearEquiv.symm_apply_apply]
  refine ⟨hn, fun i => (π i)ᵀ, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro z _
    have hz : z = ∑ i, (π i)ᵀ *ᵥ ((j i)ᵀ *ᵥ z) := by
      have := congrArg (fun A => Aᵀ *ᵥ z) hsum
      simp only [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_one, Matrix.one_mulVec,
        Matrix.sum_mulVec, ← Matrix.mulVec_mulVec] at this
      exact this.symm
    rw [hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
  · show -(U.N)ᵀ * (π i)ᵀ = (π i)ᵀ * -((V i).N)ᵀ
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.transpose_mul, ← Matrix.transpose_mul, hπN]
  · show (U.ρ w⁻¹)ᵀ * (π i)ᵀ = LocalCorrespondence.LF.nrm (-s i) w • ((π i)ᵀ * ((V i).ρ w⁻¹)ᵀ)
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hπρ, Matrix.transpose_smul, nrm_inv']

end wd
end ArtinGaloisProofs.a12_b41
