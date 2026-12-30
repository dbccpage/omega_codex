import Gln.Functoriality.Statements.Statements.LocalLanglands.Statement
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x : LF} {n : ℕ}

theorem detOn_bot (A : Mat n) : detOn A ⊥ = 1 := by
  unfold detOn
  rw [dif_pos (fun a ha => by rw [(Submodule.mem_bot ℂ).1 ha, map_zero]; exact Submodule.zero_mem _)]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem exists_cpow_neg_eq {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : c ≠ 0) : ∃ t : ℂ, (q : ℂ) ^ (-t) = c := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hl : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]
    exact_mod_cast (Real.log_pos hq).ne'
  refine ⟨-(Complex.log c / Complex.log q), ?_⟩
  rw [neg_neg, Complex.cpow_def_of_ne_zero hq0, mul_div_cancel₀ _ hl, Complex.exp_log hc]

theorem bot_of_det {S : Submodule ℂ (Fin n → ℂ)} {A : Mat n} (hS : ∀ a ∈ S, A *ᵥ a ∈ S) (hA : IsUnit A)
    {q : ℝ} (hq : 1 < q) (h : ∀ t : ℂ, detOn (1 - (q : ℂ) ^ (-t) • A) S = 1) : S = ⊥ := by
  by_contra hne
  have hS' : ∀ a ∈ S, A.mulVecLin a ∈ S := fun a ha => by simpa using hS a ha
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (A.mulVecLin.restrict hS')
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hfv : A *ᵥ (v : Fin n → ℂ) = μ • (v : Fin n → ℂ) := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hv.1)
    simpa using this
  have hv0 : (v : Fin n → ℂ) ≠ 0 := fun e => hv.2 (Subtype.ext e)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hfv
    have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hA
    exact hv0 (hinj (by rw [hfv, Matrix.mulVec_zero]))
  obtain ⟨t, ht⟩ := exists_cpow_neg_eq hq (inv_ne_zero hμ0)
  have e := h t
  rw [ht] at e
  unfold detOn at e
  have hB : ∀ a ∈ S, (1 - μ⁻¹ • A).mulVecLin a ∈ S := fun a ha => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact S.sub_mem ha (S.smul_mem _ (hS a ha))
  rw [dif_pos hB] at e
  have hk : ((1 - μ⁻¹ • A).mulVecLin.restrict hB) v = 0 := by
    apply Subtype.ext
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hfv, smul_smul, inv_mul_cancel₀ hμ0, one_smul, sub_self, Submodule.coe_zero]
  have hnu : ¬ IsUnit ((1 - μ⁻¹ • A).mulVecLin.restrict hB) := by
    intro hu
    exact hv.2 ((LinearMap.isUnit_iff_ker_eq_bot _).1 hu ▸ (LinearMap.mem_ker.2 hk) : v ∈ (⊥ : Submodule ℂ S))
  rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, e] at hnu
  exact hnu one_ne_zero

theorem inv_stable (V : WD x n) (Φ : x.W) : ∀ a ∈ V.inv, V.ρ Φ *ᵥ a ∈ V.inv := by
  intro a ha
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at ha ⊢
  intro w hw
  have h0 : deg (Φ⁻¹ * w * Φ) = 0 := by simp [deg] at hw ⊢; omega
  have := ha _ h0
  rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
  have h1 := congrArg (V.ρ Φ *ᵥ ·) this
  simp only [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] at h1
  simpa [Matrix.mulVec_mulVec, ← map_mul, mul_assoc] using h1

theorem rho_unit (V : WD x n) (Φ : x.W) : IsUnit (V.ρ Φ) := by
  have e : (V.ρ Φ).det * (V.ρ Φ⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one e))

end ArtinGaloisProofs.e_st
