import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.PositiveDefiniteCone
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

theorem hermitianMatrix_zero₃ (N : ℕ) : hm (0 : Fin N → Fin N → ℝ) = 0 := by
  ext a b; simp [hm]

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem u_one (x x' : X.H) (σ : X.Φ) : X.u x x' 1 σ = hm (x' σ) * (hm (x σ))⁻¹ := by
  simp [Setup.u]

theorem e_apply (i : X.ι) (σ : X.Φ) : X.e i σ = if σ = i.1 then eR i.2 else 0 := by
  funext a b
  by_cases h : σ = i.1
  · subst h; simp [Setup.e, eR, Prod.ext_iff]
  · simp [Setup.e, h, Prod.ext_iff]

theorem det_du_eq_prod_det (x x' : X.H) : (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det =
    ∏ σ : X.Φ, (Matrix.of fun p q : Fin N × Fin N => (hm (eR p) * (hm (x σ))⁻¹) q.1 q.2).det := by
  have hM : (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2) =
      (blockDiagonal fun σ : X.Φ => Matrix.of fun p q : Fin N × Fin N => (hm (eR p) * (hm (x σ))⁻¹) q.1 q.2).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext i j
    obtain ⟨σ, p⟩ := i
    obtain ⟨τ, q⟩ := j
    simp only [of_apply, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, blockDiagonal_apply, Setup.du]
    by_cases h : σ = τ
    · subst h; simp [e_apply, hermitianMatrix_zero₃]
    · have h' : τ ≠ σ := fun h'' => h h''.symm
      simp [e_apply, hermitianMatrix_zero₃, h, h']
  rw [hM, det_submatrix_equiv_self, det_blockDiagonal]

theorem Q_entry (x x' : X.H) (a b : X.δ) : X.Q x x' 1 a b =
    (∏ σ : X.Φ, (hm (x' σ) * (hm (x σ))⁻¹).det ^ (-(N : ℤ)) * tE (X.ξ σ) (hm (x' σ) * (hm (x σ))⁻¹)⁻¹ (a σ) (b σ)) *
      ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ), (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ) := by
  simp only [Setup.Q, Matrix.smul_apply, Setup.tensorRepMatrix, of_apply, smul_eq_mul]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ X.Φ), Finset.prod_mul_distrib, mul_assoc]
  congr 1
  · simp only [u_one]
  congr 1
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_coe_sort X.Φ]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [dif_pos σ.2, Subtype.coe_eta, u_one, tE]
  · refine Finset.prod_congr rfl fun σ hσ => ?_
    have hσ' : σ ∉ X.Φ := (Finset.mem_filter.1 hσ).2
    have h1 : ((1 : GL (Fin N) K).val.map σ) = 1 := by simp
    have hd : ((1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 := by simp
    have hg : GeneralLinearGroup.mkOfDetNeZero (1 : Matrix (Fin N) (Fin N) ℂ) hd = 1 := by ext; simp
    simp only [dif_neg hσ', h1, dif_pos hd, hg, map_one]

end ArtinGaloisProofs.GindikinIntegralSplit
