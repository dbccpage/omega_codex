import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem algebraMap_galois_apply_eq_smul (σ : padicAbsGaloisGroup p) (s : Qb p) :
    algebraMap (Qb p) ℂ_[p] (σ s) = σ • algebraMap (Qb p) ℂ_[p] s := by
  show _ = galoisExtendCompletion σ _
  exact (galoisExtendCompletion_coe σ s).symm

theorem smul_zc_eq_self (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • GaussFieldAbelConverse.zc p a = GaussFieldAbelConverse.zc p a := by
  show galoisExtendCompletion σ _ = _
  have h : GaussFieldAbelConverse.zc p a = ((algebraMap ℚ_[p] (PadicAlgCl p) (a : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) := rfl
  rw [h, galoisExtendCompletion_coe, AlgEquiv.commutes]

theorem absGalois_smul_chi (σ τ : padicAbsGaloisGroup p) : σ • chi p τ = chi p τ := smul_zc_eq_self σ _

theorem chi_absGalois_mul (σ τ : padicAbsGaloisGroup p) : chi p (σ * τ) = chi p σ * chi p τ := by
  simp only [chi, map_mul, Units.val_mul]

theorem chi_inv_mul_chi₂ (σ : padicAbsGaloisGroup p) : chi p σ⁻¹ * chi p σ = 1 := by
  rw [← chi_absGalois_mul, inv_mul_cancel]
  simp [chi]

theorem chi_mul_chi_inv (σ : padicAbsGaloisGroup p) : chi p σ * chi p σ⁻¹ = 1 := by
  rw [mul_comm, chi_inv_mul_chi₂]

theorem norm_one_matrix_apply_le_one (g : ℕ) (l k : Fin g) : ‖(1 : Matrix (Fin g) (Fin g) ℂ_[p]) l k‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem sum_theta_mul_io_one_matrix {g : ℕ} (G : GaussField₂ p g) (k : Fin g) :
    ∑ l, G.θ l * G.io ((1 : Matrix (Fin g) (Fin g) ℂ_[p]) l k) = G.θ k := by
  simp only [Matrix.one_apply, apply_ite G.io, map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem exists_isometric_semilinear_aut_fixing_theta (hE : EmbeddingStatement p) {g : ℕ} (G : GaussField₂ p g) (σ : padicAbsGaloisGroup p) :
    ∃ γ : G.CC ≃+* G.CC, (∀ a, ‖γ a‖ = ‖a‖) ∧ (∀ a, γ (G.io a) = G.io (σ • a)) ∧ ∀ k, γ (G.θ k) = G.θ k := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := (hE g g G G σ 1 1 (norm_one_matrix_apply_le_one g) (norm_one_matrix_apply_le_one g)
    (Matrix.one_mul 1)).1
  have hs := h4 (Matrix.one_mul 1)
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hs⟩, h1, h2, fun k => ?_⟩
  show φ _ = _
  rw [h3, sum_theta_mul_io_one_matrix]

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
