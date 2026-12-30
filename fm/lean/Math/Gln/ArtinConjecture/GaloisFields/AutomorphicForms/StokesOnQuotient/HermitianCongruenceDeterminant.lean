import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ComplexCongruenceDeterminant
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

variable {N : ℕ}

theorem herm_part (M : Matrix (Fin N) (Fin N) ℂ) : ((1 / 2 : ℂ) • (M + Mᴴ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  congr 1
  simp [Complex.ext_iff]

theorem skew_part (M : Matrix (Fin N) (Fin N) ℂ) : ((-I / 2 : ℂ) • (M - Mᴴ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  rw [show star (-I / 2 : ℂ) = -(-I / 2) by simp [Complex.ext_iff]; norm_num]
  rw [neg_smul, ← smul_neg, neg_sub]

def HermitianPairEquiv : ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) ≃ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun p := hm p.1 + I • hm p.2
  invFun M := (un ((1 / 2 : ℂ) • (M + Mᴴ)), un ((-I / 2 : ℂ) • (M - Mᴴ)))
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, hermitianMatrix_add₅, smul_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, hermitianMatrix_smul₄, RingHom.id_apply, smul_add]
    rw [smul_comm I (r : ℂ) (hm p.2), Complex.coe_smul, Complex.coe_smul]
  left_inv p := by
    have h1 : (hm p.1 + I • hm p.2)ᴴ = hm p.1 - I • hm p.2 := by
      rw [conjTranspose_add, conjTranspose_smul, (ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian p.1).eq, (ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian p.2).eq]
      simp [sub_eq_add_neg]
    simp only [h1]
    have e1 : (1 / 2 : ℂ) • (hm p.1 + I • hm p.2 + (hm p.1 - I • hm p.2)) = hm p.1 := by
      rw [add_add_sub_cancel, ← two_smul ℂ (hm p.1), smul_smul]; norm_num
    have e2 : (-I / 2 : ℂ) • (hm p.1 + I • hm p.2 - (hm p.1 - I • hm p.2)) = hm p.2 := by
      rw [add_sub_sub_cancel, ← two_smul ℂ (I • hm p.2), smul_smul, smul_smul]
      have : (-I / 2 * 2 * I : ℂ) = 1 := by ring_nf; simp
      rw [this, one_smul]
    rw [e1, e2, ArtinGaloisProofs.StabilizerFiniteness.realCoords_hermitianMatrix_eq, ArtinGaloisProofs.StabilizerFiniteness.realCoords_hermitianMatrix_eq]
  right_inv M := by
    simp only
    rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (herm_part M), ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (skew_part M), smul_smul]
    have : (I * (-I / 2) : ℂ) = 1 / 2 := by ring_nf; simp; norm_num
    rw [this, ← smul_add]
    rw [show M + Mᴴ + (M - Mᴴ) = (2 : ℂ) • M by rw [two_smul]; abel, smul_smul]
    norm_num

theorem hermitianPairEquiv_apply (p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) : HermitianPairEquiv p = hm p.1 + I • hm p.2 := rfl

theorem psi_real (G : Matrix (Fin N) (Fin N) ℂ) :
    (Psi G).restrictScalars ℝ = ((HermitianPairEquiv (N := N)) : _ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) ∘ₗ (LinearMap.prodMap (HermitianCongruenceLinearMap G) (HermitianCongruenceLinearMap G)) ∘ₗ
      ((HermitianPairEquiv (N := N)).symm : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] _) := by
  apply LinearMap.ext
  intro M
  obtain ⟨p, rfl⟩ := (HermitianPairEquiv (N := N)).surjective M
  show Psi G (HermitianPairEquiv p) = HermitianPairEquiv (LinearMap.prodMap (HermitianCongruenceLinearMap G) (HermitianCongruenceLinearMap G) ((HermitianPairEquiv (N := N)).symm (HermitianPairEquiv p)))
  rw [LinearEquiv.symm_apply_apply]
  simp only [LinearMap.prodMap_apply, hermitianPairEquiv_apply, Psi_apply, hermitianCongruence_apply]
  rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (herm_conj G p.1), ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (herm_conj G p.2), Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem hermitianCongruenceDet_sq (G : Matrix (Fin N) (Fin N) ℂ) : hermitianCongruenceDet G ^ 2 = Complex.normSq G.det ^ (2 * N) := by
  have h1 := LinearMap.det_restrictScalars (R := ℝ) (f := Psi G)
  rw [psi_real, LinearMap.det_conj, LinearMap.det_prodMap] at h1
  have hc : Complex.normSq (star G.det) = Complex.normSq G.det := Complex.normSq_conj _
  rw [pow_two, hermitianCongruenceDet, h1, ← psd, psd_eq_det_pow_mul_star_det_pow, Algebra.norm_complex_apply, map_mul, map_pow, map_pow, hc]
  ring

theorem hermitianCongruenceDet_eq (G : Matrix (Fin N) (Fin N) ℂ) : hermitianCongruenceDet G = Complex.normSq G.det ^ N := by
  have h := hermitianCongruenceDet_sq G
  rw [pow_mul'] at h
  exact (pow_left_inj₀ (hermitianCongruenceDet_nonneg G) (pow_nonneg (Complex.normSq_nonneg _) _) two_ne_zero).1 (h.trans (by ring))

end ArtinGaloisProofs.SlabStokes
