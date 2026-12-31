import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.DeterminantOfExponential
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ka3
open ArtinGalois.KA
variable {N : ℕ}

theorem conjTranspose_oC_eq_map_transpose (o : Matrix.orthogonalGroup (Fin N) ℝ) :
    (orthogonalToComplexMatrix₂ o)ᴴ = ((o : Matrix (Fin N) (Fin N) ℝ)ᵀ).map (algebraMap ℝ ℂ) := by
  ext i j; simp [orthogonalToComplexMatrix₂]

theorem conjTranspose_oC_mul_self (o : Matrix.orthogonalGroup (Fin N) ℝ) : (orthogonalToComplexMatrix₂ o)ᴴ * orthogonalToComplexMatrix₂ o = 1 := by
  rw [conjTranspose_oC_eq_map_transpose, orthogonalToComplexMatrix₂, ← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).1 o.2]; simp

theorem oC_mul_conjTranspose (o : Matrix.orthogonalGroup (Fin N) ℝ) : orthogonalToComplexMatrix₂ o * (orthogonalToComplexMatrix₂ o)ᴴ = 1 := by
  rw [conjTranspose_oC_eq_map_transpose, orthogonalToComplexMatrix₂, ← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2]; simp

theorem map_conj_oC (o : Matrix.orthogonalGroup (Fin N) ℝ) : (orthogonalToComplexMatrix₂ o).map (starRingEnd ℂ) = orthogonalToComplexMatrix₂ o := by
  ext i j; simp [orthogonalToComplexMatrix₂]

theorem map_conj_conjTranspose_orthogonal (o : Matrix.orthogonalGroup (Fin N) ℝ) :
    ((orthogonalToComplexMatrix₂ o)ᴴ).map (starRingEnd ℂ) = (orthogonalToComplexMatrix₂ o)ᴴ := by
  ext i j; simp [orthogonalToComplexMatrix₂]

variable (Y : Matrix (Fin N) (Fin N) ℝ) (u : Matrix (Fin N) (Fin N) ℂ)
  (o : Matrix.orthogonalGroup (Fin N) ℝ)

theorem hhH (hY : Yᵀ = -Y) (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u)) * (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u))ᴴ =
      orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * NormedSpace.exp (aY Y)) * (orthogonalToComplexMatrix₂ o)ᴴ := by
  have hu' : u * uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hu; rwa [star_eq_conjTranspose] at this
  simp only [conjTranspose_mul, conjTranspose_exp_hermitian_of_skew Y hY, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u uᴴ, hu', Matrix.one_mul]

theorem map_conj_oC_mul_exp_sq_mul_conjTranspose : (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * NormedSpace.exp (aY Y)) * (orthogonalToComplexMatrix₂ o)ᴴ).map
    (starRingEnd ℂ) = orthogonalToComplexMatrix₂ o * (NormedSpace.exp (-aY Y) * NormedSpace.exp (-aY Y)) * (orthogonalToComplexMatrix₂ o)ᴴ := by
  simp only [Matrix.map_mul, map_conj_oC, map_conj_conjTranspose_orthogonal, map_conj_exp_eq_exp_neg]

theorem conj_exp_sq_mul_conj_exp_neg_sq_eq_one : (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * NormedSpace.exp (aY Y)) * (orthogonalToComplexMatrix₂ o)ᴴ) *
    (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (-aY Y) * NormedSpace.exp (-aY Y)) * (orthogonalToComplexMatrix₂ o)ᴴ) = 1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (orthogonalToComplexMatrix₂ o)ᴴ (orthogonalToComplexMatrix₂ o), conjTranspose_oC_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (NormedSpace.exp (aY Y)) (NormedSpace.exp (-aY Y)), exp_mul_exp_neg,
    Matrix.one_mul, ← Matrix.mul_assoc (NormedSpace.exp (aY Y)) (NormedSpace.exp (-aY Y)),
    exp_mul_exp_neg, Matrix.one_mul, oC_mul_conjTranspose]

theorem det_h (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u)).det‖ = 1 := by
  rw [det_mul, det_mul, norm_mul, norm_mul, norm_det_orthogonal_complexify, norm_det_exp_eq_one, det_unit u hu]; ring

theorem det_p (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ((orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u)) * (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u))ᴴ).det = 1 := by
  rw [det_mul, det_conjTranspose]; exact mul_star_of_norm_one (det_h Y u o hu)

theorem posDef_mul_conjTranspose_cartan (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ((orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u)) * (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u))ᴴ).PosDef := by
  apply PosDef.mul_conjTranspose_self
  rw [Matrix.vecMul_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have := det_h Y u o hu
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem ginv (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (NormedSpace.exp (aY Y) * u)⁻¹ = uᴴ * NormedSpace.exp (-aY Y) := by
  apply inv_eq_left_inv
  have hu' : uᴴ * u = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hu; rwa [star_eq_conjTranspose] at this
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (-aY Y)) (NormedSpace.exp (aY Y)) u,
    exp_neg_mul_exp, Matrix.one_mul, hu']

theorem gramMatrix_eq (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (NormedSpace.exp (aY Y) * u)⁻¹ * (NormedSpace.exp (aY Y) * u).map (starRingEnd ℂ) =
      uᴴ * ((orthogonalToComplexMatrix₂ o)ᴴ * (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (-aY Y) * NormedSpace.exp (-aY Y)) * (orthogonalToComplexMatrix₂ o)ᴴ) *
        orthogonalToComplexMatrix₂ o) * u.map (starRingEnd ℂ) := by
  rw [ginv Y u hu, Matrix.map_mul, map_conj_exp_eq_exp_neg]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (orthogonalToComplexMatrix₂ o)ᴴ (orthogonalToComplexMatrix₂ o), conjTranspose_oC_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (orthogonalToComplexMatrix₂ o)ᴴ (orthogonalToComplexMatrix₂ o), conjTranspose_oC_mul_self, Matrix.one_mul]

theorem mnorm_conjugate_le_pow_six_mul (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) (P : Matrix (Fin N) (Fin N) ℂ) (D : ℝ)
    (hD : ∀ i k, ‖P i k‖ ≤ D) :
    entrywiseNorm (uᴴ * ((orthogonalToComplexMatrix₂ o)ᴴ * P * orthogonalToComplexMatrix₂ o) * u.map (starRingEnd ℂ)) ≤ (N:ℝ) ^ 6 * D := by
  have e0 : ∀ i j, ‖orthogonalToComplexMatrix₂ o i j‖ ≤ 1 := fun i j => by
    simp only [orthogonalToComplexMatrix₂, map_apply, Complex.coe_algebraMap, Complex.norm_real]
    exact entry_le_one (𝕜 := ℝ) _ o.2 i j
  have e1 : ∀ i j, ‖(orthogonalToComplexMatrix₂ o)ᴴ i j‖ ≤ 1 := fun i j => by
    rw [conjTranspose_apply, norm_star]; exact e0 j i
  have e3 : ∀ i j, ‖uᴴ i j‖ ≤ 1 := fun i j => by
    rw [conjTranspose_apply, norm_star]; exact entry_le_one u hu j i
  have e4 : ∀ i j, ‖u.map (starRingEnd ℂ) i j‖ ≤ 1 := fun i j => by
    rw [map_apply, Complex.norm_conj]; exact entry_le_one u hu i j
  have h1 := entry_mul_le _ _ _ _ e1 hD
  have h2 := entry_mul_le _ _ _ _ h1 e0
  have h3 := entry_mul_le _ _ _ _ e3 h2
  have h4 := entry_mul_le _ _ _ _ h3 e4
  refine (mnorm_le _ _ h4).trans (le_of_eq ?_)
  ring

end ArtinGaloisProofs.ka3
