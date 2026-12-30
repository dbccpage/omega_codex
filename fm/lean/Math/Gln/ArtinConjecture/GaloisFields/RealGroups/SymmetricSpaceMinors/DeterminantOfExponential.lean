import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.EntryBoundByMinors
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.MinorProductDifferentiable
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.ka3
open ArtinGalois.KA
variable {N : ℕ}

def cY (Y : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℂ := Y.map (algebraMap ℝ ℂ)
def aY (Y : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℂ := Complex.I • cY Y
def orthogonalToComplexMatrix₂ (o : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)

theorem conjTranspose_cY_eq_neg (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) : (cY Y)ᴴ = -cY Y := by
  ext i j
  have := congrFun (congrFun hY i) j
  simp only [transpose_apply] at this
  simp [cY, conjTranspose_apply, this]

theorem conjTranspose_aY (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) : (aY Y)ᴴ = aY Y := by
  rw [aY, conjTranspose_smul, conjTranspose_cY_eq_neg Y hY]
  simp

theorem map_conj_aY_eq_neg (Y : Matrix (Fin N) (Fin N) ℝ) : (aY Y).map (starRingEnd ℂ) = -aY Y := by
  ext i j; simp [aY, cY]

theorem conjTranspose_exp_hermitian_of_skew (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) :
    (NormedSpace.exp (aY Y))ᴴ = NormedSpace.exp (aY Y) := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_aY Y hY]

theorem map_conj_exp_eq_exp_neg (Y : Matrix (Fin N) (Fin N) ℝ) :
    (NormedSpace.exp (aY Y)).map (starRingEnd ℂ) = NormedSpace.exp (-aY Y) := by
  rw [map_conj_exp, map_conj_aY_eq_neg]

theorem exp_neg_mul_exp (X : Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  have := exp_mul_exp_neg (-X); rwa [neg_neg] at this

theorem map_exp_smul_eq_exp_complexify (Y : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • Y)).map (algebraMap ℝ ℂ) = NormedSpace.exp ((t:ℂ) • cY Y) := by
  rw [map_real_exp]; congr 1; ext i j; simp [cY]

theorem conjTranspose_exp_smul_complexify (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) (t : ℝ) :
    (NormedSpace.exp ((t:ℂ) • cY Y))ᴴ = NormedSpace.exp (-((t:ℂ) • cY Y)) := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_cY_eq_neg Y hY]; simp

theorem commute_exp_smul_complexify_exp (Y : Matrix (Fin N) (Fin N) ℝ) (s : ℂ) :
    Commute (NormedSpace.exp (s • cY Y)) (NormedSpace.exp (aY Y)) :=
  (((Commute.refl (cY Y)).smul_left s).smul_right Complex.I).exp

theorem exp_smul_complexify_conj_exp_sq (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) (t : ℝ) :
    NormedSpace.exp ((t:ℂ) • cY Y) * (NormedSpace.exp (aY Y) * NormedSpace.exp (aY Y)) *
      (NormedSpace.exp ((t:ℂ) • cY Y))ᴴ = NormedSpace.exp (aY Y) * NormedSpace.exp (aY Y) := by
  rw [conjTranspose_exp_smul_complexify Y hY]
  have hc := (commute_exp_smul_complexify_exp Y (t:ℂ)).eq
  set k := NormedSpace.exp ((t:ℂ) • cY Y)
  set E := NormedSpace.exp (aY Y)
  rw [← Matrix.mul_assoc k E E, hc, Matrix.mul_assoc E k E, hc, ← Matrix.mul_assoc E E k,
    Matrix.mul_assoc (E * E) k, exp_mul_exp_neg, Matrix.mul_one]

theorem norm_one_of_mul_star {z : ℂ} (h : z * star z = 1) : ‖z‖ = 1 := by
  rw [Complex.star_def, Complex.mul_conj] at h
  have h2 : Complex.normSq z = 1 := by exact_mod_cast h
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg z]

theorem mul_star_of_norm_one {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem norm_det_orthogonal_complexify (o : Matrix.orthogonalGroup (Fin N) ℝ) : ‖(orthogonalToComplexMatrix₂ o).det‖ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2
  have hd := congrArg det h
  rw [det_mul, det_transpose, det_one] at hd
  have : (orthogonalToComplexMatrix₂ o).det = (((o : Matrix (Fin N) (Fin N) ℝ).det : ℝ) : ℂ) := by
    rw [orthogonalToComplexMatrix₂, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h0 := abs_nonneg ((o : Matrix (Fin N) (Fin N) ℝ).det)
  have h1 : |(o : Matrix (Fin N) (Fin N) ℝ).det| ^ 2 = 1 := by rw [sq_abs, sq, hd]
  nlinarith

theorem det_unit (u : Matrix (Fin N) (Fin N) ℂ) (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖u.det‖ = 1 := by
  have h := congrArg det (Matrix.mem_unitaryGroup_iff.1 hu)
  rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at h
  exact norm_one_of_mul_star h

theorem norm_det_exp_eq_one (Y : Matrix (Fin N) (Fin N) ℝ) : ‖(NormedSpace.exp (aY Y)).det‖ = 1 := by
  have h := congrArg det (exp_mul_exp_neg (aY Y))
  rw [det_mul, det_one, ← map_conj_exp_eq_exp_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  exact norm_one_of_mul_star h

theorem det_exp_ne (X : Matrix (Fin N) (Fin N) ℂ) : (NormedSpace.exp X).det ≠ 0 := by
  intro h0
  have h := congrArg det (exp_mul_exp_neg X)
  rw [det_mul, h0, zero_mul, det_one] at h
  exact zero_ne_one h

end ArtinGaloisProofs.ka3
