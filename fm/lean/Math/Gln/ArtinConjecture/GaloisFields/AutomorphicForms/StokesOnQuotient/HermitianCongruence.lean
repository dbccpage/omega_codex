import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.TopDensityInvariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

variable {N : ℕ}

def HermitianCongruenceLinearMap (G : Matrix (Fin N) (Fin N) ℂ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → Fin N → ℝ) where
  toFun y := un (G * hm y * Gᴴ)
  map_add' x y := by simp only [hermitianMatrix_add₅, Matrix.mul_add, Matrix.add_mul, hermitianCoords_add₄]
  map_smul' r x := by simp only [hermitianMatrix_smul₄, Matrix.mul_smul, Matrix.smul_mul, hermitianCoords_smul₄, RingHom.id_apply]

theorem herm_conj (G : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → Fin N → ℝ) : (G * hm y * Gᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian y).eq, Matrix.mul_assoc]

theorem hermitianCongruence_apply (G : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → Fin N → ℝ) : HermitianCongruenceLinearMap G y = un (G * hm y * Gᴴ) := rfl

theorem hermitianCongruence_mul₂ (G G' : Matrix (Fin N) (Fin N) ℂ) : HermitianCongruenceLinearMap (G * G') = (HermitianCongruenceLinearMap G).comp (HermitianCongruenceLinearMap G') := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, hermitianCongruence_apply, hermitianCongruence_apply, hermitianCongruence_apply, ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (herm_conj G' y), conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem Lg_one_eq_id : HermitianCongruenceLinearMap (1 : Matrix (Fin N) (Fin N) ℂ) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  rw [hermitianCongruence_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ArtinGaloisProofs.StabilizerFiniteness.realCoords_hermitianMatrix_eq]
  rfl

def hermitianCongruenceDet (G : Matrix (Fin N) (Fin N) ℂ) : ℝ := LinearMap.det (HermitianCongruenceLinearMap G)

theorem hermitianCongruenceDet_mul (G G' : Matrix (Fin N) (Fin N) ℂ) : hermitianCongruenceDet (G * G') = hermitianCongruenceDet G * hermitianCongruenceDet G' := by
  rw [hermitianCongruenceDet, hermitianCongruence_mul₂, LinearMap.det_comp]; rfl

theorem hermitianCongrDet_one : hermitianCongruenceDet (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  rw [hermitianCongruenceDet, Lg_one_eq_id, LinearMap.det_id]

theorem hermitianCongruenceDet_nonneg (G : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ hermitianCongruenceDet G := by
  obtain ⟨L, L', D, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec G
  have hT : ∀ t : Matrix.TransvectionStruct (Fin N) ℂ, 0 ≤ hermitianCongruenceDet t.toMatrix := by
    intro t
    have : t.toMatrix = transvection t.i t.j (t.c / 2) * transvection t.i t.j (t.c / 2) := by
      rw [Matrix.transvection_mul_transvection_same (h := t.hij), add_halves]
      rfl
    rw [this, hermitianCongruenceDet_mul]
    exact mul_self_nonneg _
  have hL : ∀ l : List (Matrix.TransvectionStruct (Fin N) ℂ),
      0 ≤ hermitianCongruenceDet (l.map Matrix.TransvectionStruct.toMatrix).prod := by
    intro l
    induction l with
    | nil => simp [hermitianCongrDet_one]
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons, hermitianCongruenceDet_mul]
      exact mul_nonneg (hT t) ih
  have hD : 0 ≤ hermitianCongruenceDet (diagonal D) := by
    choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (D i) two_pos
    have : diagonal D = diagonal s * diagonal s := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rw [← hs i, pow_two]
    rw [this, hermitianCongruenceDet_mul]
    exact mul_self_nonneg _
  rw [e, hermitianCongruenceDet_mul, hermitianCongruenceDet_mul]
  exact mul_nonneg (mul_nonneg (hL L) hD) (hL L')

end ArtinGaloisProofs.SlabStokes
