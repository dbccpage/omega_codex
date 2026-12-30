import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CoordinateDeterminant
import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CongruenceChangeOfVariables
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

theorem hermitianMatrix_add₄ {N : ℕ} (y z : Fin N → Fin N → ℝ) : hm (y + z) = hm y + hm z := by
  ext a b; simp only [hm, of_apply, Matrix.add_apply, Pi.add_apply]; push_cast; ring

theorem hermitianMatrix_smul₃ {N : ℕ} (r : ℝ) (y : Fin N → Fin N → ℝ) : hm (r • y) = (r : ℂ) • hm y := by
  ext a b; simp only [hm, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem hermitianCoords_map_add₂ {N : ℕ} (M M' : Matrix (Fin N) (Fin N) ℂ) : un (M + M') = un M + un M' := by
  funext a b; simp only [un, Matrix.add_apply, add_re, add_im, Pi.add_apply]; ring

theorem hermitianCoords_ofReal_smul₂ {N : ℕ} (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : un ((r : ℂ) • M) = r • un M := by
  funext a b; simp only [un, Matrix.smul_apply, smul_eq_mul, re_ofReal_mul, im_ofReal_mul, Pi.smul_apply]; ring

def HermitianCongruenceMap {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → Fin N → ℝ) where
  toFun y := un (g * hm y * gᴴ)
  map_add' y z := by rw [hermitianMatrix_add₄, mul_add, add_mul, hermitianCoords_map_add₂]
  map_smul' r y := by rw [hermitianMatrix_smul₃, Matrix.mul_smul, Matrix.smul_mul, hermitianCoords_ofReal_smul₂]; rfl

def hmL (N : ℕ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := hm
  map_add' := hermitianMatrix_add₄
  map_smul' r y := by rw [hermitianMatrix_smul₃]; rfl

theorem sum_mul_hermitianMatrix_basis {N : ℕ} (y : Fin N → Fin N → ℝ) (q : Fin N × Fin N) :
    ∑ r : Fin N × Fin N, (y r.1 r.2 : ℂ) * hm (eR r) q.1 q.2 = hm y q.1 q.2 := by
  have hy : y = ∑ r : Fin N × Fin N, y r.1 r.2 • eR r := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, eR, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  conv_rhs => rw [hy]
  change _ = hmL N (∑ r : Fin N × Fin N, y r.1 r.2 • eR r) q.1 q.2
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul]
  simp [hmL, Complex.real_smul]

def HermitianCongruenceMatrix {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun i j => HermitianCongruenceMap g (eR j) i.1 i.2

theorem det_hermitianCongruenceMap_eq_det {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) : LinearMap.det (HermitianCongruenceMap g) = (HermitianCongruenceMatrix g).det := by
  rw [← LinearMap.det_conj (HermitianCongruenceMap g) (LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)).symm, ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  have he : (LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)) (Pi.single j 1) = eR j := by
    funext a b
    simp [LinearEquiv.curry, Pi.single_apply, eR]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm, he, HermitianCongruenceMatrix, of_apply]
  rfl

def CongruenceEntryMatrix {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun q r => g q.1 r.1 * starRingEnd ℂ (g q.2 r.2)

theorem mat_id {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) :
    (HermitianCoordinateMatrix N)ᵀ * (HermitianCongruenceMatrix g).map (fun t : ℝ => (t : ℂ)) = CongruenceEntryMatrix g * (HermitianCoordinateMatrix N)ᵀ := by
  ext q p
  rw [mul_apply, mul_apply]
  have h1 : ∑ r, (HermitianCoordinateMatrix N)ᵀ q r * (HermitianCongruenceMatrix g).map (fun t : ℝ => (t : ℂ)) r p = hm (HermitianCongruenceMap g (eR p)) q.1 q.2 := by
    rw [← sum_mul_hermitianMatrix_basis]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [transpose_apply, HermitianCoordinateMatrix, HermitianCongruenceMatrix, map_apply, of_apply]; ring
  rw [h1]
  change hm (un (g * hm (eR p) * gᴴ)) q.1 q.2 = _
  rw [hermitianMatrix_hermitianCoords₂ (herm_conj g _)]
  simp only [mul_apply, CongruenceEntryMatrix, transpose_apply, HermitianCoordinateMatrix, of_apply, conjTranspose_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Complex.star_def]; ring

theorem det_Kc_eq_normSq_det_pow {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) : (CongruenceEntryMatrix g).det = (Complex.normSq g.det : ℂ) ^ N := by
  have hK : CongruenceEntryMatrix g = g ⊗ₖ g.map (starRingEnd ℂ) := by
    ext q r; simp [CongruenceEntryMatrix, kroneckerMap_apply]
  have hc : (g.map (starRingEnd ℂ)).det = starRingEnd ℂ g.det := ((starRingEnd ℂ).map_det g).symm
  rw [hK, det_kronecker, hc, Fintype.card_fin, ← mul_pow, Complex.mul_conj]

theorem det_hermitianCongruenceMap {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) : LinearMap.det (HermitianCongruenceMap g) = Complex.normSq g.det ^ N := by
  have h := congrArg Matrix.det (mat_id g)
  rw [det_mul, det_mul, det_transpose, det_Kc_eq_normSq_det_pow] at h
  have hA : (HermitianCoordinateMatrix N).det ≠ 0 := by
    rw [Am_eq, det_mul, det_Lm, det_hermitianCoordinateUpperFactor, one_mul]; exact pow_ne_zero _ I_ne_zero
  have h2 : ((HermitianCongruenceMatrix g).map (fun t : ℝ => (t : ℂ))).det = (Complex.normSq g.det : ℂ) ^ N :=
    mul_left_cancel₀ hA (h.trans (mul_comm _ _))
  have h3 : ((HermitianCongruenceMatrix g).map (fun t : ℝ => (t : ℂ))).det = (((HermitianCongruenceMatrix g).det : ℝ) : ℂ) :=
    (Complex.ofRealHom.map_det (HermitianCongruenceMatrix g)).symm
  rw [det_hermitianCongruenceMap_eq_det]
  exact_mod_cast h3.symm.trans h2

theorem congJac_holds : CongJac := by
  intro N g hgd f
  have hns : 0 < Complex.normSq g.det := Complex.normSq_pos.2 hgd
  have hdet : LinearMap.det (HermitianCongruenceMap g) ≠ 0 := by rw [det_hermitianCongruenceMap]; exact pow_ne_zero _ hns.ne'
  let E := (LinearMap.equivOfDetNeZero (HermitianCongruenceMap g) hdet).toContinuousLinearEquiv
  have hme : MeasurableEmbedding E := E.toHomeomorph.measurableEmbedding
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin N → Fin N → ℝ)) hdet
  have hE : (⇑E : (Fin N → Fin N → ℝ) → (Fin N → Fin N → ℝ)) = ⇑(HermitianCongruenceMap g) := rfl
  have h1 : ∫ y, f (un (g * hm y * gᴴ)) = ∫ y, f y ∂(Measure.map (HermitianCongruenceMap g) volume) := by
    rw [← hE, hme.integral_map]; rfl
  rw [h1, hmap, integral_smul_measure, det_hermitianCongruenceMap, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.2 (pow_pos hns N)), Complex.real_smul, ← mul_assoc]
  push_cast
  field_simp
  rw [mul_div_assoc, div_self (pow_ne_zero _ (by exact_mod_cast hns.ne')), mul_one]

end ArtinGaloisProofs.GindikinIntegralSplit
