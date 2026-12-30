import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.ReductionToIdentity
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def CongJac : Prop := ∀ (N : ℕ) (g : Matrix (Fin N) (Fin N) ℂ), g.det ≠ 0 → ∀ f : (Fin N → Fin N → ℝ) → ℂ,
  ∫ y, f y = ((Complex.normSq g.det ^ N : ℝ) : ℂ) * ∫ y, f (un (g * hm y * gᴴ))

theorem hermitianMatrix_hermitianCoords₂ {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) : hm (un M) = M := by
  ext a b
  simp only [hm, un, of_apply]
  rw [← hM.apply b a]
  simp only [Complex.star_def, conj_re, conj_im]
  apply Complex.ext <;> simp <;> ring

theorem hermitianMatrix_one (N : ℕ) : hm (one N) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [hm, one]
  · simp [hm, one, h, Ne.symm h]

theorem gindikinIntegrandAtBase_one {N d : ℕ} (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (s : ℂ) (y : Fin N → Fin N → ℝ) (a b : Fin d) :
    GindikinIntegrandAtBase ξ (one N) s y a b = ((hm y).det.re : ℂ) ^ s * cexp (-(hm y).trace) * I ^ (N * (N - 1) / 2) *
      ((hm y).det ^ (-(N : ℤ)) * tE ξ (hm y)⁻¹ a b) := by
  simp [GindikinIntegrandAtBase, hermitianMatrix_one]

theorem gindikinIntegrandAtBase_congruence {N d : ℕ} (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (s : ℂ) (x : Fin N → Fin N → ℝ)
    (g : Matrix (Fin N) (Fin N) ℂ) (hg : hm x = g * gᴴ) (hgd : g.det ≠ 0) (y : Fin N → Fin N → ℝ) (hy : (hm y).PosDef)
    (a b : Fin d) :
    GindikinIntegrandAtBase ξ x s (un (g * hm y * gᴴ)) a b * ((Complex.normSq g.det ^ N : ℝ) : ℂ) =
      ∑ a', ∑ b', ξ (GeneralLinearGroup.mkOfDetNeZero g hgd) a a' * GindikinIntegrandAtBase ξ (one N) s y a' b' *
        ξ (GeneralLinearGroup.mkOfDetNeZero g hgd)⁻¹ b' b := by
  set Y := hm y with hYdef
  have hYd : Y.det ≠ 0 := hy.det_pos.ne'
  have hYh : Y.IsHermitian := isHermitian_hermitianMatrix₂ y
  have hH : (g * Y * gᴴ).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hYh.eq, mul_assoc]
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.2 hgd
  have hgh : IsUnit gᴴ.det := by rw [det_conjTranspose]; exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hgd)
  have hinv : (hm x)⁻¹ = (gᴴ)⁻¹ * g⁻¹ := by rw [hg, Matrix.mul_inv_rev]
  have hprod : g * Y * gᴴ * (hm x)⁻¹ = g * Y * g⁻¹ := by
    rw [hinv, mul_assoc (g * Y) gᴴ, ← mul_assoc gᴴ, mul_nonsing_inv _ hgh, one_mul]
  have hns : (Complex.normSq g.det : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hgd).ne'
  have hdetx : (hm x).det = (Complex.normSq g.det : ℂ) := by
    rw [hg, det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj]
  have hdet1 : (g * Y * gᴴ).det = (Complex.normSq g.det : ℂ) * Y.det := by
    rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, ← Complex.mul_conj]; ring
  have hdet2 : (g * Y * g⁻¹).det = Y.det := by
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']; field_simp
  have htr : (g * Y * g⁻¹).trace = Y.trace := by
    rw [mul_assoc, trace_mul_comm, mul_assoc, nonsing_inv_mul _ hgu, mul_one]
  have hinv2 : (g * Y * g⁻¹)⁻¹ = g * Y⁻¹ * g⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hgu, mul_assoc]
  have h2 : (Y⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hYd
  have h1 : (g * Y⁻¹ * g⁻¹).det ≠ 0 := by
    rw [← hinv2, det_nonsing_inv, Ring.inverse_eq_inv', hdet2]; exact inv_ne_zero hYd
  have hmk : GeneralLinearGroup.mkOfDetNeZero (g * Y⁻¹ * g⁻¹) h1 = GeneralLinearGroup.mkOfDetNeZero g hgd *
      GeneralLinearGroup.mkOfDetNeZero Y⁻¹ h2 * (GeneralLinearGroup.mkOfDetNeZero g hgd)⁻¹ := by
    ext : 1
    simp [coe_units_inv]
  have hre : ((Complex.normSq g.det : ℂ) * Y.det).re / ((Complex.normSq g.det : ℂ)).re = Y.det.re := by
    rw [re_ofReal_mul, ofReal_re]; field_simp [(Complex.normSq_pos.2 hgd).ne']
  simp only [gindikinIntegrandAtBase_one, ← hYdef]
  simp only [GindikinIntegrandAtBase, hermitianMatrix_hermitianCoords₂ hH, hprod, hdet1, hdetx, hdet2, htr, hinv2, hre, tE, dif_pos h1, dif_pos h2, hmk, map_mul]
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [ofReal_pow]
  field_simp

theorem herm_conj {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → Fin N → ℝ) : (g * hm y * gᴴ).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_hermitianMatrix₂ y).eq, mul_assoc]

theorem sigMove_of (hJ : CongJac) : SigMove := by
  intro N d ξ s c hone x hx a b
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hB
  have hg : hm x = Bᴴ * Bᴴᴴ := by rw [conjTranspose_conjTranspose]; exact hB
  have hgd : (Bᴴ).det ≠ 0 := by
    intro h0; have := hx.det_pos.ne'; rw [hg, det_mul, h0, zero_mul] at this; exact this rfl
  set g := Bᴴ with hgdef
  set GU := GeneralLinearGroup.mkOfDetNeZero g hgd with hGU
  have hU : IsUnit g := (isUnit_iff_isUnit_det g).2 (isUnit_iff_ne_zero.2 hgd)
  have hPD : ∀ y, un (g * hm y * gᴴ) ∈ PosDefHermitianCone N ↔ y ∈ PosDefHermitianCone N := fun y => by
    simp only [PosDefHermitianCone, Set.mem_ofPred_eq]
    rw [hermitianMatrix_hermitianCoords₂ (herm_conj g y), ← star_eq_conjTranspose]
    exact hU.posDef_star_right_conjugate_iff
  have hpt : ∀ y, ((Complex.normSq g.det ^ N : ℝ) : ℂ) * (PosDefHermitianCone N).indicator (fun y => GindikinIntegrandAtBase ξ x s y a b) (un (g * hm y * gᴴ)) =
      ∑ a', ∑ b', ξ GU a a' * (PosDefHermitianCone N).indicator (fun y => GindikinIntegrandAtBase ξ (one N) s y a' b') y * ξ GU⁻¹ b' b := by
    intro y
    by_cases hy : y ∈ PosDefHermitianCone N
    · rw [Set.indicator_of_mem ((hPD y).2 hy), mul_comm, gindikinIntegrandAtBase_congruence ξ s x g hg hgd y hy a b]
      simp only [Set.indicator_of_mem hy, hGU]
    · rw [Set.indicator_of_notMem (fun h => hy ((hPD y).1 h))]
      simp [Set.indicator_of_notMem hy]
  have hint : ∀ a' b', Integrable (fun y => ξ GU a a' * (PosDefHermitianCone N).indicator (fun y => GindikinIntegrandAtBase ξ (one N) s y a' b') y * ξ GU⁻¹ b' b) :=
    fun a' b' => (((integrable_indicator_iff (measurableSet_posDefHermitianCone N)).2 (hone a' b').1).const_mul _).mul_const _
  rw [← integral_indicator (measurableSet_posDefHermitianCone N), hJ N g hgd, ← integral_const_mul]
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun a' _ => integrable_finsetSum _ (fun b' _ => hint a' b'))]
  simp_rw [integral_finsetSum _ (fun b' _ => hint _ b'), integral_mul_const, integral_const_mul,
    integral_indicator (measurableSet_posDefHermitianCone N), (fun a' b' => (hone a' b').2)]
  have h1 : ∑ a', ξ GU a a' * ξ GU⁻¹ a' b = (1 : Matrix (Fin d) (Fin d) ℂ) a b := by
    rw [← mul_apply, ← map_mul, mul_inv_cancel, map_one]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [show (∑ a', ξ GU a a' * c * ξ GU⁻¹ a' b) = c * ∑ a', ξ GU a a' * ξ GU⁻¹ a' b by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h1]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, one_apply_ne hab]

end ArtinGaloisProofs.GindikinIntegralSplit
