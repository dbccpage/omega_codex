import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.ConvolutionKernel
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.TranslationInvariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SmoothKernelIntegral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

def orthogonalToComplex (o : Matrix.orthogonalGroup (Fin N) ℝ) : ComplexSquareMatrix₃ N := (o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)

theorem norm_det_complexOrthogonal (o : Matrix.orthogonalGroup (Fin N) ℝ) : ‖(orthogonalToComplex o).det‖ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2
  have hd := congrArg det h
  rw [det_mul, det_transpose, det_one] at hd
  have : (orthogonalToComplex o).det = (((o : Matrix (Fin N) (Fin N) ℝ).det : ℝ) : ℂ) := by
    rw [orthogonalToComplex, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h0 := abs_nonneg ((o : Matrix (Fin N) (Fin N) ℝ).det)
  have h1 : |(o : Matrix (Fin N) (Fin N) ℝ).det| ^ 2 = 1 := by rw [sq_abs, sq, hd]
  nlinarith

theorem isUnit_det_complexOrthogonal (o : Matrix.orthogonalGroup (Fin N) ℝ) : IsUnit (orthogonalToComplex o).det :=
  isUnit_iff_ne_zero.2 fun h => by simpa [h] using norm_det_complexOrthogonal o

theorem sum_wt (N : ℕ) : ∑ j : Fin N, ((N : ℂ) - 1 - 2 * (j.val : ℂ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (N : ℂ) - 1 - 2 * (j : ℂ)) N]
  have h2 : (∑ i ∈ Finset.range N, (i : ℂ)) * 2 = (N : ℂ) * ((N : ℂ) - 1) := by
    have h := Finset.sum_range_id_mul_two N
    rcases N with _ | n
    · simp
    · have := congrArg (fun k : ℕ => (k : ℂ)) h
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.add_sub_cancel, Nat.cast_ofNat] at this
      rw [this]; push_cast; ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination -h2

theorem principalSeries_smul_pos_eq {l : Fin N → ℤ} {v : ComplexSquareMatrix₃ N → ℂ} (hv : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l v) {t : ℝ} (ht : 0 < t) (G : ComplexSquareMatrix₃ N)
    (hG : IsUnit G.det) : v ((t : ℂ) • G) = v G := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hb : ((t : ℂ) • (1 : ComplexSquareMatrix₃ N)) = Matrix.diagonal (fun _ => (t : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h1 : ((t : ℂ) • (1 : ComplexSquareMatrix₃ N)).BlockTriangular id := by rw [hb]; exact Matrix.blockTriangular_diagonal _
  have h2 : IsUnit ((t : ℂ) • (1 : ComplexSquareMatrix₃ N)).det := by
    rw [hb, Matrix.det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => htc)
  have e := hv _ G h1 h2 hG
  rw [Matrix.smul_mul, Matrix.one_mul] at e
  rw [e]
  have hf : ∀ j : Fin N, ((((t : ℂ) • (1 : ComplexSquareMatrix₃ N)) j j / conj (((t : ℂ) • (1 : ComplexSquareMatrix₃ N)) j j)) ^ l j *
      ((‖((t : ℂ) • (1 : ComplexSquareMatrix₃ N)) j j‖ : ℂ) ^ ((N : ℂ) - 1 - 2 * (j.val : ℂ)))) =
      Complex.exp (Complex.log t * ((N : ℂ) - 1 - 2 * (j.val : ℂ))) := by
    intro j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.conj_ofReal,
      div_self htc, _root_.one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    rw [Complex.cpow_def_of_ne_zero htc]
  rw [Finset.prod_congr rfl fun j _ => hf j, ← Complex.exp_sum, ← Finset.mul_sum, sum_wt, mul_zero,
    Complex.exp_zero, one_mul]

theorem f_bound (hN : 0 < N) {l : Fin N → ℤ} {κ : ℕ} {v : ComplexSquareMatrix₃ N → ℂ} (hv : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l v)
    (hvec : ∀ G : ComplexSquareMatrix₃ N, ‖G.det‖ = 1 → v G = ArtinGalois.KA.vec l G)
    {μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)} {C3 c : ℝ} (hc : 0 < c)
    (hC3 : ∀ G : GL (Fin N) ℂ, ‖G.val.det‖ = 1 →
      ‖∫ o, ArtinGalois.KA.vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * G.val) ∂μ‖ ≤
        C3 * ArtinGalois.KA.entrywiseNorm ((G⁻¹).val * G.val.map conj) ^ (-(κ : ℝ)))
    (s g : ComplexSquareMatrix₃ N) (hg : IsUnit g.det) (hgs : g⁻¹ * g.map conj = s) (hs : 0 < ArtinGalois.KA.entrywiseNorm s)
    (x : ComplexSquareMatrix₃ N) (hx : IsUnit x.det) (hcx : c * ArtinGalois.KA.entrywiseNorm s ≤ ArtinGalois.KA.entrywiseNorm (x⁻¹ * s * x.map conj)) :
    ‖∫ o, v (orthogonalToComplex o * g * x) ∂μ‖ ≤ max C3 0 * (c * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) := by
  set w := g * x with hw
  have hwu : IsUnit w.det := by rw [hw, Matrix.det_mul]; exact hg.mul hx
  have hd0 : 0 < ‖w.det‖ := norm_pos_iff.2 hwu.ne_zero
  set t : ℝ := ‖w.det‖ ^ (-(1 / (N : ℝ))) with ht
  have htp : 0 < t := Real.rpow_pos_of_pos hd0 _
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have htN : t ^ N * ‖w.det‖ = 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    rw [show -(1 / (N : ℝ)) * (N : ℝ) = -1 by field_simp, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hd0.ne'
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
  have htw : IsUnit ((t : ℂ) • w).det := by
    rw [Matrix.det_smul]; exact ((isUnit_iff_ne_zero.2 htc).pow _).mul hwu
  let G : GL (Fin N) ℂ := Matrix.nonsingInvUnit _ htw
  have hGd : ‖G.val.det‖ = 1 := by
    show ‖((t : ℂ) • w).det‖ = 1
    rw [Matrix.det_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp,
      Fintype.card_fin, htN]
  have e1 : ∀ o, v (orthogonalToComplex o * g * x) =
      ArtinGalois.KA.vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * G.val) := by
    intro o
    have hu : IsUnit (orthogonalToComplex o * w).det := by rw [Matrix.det_mul]; exact (isUnit_det_complexOrthogonal o).mul hwu
    rw [Matrix.mul_assoc, ← hw, ← principalSeries_smul_pos_eq hv htp _ hu]
    show _ = ArtinGalois.KA.vec l (orthogonalToComplex o * ((t : ℂ) • w))
    rw [Matrix.mul_smul]
    apply hvec
    rw [Matrix.det_smul, Matrix.det_mul, norm_mul, norm_mul, norm_pow, norm_det_complexOrthogonal, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos htp, Fintype.card_fin, one_mul, htN]
  have hinv : ((t : ℂ) • w)⁻¹ = (t : ℂ)⁻¹ • w⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ htc, one_smul,
      Matrix.nonsing_inv_mul _ hwu]
  have hmap : ((t : ℂ) • w).map conj = (t : ℂ) • w.map conj := by
    ext i j; simp [Complex.conj_ofReal]
  have e2 : (G⁻¹).val * G.val.map conj = x⁻¹ * s * x.map conj := by
    show ((t : ℂ) • w)⁻¹ * ((t : ℂ) • w).map conj = _
    rw [hinv, hmap, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ htc, one_smul, hw,
      Matrix.mul_inv_rev, Matrix.map_mul, ← hgs]
    simp only [Matrix.mul_assoc]
  have hpos : 0 < c * ArtinGalois.KA.entrywiseNorm s := mul_pos hc hs
  calc ‖∫ o, v (orthogonalToComplex o * g * x) ∂μ‖
      = ‖∫ o, ArtinGalois.KA.vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * G.val) ∂μ‖ := by
        rw [integral_congr_ae (ae_of_all _ e1)]
    _ ≤ C3 * ArtinGalois.KA.entrywiseNorm ((G⁻¹).val * G.val.map conj) ^ (-(κ : ℝ)) := hC3 G hGd
    _ ≤ max C3 0 * ArtinGalois.KA.entrywiseNorm (x⁻¹ * s * x.map conj) ^ (-(κ : ℝ)) := by
        rw [e2]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (hpos.le.trans hcx) _)
    _ ≤ max C3 0 * (c * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hcx ?_) (le_max_right _ _)
        simp

end ArtinGaloisProofs.SmoothKernelIntegral
