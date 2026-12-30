import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.TranslationInvariance
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_l2a
variable {N : ℕ}

theorem factor_real (l : Fin N → ℤ) (b : M N) (hb : ∀ j, b j j ≠ 0) :
    (∏ j : Fin N, ((b.map (algebraMap ℝ ℂ)) j j / conj ((b.map (algebraMap ℝ ℂ)) j j)) ^ l j *
      ((‖(b.map (algebraMap ℝ ℂ)) j j‖ : ℂ) ^ ((N : ℂ) - 1 - 2 * j.val))) = (dl b : ℂ) := by
  rw [dl, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs]
  rw [div_self (Complex.ofReal_ne_zero.2 (hb j)), _root_.one_zpow, one_mul, Complex.ofReal_zpow,
    ← Complex.cpow_intCast]
  congr 1
  push_cast
  ring

end ArtinGaloisProofs.a5_l2a

theorem ArtinGalois.EllipticWhittakerLocal.l2a_holds : ArtinGalois.EllipticWhittakerLocal.L2a := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2a ArtinGalois.EllipticWhittakerLocal.OrthogonalPeriodWellDefined
  intro N l v _ hP hv μ hμ _ hμl r g hr hg
  open ArtinGaloisProofs.a5_l2a in
  let q : M N → ℂ := fun X => v (X.map (algebraMap ℝ ℂ) * g)
  have hu : ∀ X : ArtinGaloisProofs.a5_l2a.M N, X.det ≠ 0 → IsUnit (X.map (algebraMap ℝ ℂ)).det := fun X hX => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (isUnit_iff_ne_zero.2 hX).map _
  have hug : ∀ X : ArtinGaloisProofs.a5_l2a.M N, X.det ≠ 0 → IsUnit (X.map (algebraMap ℝ ℂ) * g).det := fun X hX => by
    rw [Matrix.det_mul]; exact (hu X hX).mul hg
  have hq : ContinuousOn q ArtinGaloisProofs.a5_l2a.InvertibleRealMatrices :=
    hv.comp (Continuous.continuousOn (by fun_prop)) fun X hX => hug X hX
  have he : ∀ b X : ArtinGaloisProofs.a5_l2a.M N, b.BlockTriangular id → b.det ≠ 0 → X.det ≠ 0 →
      q (b * X) = (ArtinGaloisProofs.a5_l2a.dl b : ℂ) * q X := by
    intro b X hb hd hX
    simp only [q, Matrix.map_mul, Matrix.mul_assoc]
    rw [hP _ _ (show (b.map (algebraMap ℝ ℂ)).BlockTriangular id from fun i j h => by simp [hb h]) (hu b hd) (hug X hX),
      ArtinGaloisProofs.a5_l2a.factor_real l b (ArtinGaloisProofs.a5_l2a.diag_ne hb hd)]
  have hrd : r.det ≠ 0 := isUnit_iff_ne_zero.1 hr
  have hi : ∀ s : ArtinGaloisProofs.a5_l2a.M N, s.det ≠ 0 →
      Integrable (fun k : ArtinGaloisProofs.a5_l2a.O N => q ((k : ArtinGaloisProofs.a5_l2a.M N) * s)) μ := fun s hs =>
    (hq.comp_continuous (by fun_prop) fun k => by
      show Matrix.det _ ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero (fun h => by simpa [h] using ArtinGaloisProofs.a5_l2a.orth_det k.2) hs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 := ArtinGaloisProofs.a5_l2a.real_eq μ (u := fun X => (q X).re) (Complex.continuous_re.comp_continuousOn hq)
    (fun b X hb hd hX => by simp [he b X hb hd hX]) r hrd
  have h2 := ArtinGaloisProofs.a5_l2a.real_eq μ (u := fun X => (q X).im) (Complex.continuous_im.comp_continuousOn hq)
    (fun b X hb hd hX => by simp [he b X hb hd hX]) r hrd
  have i1 : Integrable (fun k : ArtinGaloisProofs.a5_l2a.O N => q (k : ArtinGaloisProofs.a5_l2a.M N)) μ := by simpa using hi 1 (by simp)
  have hmain : ∫ k : ArtinGaloisProofs.a5_l2a.O N, q ((k : ArtinGaloisProofs.a5_l2a.M N) * r) ∂μ =
      ∫ k : ArtinGaloisProofs.a5_l2a.O N, q (k : ArtinGaloisProofs.a5_l2a.M N) ∂μ := by
    apply Complex.ext
    · exact (integral_re (hi r hrd)).symm.trans (h1.trans (integral_re i1))
    · exact (integral_im (hi r hrd)).symm.trans (h2.trans (integral_im i1))
  simpa only [q, Matrix.map_mul, Matrix.mul_assoc] using hmain
