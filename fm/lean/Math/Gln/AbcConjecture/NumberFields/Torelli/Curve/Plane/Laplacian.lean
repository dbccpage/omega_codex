import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.Wirtinger

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_hasFDerivAt_apply (hd : DifferentiableAt ℝ (fderiv ℝ f) z) (v : ℂ) :
    HasFDerivAt (fun u => fderiv ℝ f u v)
      ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip v) z :=
  hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)

theorem Plane_second (hd : DifferentiableAt ℝ (fderiv ℝ f) z) :
    dz (dzBar f) z = (fderiv ℝ (fderiv ℝ f) z 1 1 + I * fderiv ℝ (fderiv ℝ f) z 1 I
        - I * (fderiv ℝ (fderiv ℝ f) z I 1 + I * fderiv ℝ (fderiv ℝ f) z I I)) / 4 ∧
    dzBar (dz f) z = (fderiv ℝ (fderiv ℝ f) z 1 1 - I * fderiv ℝ (fderiv ℝ f) z 1 I
          + I * (fderiv ℝ (fderiv ℝ f) z I 1 - I * fderiv ℝ (fderiv ℝ f) z I I)) / 4 := by
  have e1 : dzBar f = fun u => (1 / 2 : ℂ) * (fderiv ℝ f u 1 + I * fderiv ℝ f u I) := by
    ext u; simp only [dzBar]; ring
  have e2 : dz f = fun u => (1 / 2 : ℂ) * (fderiv ℝ f u 1 - I * fderiv ℝ f u I) := by
    ext u; simp only [dz]; ring
  have h1 := (((Plane_hasFDerivAt_apply hd 1).fun_add ((Plane_hasFDerivAt_apply hd I).const_mul I)).const_mul
    (1 / 2 : ℂ))
  have h2 := (((Plane_hasFDerivAt_apply hd 1).fun_sub ((Plane_hasFDerivAt_apply hd I).const_mul I)).const_mul
    (1 / 2 : ℂ))
  constructor
  · rw [e1, dz, (h1 : HasFDerivAt (fun u : ℂ => (1 / 2 : ℂ) * (fderiv ℝ f u 1 + I * fderiv ℝ f u I)) _ z).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, smul_eq_mul]
    ring
  · rw [e2, dzBar, (h2 : HasFDerivAt (fun u : ℂ => (1 / 2 : ℂ) * (fderiv ℝ f u 1 - I * fderiv ℝ f u I)) _ z).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
      zero_add, smul_eq_mul]
    ring

theorem differentiableAt_fderiv_of_contDiffAt_two (h : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (fderiv ℝ f) z :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem Plane_symm (h : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fderiv ℝ f) z 1 I = fderiv ℝ (fderiv ℝ f) z I 1 :=
  h.isSymmSndFDerivAt (by simp) 1 I

theorem dz_dzBar_comm (h : ContDiffAt ℝ 2 f z) : dz (dzBar f) z = dzBar (dz f) z := by
  rw [(Plane_second (differentiableAt_fderiv_of_contDiffAt_two h)).1, (Plane_second (differentiableAt_fderiv_of_contDiffAt_two h)).2, Plane_symm h]; ring

theorem laplacian_eq (h : ContDiffAt ℝ 2 f z) : Laplacian.laplacian f z = 4 * dzBar (dz f) z := by
  rw [(Plane_second (differentiableAt_fderiv_of_contDiffAt_two h)).2, Plane_symm h, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (fderiv ℝ (fderiv ℝ f) z I I) * I_sq

theorem wirtingerDz_log_normSq (h : DifferentiableAt ℂ f z) (h0 : f z ≠ 0) :
    dz (fun u => (Real.log (‖f u‖ ^ 2) : ℝ)) z = deriv f z / f z := by
  have hf : HasFDerivAt f (fderiv ℝ f z) z := (h.restrictScalars ℝ).hasFDerivAt
  have h2 : ‖f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have hc := (ofRealCLM.hasFDerivAt (x := Real.log (‖f z‖ ^ 2))).comp z (hf.norm_sq.log h2)
  refine (dz_dzBar_eq_of_fderiv (p := deriv f z / f z) (q := conj (deriv f z / f z)) fun v => ?_).1
  rw [show (fun u => ((Real.log (‖f u‖ ^ 2) : ℝ) : ℂ)) = ofRealCLM ∘ (fun u => Real.log (‖f u‖ ^ 2)) from rfl,
    hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply, ofRealCLM_apply,
    Plane_fderiv_hol h, smul_eq_mul, nsmul_eq_mul, Complex.inner]
  have key : deriv f z * v * conj (f z) = (normSq (f z) : ℂ) * (deriv f z / f z * v) := by
    rw [normSq_eq_conj_mul_self]; field_simp
  rw [key, ← map_mul, Complex.add_conj, Complex.re_ofReal_mul, ← Complex.sq_norm]
  push_cast
  have : (‖f z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  field_simp

end AbcNumberFields.Torelli
