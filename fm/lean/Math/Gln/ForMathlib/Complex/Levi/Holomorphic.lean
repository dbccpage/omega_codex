import Gln.ForMathlib.Complex.Levi.Calculus

open Complex Filter Topology
open scoped ContDiff

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {z : E}

theorem _root_.AnalyticAt.contDiffAt_log_norm {f : E → ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ Real.log ‖f y‖) z :=
  ((hf.contDiffAt.restrict_scalars ℝ).norm ℂ hz).log (norm_ne_zero_iff.2 hz)

theorem leviFormDiag_re {f : E → ℂ} (hf : AnalyticAt ℂ f z) (v : E) :
    leviFormDiag (fun y ↦ (f y).re) z v = 0 := by
  have fderiv_re : fderiv ℝ reCLM = fun _ ↦ reCLM := funext fun _ ↦ reCLM.fderiv
  calc leviFormDiag (fun y ↦ (f y).re) z v
      = leviFormDiag reCLM (f z) (fderiv ℂ f z v) :=
        leviFormDiag_comp_right reCLM.contDiff.contDiffAt hf v
    _ = 0 := by simp [leviFormDiag, leviFormRe_apply, fderiv_re]

omit [CompleteSpace F] in
theorem leviFormDiag_norm_sq_id (w u : F) : leviFormDiag (fun x : F ↦ ‖x‖ ^ 2) w u = ‖u‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ F
  have second (v : F) : fderiv ℝ (fderiv ℝ fun x : F ↦ ‖x‖ ^ 2) w v v = 2 * ‖v‖ ^ 2 := by
    rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv, two_mul,
      ← real_inner_self_eq_norm_sq]
    exact two_nsmul _
  simp [leviFormDiag, leviFormRe_apply, second, norm_smul]
  ring

theorem leviFormDiag_norm_sq {f : E → F} (hf : AnalyticAt ℂ f z) (v : E) :
    leviFormDiag (fun y ↦ ‖f y‖ ^ 2) z v = ‖fderiv ℂ f z v‖ ^ 2 :=
  (leviFormDiag_comp_right (contDiff_norm_sq ℂ).contDiffAt hf v).trans (leviFormDiag_norm_sq_id _ _)

theorem _root_.AnalyticAt.contDiffAt_norm_sq {f : E → F} (hf : AnalyticAt ℂ f z) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun y ↦ ‖f y‖ ^ 2) z :=
  (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℂ

omit [CompleteSpace F] in
theorem _root_.HasFDerivAt.hasLineDerivAt_norm_sq {f : E → F} {f' : E →L[ℂ] F}
    (hf : HasFDerivAt f f' z) (v : E) :
    HasLineDerivAt ℝ (fun y ↦ ‖f y‖ ^ 2) (2 * (inner ℂ (f z) (f' v)).re) z v := by
  let := InnerProductSpace.rclikeToReal ℂ F
  simpa [real_inner_eq_re_inner ℂ] using (hf.restrictScalars ℝ).norm_sq.hasLineDerivAt v

theorem leviFormDiag_log_norm_sq {f : E → F} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) (v : E)
    (c : ℂ) : leviFormDiag (fun y ↦ Real.log (‖f y‖ ^ 2)) z v =
      (‖fderiv ℂ f z v + c • f z‖ / ‖f z‖) ^ 2 -
        (‖inner ℂ (f z) (fderiv ℂ f z v + c • f z)‖ / ‖f z‖ ^ 2) ^ 2 := by
  have first (u) : fderiv ℝ (fun y ↦ ‖f y‖ ^ 2) z u = 2 * (inner ℂ (f z) (fderiv ℂ f z u)).re := by
    rw [← (hf.contDiffAt_norm_sq.differentiableAt one_ne_zero).lineDeriv_eq_fderiv,
      (hf.differentiableAt.hasFDerivAt.hasLineDerivAt_norm_sq u).lineDeriv]
  set u := fderiv ℂ f z v
  calc _ = (‖f z‖ ^ 2)⁻¹ * ‖u‖ ^ 2 - ((‖f z‖ ^ 2) ^ 2)⁻¹ * ‖inner ℂ (f z) u‖ ^ 2 := by
        rw [leviFormDiag_comp_left (Real.contDiffAt_log.2 (by simpa)) hf.contDiffAt_norm_sq,
          leviFormDiag_norm_sq hf, first, first, Real.deriv_log', deriv_inv]
        simp [u, Complex.sq_norm, normSq_apply]
        ring
    _ = _ := by
        rw [div_pow, div_pow, add_comm u, norm_add_sq (𝕜 := ℂ)]
        simp [inner_smul_left, norm_smul, mul_pow, ← ofReal_pow, Complex.sq_norm, normSq_apply]
        field

theorem leviFormDiag_log_norm {f : E → ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) (v : E) :
    leviFormDiag (fun y ↦ Real.log ‖f y‖) z v = 0 := by
  simpa [leviFormDiag_const_mul, hz] using
    leviFormDiag_log_norm_sq hf hz v (-(fderiv ℂ f z v / f z))

theorem leviFormDiag_sum_norm_sq {ι : Type*} {s : Finset ι} {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) (v : E) :
    leviFormDiag (fun y ↦ ∑ i ∈ s, ‖f i y‖ ^ 2) z v = ∑ i ∈ s, ‖fderiv ℂ (f i) z v‖ ^ 2 := by
  rw [leviFormDiag_sum fun i hi ↦ (hf i hi).contDiffAt_norm_sq]
  exact Finset.sum_congr rfl fun i hi ↦ leviFormDiag_norm_sq (hf i hi) v

end SeveralVariables
