import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.SolutionAtInfinity
open Filter Topology
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

theorem analyticAt_exp_smul (N : E) {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun z : ℂ => NormedSpace.exp (f z • N)) u := by
  letI : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) (f u • N)).comp (f := fun z : ℂ => f z • N) (hf.smul analyticAt_const)

theorem exp_add_smul (N : E) (w v : ℂ) :
    NormedSpace.exp ((w + v) • N) = NormedSpace.exp (w • N) * NormedSpace.exp (v • N) := by
  letI : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl N).smul_left w).smul_right v)

theorem unit_exp (y : E) : IsUnit (NormedSpace.exp y) := by
  letI : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  exact NormedSpace.isUnit_exp y

theorem analyticAt_log_neg {u : ℂ} (h : u.re < 0 ∨ u.im ≠ 0) : AnalyticAt ℂ (fun z : ℂ => Complex.log (-z)) u := by
  refine (analyticAt_id.neg).clog ?_
  rw [Complex.mem_slitPlane_iff]
  simpa using h

theorem log_neg_up {u : ℂ} (h : 0 < u.im) : Complex.log (-u) = Complex.log u - Real.pi * Complex.I := by
  unfold Complex.log
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h, norm_neg]
  push_cast
  ring

theorem log_neg_down {u : ℂ} (hr : 0 < u.re) (h : u.im ≤ 0) :
    Complex.log (-u) = (Complex.log u - Real.pi * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I := by
  have e : Complex.arg (-u) = Complex.arg u + Real.pi := by
    rw [Complex.arg_neg_eq_arg_add_pi_iff]
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hr⟩
  unfold Complex.log
  rw [e, norm_neg]
  push_cast
  ring

theorem im_lt {u a : ℂ} (hn : ‖a‖ < ‖u‖) (hr : u.re = a.re) : |a.im| < |u.im| := by
  have h := pow_lt_pow_left₀ hn (norm_nonneg a) two_ne_zero
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hr] at h
  rw [← sq_lt_sq]
  nlinarith

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.SolutionAtInfinity
