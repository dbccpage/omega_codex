import Gln.ForMathlib.Analysis.Mellin.Basic
import Gln.ForMathlib.Complex.Holomorphic.LogDerivBound
later_mathlib

open Complex Filter MeasureTheory Metric Set Topology

variable {f g : ℝ → ℂ} {F G K : ℂ → ℂ} {s ρ c : ℂ} {β : ℝ}

noncomputable def laplace (f : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi 0, f u * exp (-(s * u))

abbrev LaplaceConvergent (f : ℝ → ℂ) (s : ℂ) : Prop :=
  IntegrableOn (fun u => f u * exp (-(s * u))) (Ioi 0)

theorem laplace_const_mul_exp (c : ℂ) (hs : ρ.re < s.re) : letI f (u : ℝ) := c * exp (ρ * u)
    LaplaceConvergent f s ∧ laplace f s = c / (s - ρ) := by
  have neg : (ρ - s).re < 0 := by simpa
  have integrand (u : ℝ) : c * exp (ρ * u) * exp (-(s * u)) = c * exp ((ρ - s) * u) := by
    rw [mul_assoc, ← exp_add, sub_mul, sub_eq_add_neg]
  simp only [laplace, LaplaceConvergent, integrand]
  refine ⟨(integrableOn_exp_mul_complex_Ioi neg 0).const_mul c, ?_⟩
  simp [integral_const_mul, integral_exp_mul_complex_Ioi neg, ← inv_neg, div_eq_mul_inv]

theorem hasDerivAt_laplace (hf : ∀ s : ℂ, β < s.re → LaplaceConvergent f s) (hs : β < s.re) :
    LaplaceConvergent (fun u => -u * f u) s ∧
      HasDerivAt (laplace f) (laplace (fun u => -u * f u) s) s := by
  have converges {x : ℝ} (hx : β < x) :
      IntegrableOn (fun u => f u * exp (x * (-u : ℝ))) (Ioi 0) := by
    simpa using hf x hx
  obtain ⟨x, lt, lt_re⟩ := exists_between hs
  have strip : s.re ∈ Ioo x (s.re + 1) := ⟨lt_re, lt_add_one _⟩
  obtain ⟨integrable, derivative⟩ :
      Integrable (fun u => f u * exp (s * (-u : ℝ)) * (-u : ℝ)) (volume.restrict (Ioi 0)) ∧
        HasDerivAt (fun z => ∫ u in Ioi 0, f u * exp (z * (-u : ℝ)))
          (∫ u in Ioi 0, f u * exp (s * (-u : ℝ)) * (-u : ℝ)) s :=
    hasDerivAt_integral_mul_exp measurable_neg (converges lt) (converges (by linarith)) strip
  have integrand (u : ℝ) : f u * exp (-(s * u)) * -u = -u * f u * exp (-(s * u)) := by ring
  simp only [ofReal_neg, mul_neg s, integrand] at integrable derivative
  exact ⟨integrable, by simpa only [mul_neg] using! derivative⟩

theorem laplace_neg_pow_mul (eq : ∀ s : ℂ, β < s.re → LaplaceConvergent f s ∧ laplace f s = F s)
    (hs : β < s.re) (n : ℕ) : LaplaceConvergent (fun u => (-u) ^ n * f u) s ∧
      laplace (fun u => (-u) ^ n * f u) s = iteratedDeriv n F s := by
  induction n generalizing s with
  | zero => simpa using eq s hs
  | succ n ih =>
    obtain ⟨converges, derivative⟩ := hasDerivAt_laplace (fun z hz => (ih hz).1) hs
    have near : iteratedDeriv n F =ᶠ[𝓝 s] laplace fun u => (-u) ^ n * f u :=
      (continuous_re.continuousAt.eventually_const_lt hs).mono fun z hz => (ih hz).2.symm
    simpa only [iteratedDeriv_succ, near.deriv_eq, derivative.deriv, pow_succ', mul_assoc,
      and_true] using converges

open scoped ComplexOrder Nat in
theorem laplaceConvergent_of_nonneg (nonneg : ∀ u > 0, 0 ≤ f u)
    (eq : ∀ s : ℂ, β < s.re → LaplaceConvergent f s ∧ laplace f s = F s) {a r x : ℝ} (ha : β < a)
    (hF : DifferentiableOn ℂ F (ball a r)) (hx : a - r < x) :
    LaplaceConvergent f x ∧ laplace f x = F x := by
  obtain right | left := lt_or_ge a x
  · exact eq x (ha.trans right)
  let M (n : ℕ) (u : ℝ) := f u * (Real.exp (-(a * u)) * (((x - a) * -u) ^ n / n !) : ℝ)
  have expand (u : ℝ) : f u * exp (-(x * u)) = ∑' n, M n u := by
    rw [tsum_mul_left, ← ofReal_tsum, tsum_mul_left,
      (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq]
    simp [← Real.exp_eq_exp_ℝ, ← exp_add, ← add_mul, ← mul_neg]
  have norm_eq (n) : EqOn (‖M n ·‖) (fun u => (M n u).re) (Ioi 0) := fun u (pos : 0 < u) =>
    (re_eq_norm.2 (by positivity [nonneg u pos, show 0 ≤ (x - a) * -u by nlinarith])).symm
  have M_eq (n : ℕ) : M n = fun u : ℝ =>
      (n ! : ℂ)⁻¹ * ((x - a) ^ n * ((-u) ^ n * f u * exp (-(a * u)))) :=
    funext fun u => by simp [M, mul_pow, field, -mul_neg]
  have moment := laplace_neg_pow_mul (s := a) eq ha
  have integrable (n) : IntegrableOn (M n) (Ioi 0) :=
    M_eq n ▸ ((moment n).1.const_mul _).const_mul _
  have inside : (x : ℂ) ∈ ball (a : ℂ) r :=
    (isometry_ofReal.dist_eq ..).trans_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  have taylor : HasSum (fun n => ∫ u in Ioi 0, M n u) (F x) := by
    simpa only [M_eq, integral_const_mul, ← (moment _).2] using!
      hasSum_taylorSeries_on_ball hF inside
  have summable : Summable fun n => ∫ u in Ioi 0, ‖M n u‖ :=
    (hasSum_re taylor).summable.congr fun n =>
    ((setIntegral_congr_fun measurableSet_Ioi (norm_eq n)).trans (integral_re (integrable n))).symm
  simp only [laplace, LaplaceConvergent, expand]
  exact ⟨integrable_tsum_of_summable_integral_norm integrable summable,
    (hasSum_integral_of_summable_integral_norm integrable summable).unique taylor⟩

def HasTemperedLaplace (f : ℝ → ℂ) (β : ℝ) : Prop :=
  ∃ A, ∀ s : ℂ, β < s.re →
    LaplaceConvergent f s ∧ (s.re ≤ β + 1 → ‖laplace f s‖ ≤ A / (s.re - β) ^ 2)

theorem HasTemperedLaplace.analyticOnNhd (hf : HasTemperedLaplace f β) :
    AnalyticOnNhd ℂ (laplace f) {s | β < s.re} := by
  obtain ⟨_, bound⟩ := hf
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) (isOpen_re_gt β)
  exact (hasDerivAt_laplace
    (fun z hz => (bound z hz).1) hs).2.differentiableAt.differentiableWithinAt

def HasLaplaceSingularPart (f : ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ J, AnalyticOnNhd ℂ J {s | 0 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → LaplaceConvergent f s ∧ laplace f s = F s + J s

namespace HasLaplaceSingularPart

theorem congr :
    HasLaplaceSingularPart f F → (∀ s : ℂ, 1 < s.re → F s = G s) → HasLaplaceSingularPart f G
  | ⟨J, hJ, hf⟩, eq => ⟨J, hJ, fun s hs => eq s hs ▸ hf s hs⟩

theorem add_mul (c : ℂ) : HasLaplaceSingularPart f F → HasLaplaceSingularPart g G →
    HasLaplaceSingularPart (fun u => f u + c * g u) fun s => F s + c * G s
  | ⟨I, hI, hf⟩, ⟨J, hJ, hg⟩ => ⟨fun s => I s + c * J s, hI.add (analyticOnNhd_const.mul hJ), fun s hs => by
    have scaled := (hg s hs).1.const_mul c
    simp only [laplace] at hf hg
    simp only [laplace, LaplaceConvergent, _root_.add_mul, mul_assoc,
      integral_add (hf s hs).1 scaled,
      integral_const_mul, hf s hs, hg s hs]
    exact ⟨(hf s hs).1.add scaled, by ring⟩⟩

theorem one : HasLaplaceSingularPart 1 0 :=
  ⟨(·⁻¹), fun _ hs => analyticAt_inv (ne_zero_of_re_pos hs),
    fun s hs => by simpa using! laplace_const_mul_exp (ρ := 0) 1 (one_pos.trans hs)⟩

theorem const_mul_exp (hK : Differentiable ℂ K) (hρ : ρ.re ≤ 1) :
    HasLaplaceSingularPart (fun u => K ρ * exp (ρ * u)) fun s => K s / (s - ρ) := by
  have entire : Differentiable ℂ (dslope K ρ) :=
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hK.differentiableOn)
  refine ⟨-dslope K ρ, fun s _ => (entire.analyticAt s).neg, fun s hs => ?_⟩
  refine (laplace_const_mul_exp (K ρ) (hρ.trans_lt hs)).imp_right fun value => value.trans ?_
  simp [dslope_of_ne K (ne_of_apply_ne re (hρ.trans_lt hs).ne'), slope_def_field, sub_div]

theorem neg_mul_const_mul_exp (c : ℂ) (hρ : ρ.re ≤ 1) :
    HasLaplaceSingularPart (fun u => -u * (c * exp (ρ * u))) fun s => -c / (s - ρ) ^ 2 := by
  refine ⟨0, analyticOnNhd_const, fun s hs => ?_⟩
  simpa [deriv_comp_sub_const, div_eq_mul_inv] using
    laplace_neg_pow_mul (fun z hz => laplace_const_mul_exp c hz) (hρ.trans_lt hs) 1

theorem _root_.norm_laplace_le (hf : Measurable f) (le : ∀ u > 0, ‖f u‖ ≤ (g u).re)
    (hg : LaplaceConvergent g s.re) :
    LaplaceConvergent f s ∧ ‖laplace f s‖ ≤ ‖laplace g s.re‖ := by
  have dominated := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi fun u (pos : 0 < u) =>
    calc ‖f u * exp (-(s * u))‖ ≤ (g u).re * ‖exp (-(s * u))‖ := by grw [norm_mul, le u pos]
      _ = (g u * exp (-(s.re * u))).re := by simp [norm_exp, exp_re, exp_im]
  refine ⟨hg.re.mono' (by fun_prop) dominated, ?_⟩
  calc ‖laplace f s‖ ≤ (laplace g s.re).re :=
        (norm_integral_le_of_norm_le hg.re dominated).trans_eq (integral_re hg)
    _ ≤ ‖laplace g s.re‖ := re_le_norm _

open scoped ComplexOrder in
theorem hasTemperedLaplace (hg : HasLaplaceSingularPart g G) (hβ : β ∈ Ioc 0 1)
    (hG : AnalyticOnNhd ℂ G (closedBall (β + 1 : ℝ) 1)) (hf : Measurable f) {C : ℂ}
    (le : ∀ u > 0, ‖f u‖ ≤ C * u * exp (β * u) + c * g u) : HasTemperedLaplace f β := by
  let b (u : ℝ) := C * u * exp (β * u) + c * g u
  obtain ⟨J, hJ, eq⟩ : HasLaplaceSingularPart b fun s => C / (s - β) ^ 2 + c * G s := by
    simpa [b, mul_left_comm C, mul_assoc] using!
      (neg_mul_const_mul_exp (ρ := β) (-C) hβ.2).add_mul c hg
  let H (s : ℂ) := C + (c * G s + J s) * (s - β) ^ 2
  have transform (s : ℂ) (hs : 1 < s.re) : LaplaceConvergent b s ∧
      laplace b s = H s / (s - β) ^ 2 :=
    (eq s hs).imp_right fun value => value.trans <| by
      field [ne_zero_of_re_pos (s := s - β) (sub_pos.2 (hβ.2.trans_lt hs))]
  have hH : AnalyticOnNhd ℂ H (closedBall (β + 1 : ℝ) 1) := fun z hz => by
    have right : β ≤ z.re := by
      simpa [add_comm] using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hz)
    have : AnalyticAt ℂ G z := hG z hz
    have : AnalyticAt ℂ J z := hJ z (hβ.1.trans_le right)
    fun_prop
  obtain ⟨A, bounded⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn hH.continuousOn
  have regular : DifferentiableOn ℂ (fun z => H z / (z - β) ^ 2) (ball (β + 1 : ℝ) 1) :=
    (hH.differentiableOn.mono ball_subset_closedBall).div (by fun_prop) fun z hz zero => by
      simp [sub_eq_zero.1 (eq_zero_of_pow_eq_zero zero)] at hz
  have nonneg (u) (pos : 0 < u) : 0 ≤ b u := (le u pos).trans' (by simp)
  have landau {x : ℝ} (hx : β < x) : LaplaceConvergent b x ∧ laplace b x = H x / (x - β) ^ 2 :=
    laplaceConvergent_of_nonneg nonneg transform (lt_add_of_pos_left 1 hβ.1) regular (by simpa)
  refine ⟨A, fun s hs => ?_⟩
  obtain ⟨converges, norm_le⟩ := norm_laplace_le hf (fun u pos => (le u pos).1) (landau hs).1
  refine ⟨converges, fun near => ?_⟩
  have inside : dist (s.re : ℂ) (β + 1 : ℝ) ≤ 1 :=
    (isometry_ofReal.dist_eq ..).trans_le (abs_le.2 ⟨by linarith, by linarith⟩)
  calc ‖laplace f s‖ ≤ ‖laplace b s.re‖ := norm_le
    _ = ‖H s.re‖ / (s.re - β) ^ 2 := by simp [(landau hs).2, ← ofReal_sub]
    _ ≤ A / (s.re - β) ^ 2 := by grw [bounded _ inside]

theorem isBigO_laplace_sub (hf : HasLaplaceSingularPart f F) (hβ : β ∈ Icc 0 1)
    (tempered : HasTemperedLaplace f β) (hF : Meromorphic F) (hρ : 0 < ρ.re) :
    (fun s => laplace f s - F s) =O[𝓝[{s | β < s.re} \ {ρ}] ρ] fun _ => (1 : ℝ) := by
  obtain ⟨J, hJ, eq⟩ := hf
  refine ((hJ ρ hρ).continuousAt.continuousWithinAt.isBigO_one ℝ).congr' ?_ .rfl
  filter_upwards [nhdsWithin_mono ρ (sdiff_subset_compl ..) (hF ρ).eventually_analyticAt,
    self_mem_nhdsWithin] with z analytic ⟨hz, _⟩
  have value : laplace f z = (F + J) z :=
    tempered.analyticOnNhd.meromorphicOn.eq_of_eqOn_one_lt_re
      (hF.meromorphicOn.add (hJ.mono fun _ => hβ.1.trans_lt).meromorphicOn)
      (convex_halfSpace_re_gt β).isPreconnected (hβ.2.trans_lt one_lt_two) (fun s hs => (eq s hs).2)
      hz (tempered.analyticOnNhd z hz) (analytic.add (hJ z (hβ.1.trans_lt hz)))
  simp [value]

end HasLaplaceSingularPart
