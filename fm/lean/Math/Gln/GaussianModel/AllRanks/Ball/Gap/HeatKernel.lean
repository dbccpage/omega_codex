import Gln.GaussianModel.AllRanks.Ball.Gap.Characters
import Gln.GaussianModel.AllRanks.Ball.Radii
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set Real

variable {ℓ : ℕ} {a r s t : ℝ} {N N' u : Euc (Fin ℓ) → ℝ}

def gauss (a : ℝ) (x : Euc (Fin ℓ)) : ℝ := exp (-a * ‖x‖ ^ 2)
@[simp] theorem abs_gauss (x : Euc (Fin ℓ)) : |gauss a x| = gauss a x := abs_exp _

structure IsGauss (N : Euc (Fin ℓ) → ℝ) : Prop where
  continuous : Continuous N
  le : ∃ a > 0, ∃ C ≥ 0, ∀ x, |N x| ≤ C * gauss a x

theorem isGauss_gauss (p : 0 < a) (C : ℝ) : IsGauss fun x : Euc (Fin ℓ) => C * gauss a x := ⟨by unfold gauss; fun_prop, a, p, |C|, abs_nonneg _, by simp⟩

theorem IsGauss.integrable (h : IsGauss N) : Integrable N := by
  obtain ⟨a, p, C, -, l⟩ := h.le
  have : Integrable (gauss (ℓ := ℓ) a) := .of_integral_ne_zero (by unfold gauss; rw [GaussianFourier.integral_rexp_neg_mul_sq_norm p]; positivity)
  exact (this.const_mul C).mono' h.continuous.aestronglyMeasurable (.of_forall l)

theorem IsGauss.mul (h : IsGauss N) (c : Continuous u) {C} (b : ∀ x, |u x| ≤ C) : Integrable fun x => N x * u x :=
  h.integrable.mul_bdd c.aestronglyMeasurable (.of_forall b)

theorem IsGauss.exists_le (h : IsGauss N) : ∃ N', IsGauss N' ∧ ∀ᶠ v in 𝓝 0, ∀ x, |N (x + v)| ≤ |N' x| := by
  obtain ⟨a, p, C, q, l⟩ := h.le
  refine ⟨_, isGauss_gauss (half_pos p) (C * exp a), mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun v m x => (l _).trans (le_trans ?_ (le_abs_self _))⟩
  have b : ‖x‖ ^ 2 ≤ (‖x + v‖ + 1) ^ 2 := by grw [← mem_closedBall_zero_iff.1 m, ← norm_le_add_norm_add]
  rw [gauss, gauss, mul_assoc, ← exp_add]; gcongr C * exp ?_
  linarith [mul_le_mul_of_nonneg_left b p.le, mul_nonneg p.le (sq_nonneg (‖x + v‖ - 1))]

theorem gaussianDensity_pos (p : 0 < t) (x : Euc (Fin ℓ)) : 0 < gaussianDensity t x := by unfold gaussianDensity; positivity

theorem norm_gaussianDensity_le (p : 0 < s) (m : r ∈ Icc s t) (x : Euc (Fin ℓ)) : ‖gaussianDensity r x‖ ≤ (4 * π * s) ^ (-(ℓ : ℝ) / 2) * gauss (4 * t)⁻¹ x := by
  obtain ⟨a, b⟩ := m
  have := p.trans_le a
  rw [norm_of_nonneg (gaussianDensity_pos this x).le, gaussianDensity, gauss, neg_mul, inv_mul_eq_div, neg_div (4 * r)]
  exact mul_le_mul (rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith [ℓ.cast_nonneg (α := ℝ)])) (by gcongr) (by positivity) (by positivity)

theorem isGauss_heatKernel (p : 0 < t) : IsGauss (gaussianDensity (ℓ := ℓ) t) :=
  ⟨by unfold gaussianDensity; fun_prop, _, by positivity, _, by positivity, norm_gaussianDensity_le p ⟨le_rfl, le_rfl⟩⟩

theorem abs_cos_le (θ : Angle) : |θ.cos| ≤ 1 := θ.cos_toReal ▸ abs_cos_le_one _

theorem integral_heatKernel_mul_cos (p : 0 < t) (θ : Angle) (v : Euc (Fin ℓ)) : ∫ x, gaussianDensity t x * (θ + (inner ℝ v x : ℝ)).cos = exp (-‖v‖ ^ 2 * t) * θ.cos := by
  induction θ using Angle.induction_on with | h θ => ?_
  have q : 0 < (((4 * t)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have a := integral_re ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add q .I v).mul_const (.exp (θ * .I)))
  have b : ((π : ℂ) / ((4 * t)⁻¹ : ℝ)) ^ (Module.finrank ℝ (Euc (Fin ℓ)) / 2 : ℂ) = ((4 * π * t) ^ (ℓ / 2 : ℝ) : ℝ) := by
    rw [Complex.ofReal_cpow (by positivity), finrank_euclideanSpace_fin]; push_cast; congr 1; rw [div_inv_eq_mul]; ring
  have c : Complex.I ^ 2 * ‖v‖ ^ 2 / (4 * ((4 * t)⁻¹ : ℝ)) = (-‖v‖ ^ 2 * t : ℝ) := by rw [Complex.I_sq]; push_cast; field_simp
  have d (x : Euc (Fin ℓ)) : (Complex.exp (-((4 * t)⁻¹ : ℝ) * ‖x‖ ^ 2 + .I * inner ℝ v x) * .exp (θ * .I)).re = exp (-‖x‖ ^ 2 / (4 * t)) * cos (θ + inner ℝ v x) := by
    rw [← Complex.exp_ofReal_mul_I_re, ← Complex.re_ofReal_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [integral_mul_const, GaussianFourier.integral_cexp_neg_mul_sq_norm_add q, b, c, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at a
  simp only [RCLike.re_to_complex, d, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at a
  simp only [gaussianDensity, ← Angle.coe_add, Angle.cos_coe, mul_assoc (_ ^ _), integral_const_mul, a]
  rw [neg_div, rpow_neg (by positivity), inv_mul_cancel_left₀ (by positivity)]

theorem integral_gaussianDensity (p : 0 < t) : ∫ x : Euc (Fin ℓ), gaussianDensity t x = 1 := by simpa using integral_heatKernel_mul_cos (ℓ := ℓ) p 0 0

def newton (s t : ℝ) (x : Euc (Fin ℓ)) : ℝ := ∫ r in Ioc s t, gaussianDensity r x

theorem ae_norm_heatKernel_le_gauss (p : 0 < s) (x : Euc (Fin ℓ)) : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖gaussianDensity r x‖ ≤ (4 * π * s) ^ (-(ℓ : ℝ) / 2) * gauss (4 * t)⁻¹ x :=
  ae_restrict_of_forall_mem measurableSet_Ioc fun _ m => norm_gaussianDensity_le p (Ioc_subset_Icc_self m) x

theorem isGauss_newton (p : 0 < s) (l : s ≤ t) : IsGauss (newton (ℓ := ℓ) s t) := by
  have := p.trans_le l
  refine ⟨continuous_of_dominated (fun x => Measurable.aestronglyMeasurable (by unfold gaussianDensity; fun_prop))
    (fun x => (ae_norm_heatKernel_le_gauss p x).mono fun r h => h.trans (mul_le_of_le_one_right (by positivity) ?_)) (integrable_const _)
    (.of_forall fun r => by unfold gaussianDensity; fun_prop), (4 * t)⁻¹, by positivity, _, ?_, fun x => (norm_integral_le_of_norm_le_const (ae_norm_heatKernel_le_gauss p x)).trans_eq (mul_right_comm ..)⟩
  · rw [gauss, exp_le_one_iff, neg_mul, neg_nonpos]; positivity
  · positivity

theorem newton_nonneg (p : 0 < s) (x : Euc (Fin ℓ)) : 0 ≤ newton s t x := setIntegral_nonneg measurableSet_Ioc fun _ m => (gaussianDensity_pos (p.trans m.1) x).le

theorem ofReal_newton (p : 0 < s) (x : Euc (Fin ℓ)) : ENNReal.ofReal (newton s t x) = ∫⁻ r in Ioc s t, .ofReal (gaussianDensity r x) :=
  ofReal_integral_eq_lintegral_ofReal (.of_bound (Measurable.aestronglyMeasurable (by unfold gaussianDensity; fun_prop)) _ (ae_norm_heatKernel_le_gauss p x))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ m => (gaussianDensity_pos (p.trans m.1) x).le)

theorem integral_newton_cos (p : 0 < s) (l : s ≤ t) (θ : Angle) (v : Euc (Fin ℓ)) :
    ‖v‖ ^ 2 * ∫ x, newton s t x * (θ + (inner ℝ v x : ℝ)).cos = (exp (-‖v‖ ^ 2 * s) - exp (-‖v‖ ^ 2 * t)) * θ.cos := by
  have := p.trans_le l
  simp only [newton, ← integral_mul_const]
  rw [integral_integral_swap, setIntegral_congr_fun measurableSet_Ioc fun r m => integral_heatKernel_mul_cos (p.trans m.1) θ v, integral_mul_const, ← mul_assoc,
    ← intervalIntegral.integral_of_le l]
  · have := intervalIntegral.mul_integral_comp_mul_left (f := exp) (a := s) (b := t) (c := -‖v‖ ^ 2)
    rw [integral_exp] at this; congr 1; linarith
  · refine ((isGauss_gauss (a := (4 * t)⁻¹) (by positivity) ((4 * π * s) ^ (-(ℓ : ℝ) / 2))).integrable.comp_fst _).mono'
      (.mul (Measurable.aestronglyMeasurable (by unfold gaussianDensity; fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z m
    exact (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le _)).trans (norm_gaussianDensity_le p (Ioc_subset_Icc_self m) _))

theorem newton_le (m : s ∈ Ioc 0 1) {x : Euc (Fin ℓ)} (h : 2 * ℓ ≤ ‖x‖ ^ 2) : |newton s 1 x| ≤ gaussianDensity 1 x := by
  refine (norm_setIntegral_le_of_norm_le_const (E := ℝ) measure_Ioc_lt_top fun r k => ?_).trans (mul_le_of_le_one_right (gaussianDensity_pos one_pos x).le (by simp [m.1.le]))
  have p := m.1.trans k.1
  rw [norm_of_nonneg (gaussianDensity_pos p x).le, gaussianDensity, gaussianDensity, mul_one, mul_rpow (by positivity) p.le, mul_assoc, rpow_def_of_pos p, ← exp_add]
  gcongr
  have a := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos p) ℓ.cast_nonneg
  have b := mul_le_mul_of_nonneg_left h (sub_nonneg.2 ((one_le_inv₀ p).2 k.2))
  rw [div_eq_mul_inv _ (4 * r), mul_inv]; linarith

theorem liouville (c : Continuous u) {C} (b : ∀ x, |u x| ≤ C) (h : ∀ a, ∀ t > 0, ∫ x, gaussianDensity t x * u (a + x) = ∫ x, gaussianDensity 1 x * u (a + x)) (a) : u a = u 0 := by
  have G := isGauss_heatKernel (ℓ := ℓ) one_pos
  have := G.continuous
  have e (a) : EqOn (fun r : ℝ => ∫ x, gaussianDensity 1 x * u (a + r • x)) (fun _ => ∫ x, gaussianDensity 1 x * u (a + x)) (closure (Ioi 0)) := by
    refine .closure (fun r (p : 0 < r) => ?_) (continuous_of_dominated (fun _ => by fun_prop) (fun r => .of_forall fun x =>
      norm_mul_le_of_le le_rfl (b _)) (G.integrable.norm.mul_const C) (.of_forall fun _ => by fun_prop)) continuous_const
    have := Measure.integral_comp_smul_of_nonneg volume (fun x => gaussianDensity (r ^ 2) x * u (a + x)) r (hR := p.le)
    rw [h a _ (by positivity), eq_inv_smul_iff₀ (by positivity), ← integral_smul] at this
    refine .trans (integral_congr_ae (.of_forall fun x => ?_)) this
    have : (r ^ 2) ^ (-(ℓ : ℝ) / 2) = (r ^ ℓ)⁻¹ := by rw [← rpow_natCast, ← rpow_mul p.le, ← rpow_natCast, ← rpow_neg p.le]; congr 1; push_cast; ring
    simp only [gaussianDensity, norm_smul_of_nonneg p.le, mul_one, mul_rpow (by positivity : 0 ≤ 4 * π) (sq_nonneg r), this, finrank_euclideanSpace_fin, smul_eq_mul]
    field_simp
  have e (a) {r : ℝ} (p : 0 < r) : ∫ x, gaussianDensity 1 x * u (a + r • x) = u a := by
    simpa [integral_mul_const, integral_gaussianDensity] using (e a (subset_closure p)).trans (@e a 0 (by simp)).symm
  obtain ⟨N, g, l⟩ := G.exists_le
  have t : Tendsto (fun r : ℝ => r⁻¹ • -a) atTop (𝓝 0) := zero_smul ℝ (-a) ▸ tendsto_inv_atTop_zero.smul_const _
  have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun (r : ℝ) x => (gaussianDensity 1 (x + r⁻¹ • -a) - gaussianDensity 1 x) * u (r • x)) (f := 0)
    (fun x => (|N x| + |gaussianDensity 1 x|) * C) (.of_forall fun _ => by fun_prop)
    ((t.eventually l).mono fun r h => .of_forall fun x => norm_mul_le_of_le (norm_sub_le_of_le (h x) le_rfl) (b _))
    ((g.integrable.abs.add G.integrable.abs).mul_const C) (.of_forall fun x => Tendsto.zero_mul_isBoundedUnder_le
      (by simpa using ((this.tendsto _).comp (t.const_add x)).sub_const (gaussianDensity 1 x)) (isBoundedUnder_of ⟨C, fun _ => b _⟩))
  refine sub_eq_zero.1 ((tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds this ((eventually_gt_atTop 0).mono fun r p => ?_)).trans (by simp))
  simp only [sub_mul]
  rw [integral_sub ((G.integrable.comp_add_right _).mul_bdd (by fun_prop) (.of_forall fun _ => b _)) (G.mul (by fun_prop) fun _ => b _),
    ← e a p, ← e 0 p, ← integral_add_right_eq_self _ (r⁻¹ • -a)]
  simp [p.ne']

end Grand.Ball.Gap
