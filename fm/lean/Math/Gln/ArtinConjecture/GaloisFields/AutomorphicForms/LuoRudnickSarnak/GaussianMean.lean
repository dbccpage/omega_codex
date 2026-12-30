import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false
open Filter Topology Complex MeasureTheory
open scoped Real
noncomputable section
namespace ArtinGaloisProofs.LuoRudnickSarnakBound₂

def pt (c t : ℝ) : ℂ := c + t * I
def wt (a L : ℝ) (s : ℂ) : ℂ := cexp (a * s ^ 2 + s * L)

theorem norm_wt (a L x t : ℝ) : ‖wt a L (pt x t)‖ = Real.exp (a * x ^ 2 + x * L) * Real.exp (-a * t ^ 2) := by
  rw [wt, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [pt, pow_two]
  ring

theorem diff_wt (a L : ℝ) : Differentiable ℂ (wt a L) := by
  unfold wt; fun_prop

theorem cont_pt (c : ℝ) : Continuous (pt c) := by
  unfold pt; fun_prop

theorem poly_mul_gaussian_le (N : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (1 + |t|) ^ N * Real.exp (-a * t ^ 2) ≤ Real.exp ((N : ℝ) ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
  have h1 : (1 + |t|) ^ N ≤ Real.exp ((N : ℝ) * |t|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |t|]) N
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h2 : (N : ℝ) * |t| ≤ (N : ℝ) ^ 2 / (2 * a) + a / 2 * |t| ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((N : ℝ) - a * |t|)]
  rw [sq_abs] at h2
  linarith

theorem integrable_poly_mul_gaussian (N : ℕ) {a : ℝ} (ha : 0 < a) : Integrable fun t : ℝ => (1 + |t|) ^ N * Real.exp (-a * t ^ 2) :=
  Integrable.mono' ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul _) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t => (Real.norm_of_nonneg (by positivity)).trans_le (poly_mul_gaussian_le N ha t))

theorem gauss (a c u : ℝ) (ha : 0 < a) :
    ∫ t : ℝ, wt a u (pt c t) = ((Real.sqrt (π / a) * Real.exp (-u ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have e : (fun t : ℝ => wt a u (pt c t)) = fun t : ℝ =>
      cexp (-(a : ℂ) * (t : ℂ) ^ 2 + I * ((2 * a * c + u : ℝ) : ℂ) * t + ((a * c ^ 2 + c * u : ℝ) : ℂ)) := by
    funext t
    rw [wt, pt]
    congr 1
    push_cast
    linear_combination ((a : ℂ) * (t : ℂ) ^ 2) * I_mul_I
  rw [e, integral_cexp_quadratic (by simpa using ha)]
  push_cast
  congr 1
  · rw [neg_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]
    push_cast
    rfl
  · congr 1
    have a0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    rw [mul_pow, I_sq]
    field_simp
    ring

variable {P : Type}

def ser (w lam : P → ℝ) (s : ℂ) : ℂ := ∑' p, (w p : ℂ) * cexp (-s * lam p)
def finiteDirichletSum (w lam : P → ℝ) (F : Finset P) (s : ℂ) : ℂ := ∑ p ∈ F, (w p : ℂ) * cexp (-s * lam p)

theorem norm_dirichletTerm₂ {w lam : P → ℝ} (h0 : ∀ p, 0 ≤ w p) (c t : ℝ) (p : P) :
    ‖(w p : ℂ) * cexp (-pt c t * lam p)‖ = w p * Real.exp (-c * lam p) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (h0 p)]
  simp [pt]

section conv
variable {w lam : P → ℝ} (h0 : ∀ p, 0 ≤ w p) {c : ℝ} (hs : Summable fun p => w p * Real.exp (-c * lam p))
include h0 hs

theorem hasSum_ser (t : ℝ) : HasSum (fun p => (w p : ℂ) * cexp (-pt c t * lam p)) (ser w lam (pt c t)) :=
  (Summable.of_norm (by simpa only [norm_dirichletTerm₂ h0] using hs)).hasSum

theorem norm_finiteDirichletSum_le (F : Finset P) (t : ℝ) : ‖finiteDirichletSum w lam F (pt c t)‖ ≤ ∑' p, w p * Real.exp (-c * lam p) :=
  ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => norm_dirichletTerm₂ h0 c t p)).trans
    (hs.sum_le_tsum F fun p _ => mul_nonneg (h0 p) (Real.exp_pos _).le)

theorem norm_ser (t : ℝ) : ‖ser w lam (pt c t)‖ ≤ ∑' p, w p * Real.exp (-c * lam p) :=
  le_of_tendsto (Filter.Tendsto.norm (hasSum_ser h0 hs t)) (Eventually.of_forall fun F => norm_finiteDirichletSum_le h0 hs F t)

theorem pos [Countable P] {a L : ℝ} (ha : 0 < a) (p : P) (hL : lam p = L) :
    w p * Real.sqrt (π / a) ≤ (∫ t : ℝ, cexp (ser w lam (pt c t)) * wt a L (pt c t)).re := by
  classical
  set A := ∑' p, w p * Real.exp (-c * lam p) with hA
  have A0 : 0 ≤ A := tsum_nonneg fun p => mul_nonneg (h0 p) (Real.exp_pos _).le
  have wi : Integrable fun t : ℝ => ‖wt a L (pt c t)‖ := by
    simp only [norm_wt]
    exact (integrable_exp_neg_mul_sq ha).const_mul _
  have wm : Continuous fun t : ℝ => wt a L (pt c t) := (diff_wt a L).continuous.comp (cont_pt c)
  have cF : ∀ F : Finset P, Continuous fun t : ℝ => finiteDirichletSum w lam F (pt c t) := fun F => by
    unfold finiteDirichletSum pt; fun_prop
  have fin : ∀ F : Finset P, p ∈ F →
      w p * Real.sqrt (π / a) ≤ (∫ t : ℝ, cexp (finiteDirichletSum w lam F (pt c t)) * wt a L (pt c t)).re := by
    intro F hp
    have hk : ∀ k : ℕ, ∫ t : ℝ, finiteDirichletSum w lam F (pt c t) ^ k / (k.factorial : ℂ) * wt a L (pt c t) =
        (((∑ g ∈ Fintype.piFinset fun _ : Fin k => F, (∏ i, w (g i)) *
          (Real.sqrt (π / a) * Real.exp (-(L - ∑ i, lam (g i)) ^ 2 / (4 * a)))) / k.factorial : ℝ) : ℂ) := by
      intro k
      have e : ∀ t : ℝ, finiteDirichletSum w lam F (pt c t) ^ k / (k.factorial : ℂ) * wt a L (pt c t) =
          ∑ g ∈ Fintype.piFinset fun _ : Fin k => F,
            ((∏ i, w (g i) : ℝ) : ℂ) / (k.factorial : ℂ) * wt a (L - ∑ i, lam (g i)) (pt c t) := by
        intro t
        rw [finiteDirichletSum, Finset.sum_pow', Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib, ← Complex.exp_sum, wt, wt, Complex.ofReal_prod, mul_div_right_comm, mul_assoc,
          ← Complex.exp_add]
        congr 2
        push_cast
        rw [← Finset.mul_sum]
        ring
      simp only [e]
      rw [integral_finsetSum]
      · simp only [integral_const_mul, gauss _ _ _ ha]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring
      · intro g _
        refine (Integrable.mono' ((integrable_exp_neg_mul_sq ha).const_mul _)
          ((diff_wt a _).continuous.comp (cont_pt c)).aestronglyMeasurable
          (Eventually.of_forall fun t => (norm_wt a _ c t).le)).const_mul _
    have S := hasSum_integral_of_dominated_convergence (μ := (volume : Measure ℝ))
      (F := fun (k : ℕ) (t : ℝ) => finiteDirichletSum w lam F (pt c t) ^ k / (k.factorial : ℂ) * wt a L (pt c t))
      (f := fun t : ℝ => cexp (finiteDirichletSum w lam F (pt c t)) * wt a L (pt c t))
      (fun k t => A ^ k / k.factorial * ‖wt a L (pt c t)‖)
      (fun k => ((((cF F).pow k).div_const _).mul wm).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun t => by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        gcongr
        exact norm_finiteDirichletSum_le h0 hs F t)
      (Eventually.of_forall fun t => (Real.summable_pow_div_factorial A).mul_right _)
      (by
        simp only [tsum_mul_right]
        exact wi.const_mul _)
      (Eventually.of_forall fun t => by
        refine HasSum.mul_right _ ?_
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp _)
    simp only [hk] at S
    have S' := Complex.hasSum_re S
    simp only [Complex.ofReal_re] at S'
    refine le_trans ?_ (le_hasSum S' 1 fun k _ => div_nonneg (Finset.sum_nonneg fun g _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => h0 _) (by positivity)) (by positivity))
    simp only [Nat.factorial_one, Nat.cast_one, div_one, Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun g _ => mul_nonneg (h0 _) (by positivity))
      (Fintype.mem_piFinset.2 fun _ => hp : (fun _ : Fin 1 => p) ∈ Fintype.piFinset fun _ : Fin 1 => F))
    simp [hL]
  have T : Tendsto (fun F : Finset P => (∫ t : ℝ, cexp (finiteDirichletSum w lam F (pt c t)) * wt a L (pt c t)).re) atTop
      (𝓝 (∫ t : ℝ, cexp (ser w lam (pt c t)) * wt a L (pt c t)).re) := by
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp A * ‖wt a L (pt c t)‖) ?_ ?_
      (wi.const_mul _) ?_
    · exact Eventually.of_forall fun F => ((cF F).cexp.mul wm).aestronglyMeasurable
    · refine Eventually.of_forall fun F => Eventually.of_forall fun t => ?_
      rw [norm_mul, Complex.norm_exp]
      gcongr
      exact (Complex.re_le_norm _).trans (norm_finiteDirichletSum_le h0 hs F t)
    · exact Eventually.of_forall fun t => Filter.Tendsto.mul_const _ (Filter.Tendsto.cexp (hasSum_ser h0 hs t))
  exact ge_of_tendsto T ((eventually_ge_atTop {p}).mono fun F hF => fin F (hF (Finset.mem_singleton_self p)))

end conv
end ArtinGaloisProofs.LuoRudnickSarnakBound₂
