import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Grand.Jacquet

open MeasureTheory Filter Topology Metric

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {K : X → ℂ → ℂ} {z : ℂ}

structure Dominated (K : X → ℂ → ℂ) (μ : Measure X) (z : ℂ) : Prop where
  measurable (w) : AEStronglyMeasurable (K · w) μ
  differentiable (x) : Differentiable ℂ (K x)
  bound : ∃ r > 0, ∃ b, Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖K x w‖ ≤ b x

namespace Dominated

theorem integrable (h : Dominated K μ z) : Integrable (K · z) μ :=
  have ⟨_, p, _, i, l⟩ := h.bound; i.mono' (h.measurable z) (l.mono fun _ l => l z (mem_ball_self p))

protected theorem deriv (h : Dominated K μ z) : Dominated (fun x => deriv (K x)) μ z where
  measurable w := aestronglyMeasurable_of_tendsto_ae (𝓝[≠] w) (f := fun v x => slope (K x) w v)
    (fun v => ((h.measurable v).sub (h.measurable w)).const_smul (v - w)⁻¹) (.of_forall fun x => (h.differentiable x w).hasDerivAt.tendsto_slope)
  differentiable x := (h.differentiable x).deriv
  bound := by
    obtain ⟨r, p, b, i, l⟩ := h.bound
    refine ⟨r / 2, half_pos p, _, i.div_const (r / 2), l.mono fun x l w m => ?_⟩
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos p) (h.differentiable x).diffContOnCl fun v s => l v ?_
    rw [mem_ball] at m ⊢; linarith [dist_triangle v w z, mem_sphere.1 s]

theorem hasDerivAt (h : Dominated K μ z) : HasDerivAt (∫ x, K x · ∂μ) (∫ x, deriv (K x) z ∂μ) z :=
  have ⟨_, p, _, i, l⟩ := h.deriv.bound
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun w x => deriv (K x) w) (ball_mem_nhds z p) (.of_forall h.measurable) h.integrable
    (h.deriv.measurable z) l i (.of_forall fun x w _ => (h.differentiable x w).hasDerivAt)).2

end Dominated

theorem differentiable_integral (h : ∀ z, Dominated K μ z) : Differentiable ℂ (∫ x, K x · ∂μ) := fun z => (h z).hasDerivAt.differentiableAt

theorem dominated_iteratedDeriv (h : Dominated K μ z) (j) : Dominated (fun x => iteratedDeriv j (K x)) μ z := by
  induction j with
  | zero => simpa using h
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem iteratedDeriv_integral (h : ∀ z, Dominated K μ z) (j) : iteratedDeriv j (∫ x, K x · ∂μ) = (∫ x, iteratedDeriv j (K x) · ∂μ) := by
  induction j with
  | zero => simp
  | succ j ih => simp only [iteratedDeriv_succ, ih]; exact funext fun z => (dominated_iteratedDeriv (h z) j).hasDerivAt.deriv

theorem le_order_iff {f : ℂ → ℂ} (d : Differentiable ℂ f) {o : ℕ} : o ≤ analyticOrderAt f z ↔ ∀ j < o, iteratedDeriv j f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (d.analyticAt z)

theorem le_order_integral (h : ∀ z, Dominated K μ z) {o : ℕ} (l : ∀ x, o ≤ analyticOrderAt (K x) z) : o ≤ analyticOrderAt (∫ x, K x · ∂μ) z :=
  (le_order_iff (differentiable_integral h)).2 fun j k => by
    simp [iteratedDeriv_integral h, fun x => (le_order_iff ((h z).differentiable x)).1 (l x) j k]

theorem le_order_mul {f g : ℂ → ℂ} (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z) : analyticOrderAt g z ≤ analyticOrderAt (fun w => f w * g w) z :=
  le_add_self.trans (analyticOrderAt_mul a b).ge

theorem dominated_exp {l : X → ℝ} (m : Measurable l) (e : ∀ x w, K x w = Complex.exp (w * l x) * K x 0) (i : ∀ᶠ w in 𝓝 z, Integrable (K · w) μ) :
    Dominated K μ z := by
  have shift (x v w) : K x w = Complex.exp ((w - v) * l x) * K x v := by rw [e x w, e x v, ← mul_assoc, ← Complex.exp_add, ← add_mul, sub_add_cancel]
  obtain ⟨r, p, k⟩ := nhds_basis_closedBall.eventually_iff.1 i
  refine ⟨fun w => ?_, fun x => by rw [funext (e x)]; fun_prop, r, p, _,
    (k (x := z + r) (by simp [abs_of_pos p])).norm.add (k (x := z - r) (by simp [abs_of_pos p])).norm, .of_forall fun x w h => ?_⟩
  · simp only [shift _ z w]; exact .mul (by fun_prop) i.self_of_nhds.1
  have b := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 h).le)
  have (v) (h : (w - v).re * l x ≤ 0) : ‖K x w‖ ≤ ‖K x v‖ := by
    rw [shift x v w, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 h)
  rw [Complex.sub_re] at b
  obtain s | s := le_total 0 (l x)
  · exact le_add_of_le_of_nonneg (this _ (mul_nonpos_of_nonpos_of_nonneg (by simp; linarith) s)) (norm_nonneg _)
  · exact le_add_of_nonneg_of_le (norm_nonneg _) (this _ (mul_nonpos_of_nonneg_of_nonpos (by simp; linarith) s))

end Grand.Jacquet
