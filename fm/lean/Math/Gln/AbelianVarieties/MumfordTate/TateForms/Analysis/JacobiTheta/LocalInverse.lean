import Mathlib

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG
variable {a u v τ : ℂ} {k : ℕ}

variable {f g h : ℂ → ℂ}
theorem ent_cancel (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (n : ∃ z, f z ≠ 0) (e : ∀ z, f z * g z = 0) (z : ℂ) : g z = 0 := by
  obtain ⟨z0, hz0⟩ := n
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ)
      (fun x _ => hf.analyticAt x) (fun x _ => hg.analyticAt x) (fun x _ => e x) isPreconnected_univ with h | h
  · exact absurd (h z0 (Set.mem_univ _)) hz0
  · exact h z (Set.mem_univ _)

theorem exists_eq_const_mul_of_wronskian_eq_zero (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (n : ∃ z, f z ≠ 0) (e : ∀ z, deriv g z * f z = g z * deriv f z) :
    ∃ c, ∀ z, g z = c * f z := by
  obtain ⟨z0, hz0⟩ := n
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.continuous.continuousAt.eventually_ne hz0)
  have hd : ∀ z ∈ Metric.ball z0 r, HasDerivAt (fun w => g w / f w) 0 z := by
    intro z hz
    have := (hg z).hasDerivAt.div (hf z).hasDerivAt (hball z hz)
    convert this using 1
    rw [e z, sub_self, zero_div]
  obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball z0 r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
  refine ⟨c, fun z => ?_⟩
  have hev : g =ᶠ[nhds z0] (fun w => c * f w) := by
    filter_upwards [Metric.ball_mem_nhds z0 hr] with w hw
    have h1 := hc w hw
    have h2 := hball w hw
    field_simp at h1
    rw [h1, mul_comm]
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => hg.analyticAt x)
    (fun x _ => (hf.const_mul c).analyticAt x) hev
  exact congrFun this z

theorem ent_exp (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (n : ∃ z, f z ≠ 0) (n' : ∃ z, g z ≠ 0)
    (e : ∀ z, (g z * deriv (deriv g) z - deriv g z ^ 2) * f z ^ 2 = (f z * deriv (deriv f) z - deriv f z ^ 2) * g z ^ 2) :
    ∃ c α, ∀ z, g z = c * exp (α * z) * f z := by
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have hf' : Differentiable ℂ (deriv f) := hf.deriv
  have nfg : ∃ z, f z * g z ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨z1, hz1⟩ := n'
    exact hz1 (ent_cancel hf hg n hc z1)
  obtain ⟨α, hα⟩ := exists_eq_const_mul_of_wronskian_eq_zero (f := fun z => f z * g z) (g := fun z => deriv g z * f z - g z * deriv f z)
    (hf.mul hg) ((hg'.mul hf).sub (hg.mul hf')) nfg (by
      intro z
      have d1 : deriv (fun z => f z * g z) z = deriv f z * g z + f z * deriv g z :=
        ((hf z).hasDerivAt.mul (hg z).hasDerivAt).deriv
      have d2 : deriv (fun z => deriv g z * f z - g z * deriv f z) z =
          (deriv (deriv g) z * f z + deriv g z * deriv f z) - (deriv g z * deriv f z + g z * deriv (deriv f) z) :=
        (((hg' z).hasDerivAt.mul (hf z).hasDerivAt).sub ((hg z).hasDerivAt.mul (hf' z).hasDerivAt)).deriv
      rw [d1, d2]
      linear_combination (e z))
  obtain ⟨z0, hz0⟩ := n
  have hF : ∀ z, HasDerivAt (fun y => exp (α * y) * f y)
      (exp (α * z) * (α * 1) * f z + exp (α * z) * deriv f z) z := fun z =>
    (((hasDerivAt_id' z).const_mul α).cexp).mul (hf z).hasDerivAt
  obtain ⟨c, hc⟩ := exists_eq_const_mul_of_wronskian_eq_zero (f := fun y => exp (α * y) * f y) (g := g)
    (fun z => (hF z).differentiableAt) hg ⟨z0, mul_ne_zero (exp_ne_zero _) hz0⟩ (by
      intro z
      rw [(hF z).deriv]
      linear_combination exp (α * z) * hα z)
  exact ⟨c, α, fun z => by rw [hc z]; ring⟩

theorem loc_inv {z : ℂ} (hf : AnalyticAt ℂ f z) (n : deriv f z ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s 0 ∧ s 0 = z ∧
    HasDerivAt s (deriv f z)⁻¹ 0 ∧ ∀ᶠ ξ in nhds 0, f (s ξ) = f z + ξ := by
  let r := hf.hasStrictDerivAt.localInverse _ _ _ n
  have ha : AnalyticAt ℂ r (f z) := hf.analyticAt_localInverse n
  have hd : HasStrictDerivAt r (deriv f z)⁻¹ (f z) := HasStrictDerivAt.to_localInverse hf.hasStrictDerivAt n
  have h0 : r (f z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have hri : ∀ᶠ x in nhds (f z), f (r x) = x := HasStrictDerivAt.eventually_right_inverse hf.hasStrictDerivAt n
  have ht : Filter.Tendsto (fun ξ : ℂ => f z + ξ) (nhds 0) (nhds (f z)) := by
    have : Filter.Tendsto (fun ξ : ℂ => f z + ξ) (nhds 0) (nhds (f z + 0)) :=
      (continuous_const.add continuous_id).tendsto (0 : ℂ)
    rwa [add_zero] at this
  have ha' : AnalyticAt ℂ r (f z + 0) := by rw [add_zero]; exact ha
  have hd' : HasDerivAt r (deriv f z)⁻¹ (f z + 0) := by rw [add_zero]; exact hd.hasDerivAt
  refine ⟨fun ξ => r (f z + ξ), ?_, ?_, ?_, ht.eventually hri⟩
  · exact ha'.comp (analyticAt_const.add analyticAt_id)
  · show r (f z + 0) = z
    rw [add_zero]; exact h0
  · have := hd'.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_add (f z))
    rw [mul_one] at this
    exact this

end MumfordTateTateForms.LG
