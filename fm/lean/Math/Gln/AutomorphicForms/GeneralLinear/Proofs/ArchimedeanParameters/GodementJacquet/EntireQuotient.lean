import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist

open Filter Complex Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterGodementJacquet

theorem identity_theorem_of_eqOn_open {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz : z₀ ∈ U)
    (h : ∀ s ∈ U, f s = g s) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (hf.differentiableOn.analyticOnNhd isOpen_univ) (hg.differentiableOn.analyticOnNhd isOpen_univ)
    (z₀ := z₀) (Filter.eventually_of_mem (hU.mem_nhds hz) h)

theorem id_right {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → f s = g s) : f = g :=
  identity_theorem_of_eqOn_open hf hg (U := {s : ℂ | σ < s.re}) (isOpen_lt continuous_const Complex.continuous_re) (z₀ := ((σ + 1 : ℝ) : ℂ))
    (by simp) h

theorem id_left {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (σ : ℝ) (h : ∀ s : ℂ, s.re < σ → f s = g s) : f = g :=
  identity_theorem_of_eqOn_open hf hg (U := {s : ℂ | s.re < σ}) (isOpen_lt Complex.continuous_re continuous_const) (z₀ := ((σ - 1 : ℝ) : ℂ))
    (by simp) h

theorem glue {α : Type} (I Z : α → ℂ → ℂ) (l : ℂ → ℂ) (σ : ℝ) (hI : ∀ a, Differentiable ℂ (I a)) (hZ : ∀ a, Differentiable ℂ (Z a))
    (h : ∀ a s, σ < s.re → I a s = l s * Z a s) (hne : ∀ s₀, ∃ a, Z a s₀ ≠ 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ a s, I a s = H s * Z a s) ∧ ∀ s, σ < s.re → H s = l s := by
  have cross : ∀ a a' s, I a s * Z a' s = I a' s * Z a s := by
    intro a a' s
    exact congrFun (id_right ((hI a).mul (hZ a')) ((hI a').mul (hZ a)) σ fun s hs => by
      simp only [Pi.mul_apply]; rw [h a s hs, h a' s hs]; ring) s
  choose ch hch using hne
  have hH : ∀ a s, I a s = I (ch s) s / Z (ch s) s * Z a s := by
    intro a s
    rw [div_mul_eq_mul_div, cross (ch s) a s, mul_div_assoc, div_self (hch s), mul_one]
  refine ⟨fun s => I (ch s) s / Z (ch s) s, fun s₀ => ?_, hH, fun s hs => ?_⟩
  · have hnear : ∀ᶠ s in 𝓝 s₀, Z (ch s₀) s ≠ 0 := (hZ (ch s₀)).continuous.continuousAt.eventually_ne (hch s₀)
    refine (((hI (ch s₀)) s₀).div ((hZ (ch s₀)) s₀) (hch s₀)).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with s hs
    rw [Pi.div_apply, eq_div_iff hs]
    exact (hH (ch s₀) s).symm
  · show I (ch s) s / Z (ch s) s = l s
    rw [h _ s hs, mul_div_assoc, div_self (hch s), mul_one]
end GeneralLinearForms.Proofs₂.ParameterGodementJacquet
