import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConvolutionEigenspaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ClassPoleComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.ForcedZeros GeneralLinearForms.RankinSelbergIntegrals

theorem cmp (H H₁ : ℂ → ℂ) (u σ₀ R : ℝ) (hσ : 1 ≤ σ₀) (hR : σ₀ + 2 < R)
    (hH : DifferentiableOn ℂ H {s | 0 < s.re ∧ ‖s‖ < R}) (hH₁ : DifferentiableOn ℂ H₁ {s | 0 < s.re}) (h1 : H₁ 1 ≠ 0)
    (he : ∀ s : ℂ, σ₀ < s.re → ‖s‖ < R → H s / (s - (1 + u * I)) = H₁ s / (s - 1)) : u = 0 ∧ H 1 ≠ 0 := by
  set Ω : Set ℂ := {s | 0 < s.re ∧ ‖s‖ < R} with hΩ
  have hΩo : IsOpen Ω := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hΩc : Convex ℝ Ω := by
    have e : Ω = {s : ℂ | 0 < s.re} ∩ Metric.ball 0 R := by
      ext s; simp [hΩ, Metric.mem_ball, dist_zero_right]
    rw [e]
    exact (convex_halfSpace_re_gt 0).inter (convex_ball 0 R)
  have sub : Ω ⊆ {s : ℂ | 0 < s.re} := fun s hs => hs.1
  have aF : AnalyticOnNhd ℂ (fun s => H s * (s - 1)) Ω :=
    (hH.mul ((differentiable_id.sub_const 1).differentiableOn)).analyticOnNhd hΩo
  have aG : AnalyticOnNhd ℂ (fun s => H₁ s * (s - (1 + u * I))) Ω :=
    ((hH₁.mono sub).mul ((differentiable_id.sub_const _).differentiableOn)).analyticOnNhd hΩo
  set z₀ : ℂ := ((σ₀ + 1 : ℝ) : ℂ) with hz₀
  have nz₀ : ‖z₀‖ = σ₀ + 1 := by rw [hz₀, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz₀Ω : z₀ ∈ Ω := ⟨by rw [hz₀, ofReal_re]; linarith, by rw [nz₀]; linarith⟩
  have ev : (fun s => H s * (s - 1)) =ᶠ[𝓝 z₀] fun s => H₁ s * (s - (1 + u * I)) := by
    have o : IsOpen {s : ℂ | σ₀ < s.re ∧ ‖s‖ < R} := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    have m : z₀ ∈ {s : ℂ | σ₀ < s.re ∧ ‖s‖ < R} := ⟨by rw [hz₀, ofReal_re]; linarith, by rw [nz₀]; linarith⟩
    filter_upwards [o.mem_nhds m] with s hs
    have a1 : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hs.1]
    have a2 : s - (1 + u * I) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hs.1]
    have := he s hs.1 hs.2
    rw [div_eq_div_iff a2 a1] at this
    exact this
  have eq := aF.eqOn_of_preconnected_of_eventuallyEq aG hΩc.isPreconnected hz₀Ω ev
  have m1 : (1 : ℂ) ∈ Ω := ⟨by simp, by rw [norm_one]; linarith⟩
  have u0 : u = 0 := by
    have := eq m1
    simp only [sub_self, mul_zero] at this
    have h2 := (mul_eq_zero.1 this.symm).resolve_left h1
    have := congrArg Complex.im h2
    simpa using this
  refine ⟨u0, ?_⟩
  have evp : H =ᶠ[𝓝[≠] (1 : ℂ)] H₁ := by
    filter_upwards [nhdsWithin_le_nhds (hΩo.mem_nhds m1), self_mem_nhdsWithin] with s hs hs1
    have := eq hs
    simp only [u0, ofReal_zero, zero_mul, add_zero] at this
    exact mul_right_cancel₀ (sub_ne_zero.2 hs1) this
  have c1 : Tendsto H (𝓝[≠] (1 : ℂ)) (𝓝 (H 1)) :=
    ((hH.differentiableAt (hΩo.mem_nhds m1)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have c2 : Tendsto H₁ (𝓝[≠] (1 : ℂ)) (𝓝 (H₁ 1)) :=
    (((hH₁.mono sub).differentiableAt (hΩo.mem_nhds m1)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [tendsto_nhds_unique (c1.congr' evp) c2]
  exact h1

theorem main : RankinSelbergIntegrals.St_self → ForcedZeros.St_rs1 → OrthogonalTranslatesRankinSelbergData → St_no := by
  intro hself hrs hD k _ _ _ _ f φ ψ hφ hψ
  by_contra hne
  push_neg at hne
  obtain ⟨d, η', φ', C₀, ok, ok2, fc, rl, cusp, orth⟩ := hD k f φ ψ hφ hψ hne
  obtain ⟨u, σ₀, hσ, hR⟩ := hrs k f.n d η' (cj d.A) φ' C₀ _ ok ok2 fc rl
  obtain ⟨B', H, hHd, -, hprod, hP⟩ := hR (σ₀ + 3) (by linarith)
  obtain ⟨-, H₁, hH₁d, hH₁1, hprod₁⟩ := hself k d.S d.A cusp
  have upd : Function.update (fun w Y => eulerFactorPolynomial (ten (d.A w) (cj d.A w)) Y) d.v (eulerFactorPolynomial (ten (d.A d.v) (cj d.A d.v))) =
      fun w Y => eulerFactorPolynomial (ten (d.A w) (cj d.A w)) Y := by
    funext w
    by_cases h : w = d.v
    · subst h; simp
    · simp [h]
  rw [upd] at hprod
  obtain ⟨u0, h1⟩ := cmp H H₁ u σ₀ (σ₀ + 3) hσ (by linarith) hHd hH₁d hH₁1 fun s hs hn =>
    (hprod s hs hn).unique (hprod₁ s (by linarith))
  subst u0
  have e : (1 : ℂ) + ((0 : ℝ) : ℂ) * I = 1 := by simp
  rw [e] at hP
  obtain ⟨w, hw, y, -, hy⟩ := hP (by rw [norm_one]; linarith) h1
  exact hy (orth w hw y)

end GeneralLinearForms.Proofs₂.ClassPoleComparison
