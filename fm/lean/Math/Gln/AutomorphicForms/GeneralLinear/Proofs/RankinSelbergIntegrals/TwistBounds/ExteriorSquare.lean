import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExteriorSquareTwistBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem main : St_log → St_ext2 := by
  intro hlog k _ _ S n γ H s₀ σ₀ hsm hs₀ hH hprod s hs
  obtain ⟨hl1, hl2⟩ := hlog k S γ
  set x : ℝ := (2 + s.re) / 2 with hx
  have hx2 : 2 < x := by rw [hx]; linarith
  have hxs : x < s.re := by rw [hx]; linarith
  have hsum := hl1 n 1 x (fun v hv => ⟨(hsm v hv).1, fun z hz => by rw [Real.rpow_one]; exact (hsm v hv).2 z hz⟩)
    (by linarith)
  obtain ⟨-, hd, hp⟩ := hl2 x hsum
  have hU : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const continuous_re
  have hne : ∀ z ∈ {s : ℂ | x < s.re}, z - s₀ ≠ 0 := fun z hz h => by
    have h1 : z.re = 1 := by rw [sub_eq_zero.1 h, hs₀]
    have h2 : x < z.re := hz
    linarith
  have ha1 : AnalyticOnNhd ℂ (fun s => exp (∑' p, ls S γ s p)) {s : ℂ | x < s.re} := (hd.cexp).analyticOnNhd hU
  have ha2 : AnalyticOnNhd ℂ (fun s => H s / (s - s₀)) {s : ℂ | x < s.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hU
    refine (hH.mono fun z hz => ?_).div (differentiableOn_id.sub_const _) hne
    have h2 : x < z.re := hz
    show 0 < z.re
    linarith
  have hz0 : (((max σ₀ x + 1 : ℝ) : ℂ)) ∈ {s : ℂ | x < s.re} := by
    show x < ((max σ₀ x + 1 : ℝ) : ℂ).re
    rw [ofReal_re]; linarith [le_max_right σ₀ x]
  have hev : (fun s => exp (∑' p, ls S γ s p)) =ᶠ[𝓝 (((max σ₀ x + 1 : ℝ) : ℂ))] fun s => H s / (s - s₀) := by
    have hV : IsOpen {s : ℂ | max σ₀ x < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hV.mem_nhds (show max σ₀ x < ((max σ₀ x + 1 : ℝ) : ℂ).re by rw [ofReal_re]; linarith)] with z hz
    have hz' : max σ₀ x < z.re := hz
    exact (hp z (lt_of_le_of_lt (le_max_right _ _) hz')).unique (hprod z (lt_of_le_of_lt (le_max_left _ _) hz'))
  have heq := ha1.eqOn_of_preconnected_of_eventuallyEq ha2 (convex_halfSpace_re_gt x).isPreconnected hz0 hev
  have := hp s hxs
  rw [show exp (∑' p, ls S γ s p) = H s / (s - s₀) from heq hxs] at this
  exact this

end GeneralLinearForms.Proofs₂.ExteriorSquareTwistBound
