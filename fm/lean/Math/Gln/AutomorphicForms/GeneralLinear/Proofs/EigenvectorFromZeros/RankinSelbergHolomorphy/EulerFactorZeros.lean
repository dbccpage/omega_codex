import Mathlib

open Complex Polynomial Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy

theorem far_pt (π : ℂ[X]) (hπ : π ≠ 0) (M : ℝ) : ∃ z : ℂ, M < z.re ∧ π.eval z ≠ 0 := by
  by_contra h
  push Not at h
  apply hπ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((M + 1 + n : ℝ) : ℂ)) ?_ ?_
  · intro a b hab
    have : (M + 1 + a : ℝ) = M + 1 + b := Complex.ofReal_injective hab
    exact_mod_cast (add_left_cancel this)
  · intro n
    exact h _ (by rw [Complex.ofReal_re]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

theorem fin (Z H Ef : ℂ → ℂ) (π : ℂ[X]) (x σ : ℝ) (hx : 0 ≤ x) (hZ : Differentiable ℂ Z)
    (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (hE : DifferentiableOn ℂ Ef {s | x < s.re})
    (far : ∀ s : ℂ, σ < s.re → Z s = Ef s * (H s / π.eval s)) (s₀ : ℂ) (hs : x < s₀.re) (hπ : π.eval s₀ ≠ 0)
    (hH0 : H s₀ = 0) : Z s₀ = 0 := by
  have hU : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected {s : ℂ | x < s.re} := (convex_halfSpace_re_gt x).isPreconnected
  have π0 : π ≠ 0 := fun h => hπ (by rw [h]; simp)
  obtain ⟨z₀, hz, hz'⟩ := far_pt π π0 (max σ x)
  have a1 : AnalyticOnNhd ℂ (fun s => Z s * π.eval s) {s : ℂ | x < s.re} :=
    ((hZ.mul π.differentiable).differentiableOn).analyticOnNhd hU
  have a2 : AnalyticOnNhd ℂ (fun s => Ef s * H s) {s : ℂ | x < s.re} :=
    (hE.mul (hH.mono fun s (hs : x < s.re) => lt_of_le_of_lt hx hs)).analyticOnNhd hU
  have ev : (fun s => Z s * π.eval s) =ᶠ[𝓝 z₀] fun s => Ef s * H s := by
    have o1 : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen {s : ℂ | π.eval s ≠ 0} := isOpen_ne_fun π.continuous continuous_const
    filter_upwards [o1.mem_nhds (show σ < z₀.re from lt_of_le_of_lt (le_max_left _ _) hz), o2.mem_nhds hz'] with s h1 h2
    rw [far s h1, mul_assoc, div_mul_cancel₀ _ h2]
  have := a1.eqOn_of_preconnected_of_eventuallyEq a2 hpc
    (show z₀ ∈ {s : ℂ | x < s.re} from lt_of_le_of_lt (le_max_right _ _) hz) ev hs
  simp only [hH0, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_right hπ

theorem re_of (q : ℝ) (hq : 1 < q) (α z s : ℂ) (hz : ‖z‖ = 1) (h : α * z * (q : ℂ) ^ (-s) = 1) :
    s.re = Real.log ‖α‖ / Real.log q := by
  have q0 : 0 < q := by linarith
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, hz, mul_one, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re] at h1
  have a0 : 0 < ‖α‖ := by
    rcases (norm_nonneg α).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h1; exact absurd h1 zero_ne_one
  have h2 := congrArg Real.log h1
  rw [Real.log_mul a0.ne' (Real.rpow_pos_of_pos q0 _).ne', Real.log_rpow q0, Real.log_one] at h2
  have lq : 0 < Real.log q := Real.log_pos hq
  field_simp
  linarith

end GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy
