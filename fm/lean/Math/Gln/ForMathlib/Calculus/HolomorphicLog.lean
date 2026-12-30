import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Metric

namespace Science.MeanField

theorem exists_log_on_ball {Ξ : ℂ → ℂ} {c w : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ Ξ (ball c r)) (h0 : ∀ z ∈ ball c r, Ξ z ≠ 0) (hw : Complex.exp w = Ξ c) :
    ∃ F, DifferentiableOn ℂ F (ball c r) ∧ F c = w ∧ ∀ z ∈ ball c r, Complex.exp (F z) = Ξ z := by
  obtain ⟨F, hc, hF⟩ := (((hd.deriv isOpen_ball).div hd h0).isExactOn_ball).with_val_at c w
  refine ⟨F, fun z hz => (hF z hz).differentiableAt.differentiableWithinAt, hc, fun z hz => ?_⟩
  have der : ∀ z ∈ ball c r, HasDerivAt (fun z => Complex.exp (F z) / Ξ z) 0 z := fun z hz => by
    have := h0 z hz
    refine ((hF z hz).cexp.fun_div (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt this).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun z hz => (der z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (der z hz).deriv) hz (mem_ball_self hr)
  rw [hc, hw, div_self (h0 c (mem_ball_self hr)), div_eq_one_iff_eq (h0 z hz)] at this
  exact this

end Science.MeanField
