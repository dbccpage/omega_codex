import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Basic
open Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas

theorem add_ne_zero_of_norm_lt₂ {x y : ℂ} (h : ‖y‖ < ‖x‖) : x + y ≠ 0 := by
  intro h0
  have : y = -x := by linear_combination h0
  rw [this, norm_neg] at h
  exact lt_irrefl _ h

theorem eventually_ne_zero_and_norm_lt (r : ℝ) (hr : 0 < r) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 ∧ ‖w‖ < r := by
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < r :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) (fun w hw => mem_ball_zero_iff.mp hw)
  exact (eventually_mem_nhdsWithin).and (h1.filter_mono nhdsWithin_le_nhds)

theorem norm_mul_mul_le_of_norm_le (k a w : ℂ) (R : ℝ) (hk : ‖k‖ ≤ R) :
    ‖k * a * w‖ ≤ (|R| + 1) * (‖a‖ + 1) * ‖w‖ := by
  rw [norm_mul, norm_mul]
  have h1 : ‖k‖ ≤ |R| + 1 := by linarith [le_abs_self R]
  have h2 : ‖a‖ ≤ ‖a‖ + 1 := by linarith
  gcongr

theorem monomial_add_mul_affine_ne_zero (d : ℕ) (a b c : ℂ) (hn : a = 0 → b = 0 → c ≠ 0) (θ R : ℝ) (hθ : 0 < θ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ k : ℂ, k ≠ 0 → ‖k‖ ≤ R →
      (-c / b ≠ 0 → θ ≤ ‖k - -c / b‖) → c * w ^ d + k * w ^ d * (a * w + b) ≠ 0 := by
  have M0 : 0 < (|R| + 1) * (‖a‖ + 1) := by positivity
  suffices H : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 ∧ ∀ k : ℂ, k ≠ 0 → ‖k‖ ≤ R →
      (-c / b ≠ 0 → θ ≤ ‖k - -c / b‖) → c + k * (a * w + b) ≠ 0 by
    filter_upwards [H] with w hw k hk hR hK
    have e : c * w ^ d + k * w ^ d * (a * w + b) = w ^ d * (c + k * (a * w + b)) := by ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ hw.1) (hw.2 k hk hR hK)
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · have ha : a ≠ 0 := fun ha => hn ha hb hc
      filter_upwards [eventually_ne_zero_and_norm_lt 1 one_pos] with w hw
      refine ⟨hw.1, fun k hk _ _ => ?_⟩
      rw [hb, hc]
      simpa using And.intro hk (And.intro ha hw.1)
    · have hr : 0 < ‖c‖ / ((|R| + 1) * (‖a‖ + 1)) := div_pos (norm_pos_iff.mpr hc) M0
      filter_upwards [eventually_ne_zero_and_norm_lt _ hr] with w hw
      refine ⟨hw.1, fun k hk hR _ => ?_⟩
      have e : c + k * (a * w + b) = c + k * a * w := by rw [hb]; ring
      rw [e]
      apply add_ne_zero_of_norm_lt₂
      have := norm_mul_mul_le_of_norm_le k a w R hR
      have h2 := (lt_div_iff₀ M0).mp hw.2
      linarith
  · by_cases hc : c = 0
    · have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hr : 0 < ‖b‖ / (‖a‖ + 1) := div_pos hbn (by positivity)
      filter_upwards [eventually_ne_zero_and_norm_lt _ hr] with w hw
      refine ⟨hw.1, fun k hk _ _ => ?_⟩
      rw [hc, zero_add]
      refine mul_ne_zero hk ?_
      rw [add_comm]
      apply add_ne_zero_of_norm_lt₂
      have h2 := (lt_div_iff₀ (by positivity : (0:ℝ) < ‖a‖ + 1)).mp hw.2
      rw [norm_mul]
      nlinarith [norm_nonneg a, norm_nonneg w]
    · have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hκ : -c / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
      have hr : 0 < ‖b‖ * θ / ((|R| + 1) * (‖a‖ + 1)) := div_pos (mul_pos hbn hθ) M0
      filter_upwards [eventually_ne_zero_and_norm_lt _ hr] with w hw
      refine ⟨hw.1, fun k hk hR hK => ?_⟩
      have e : c + k * (a * w + b) = b * (k - -c / b) + k * a * w := by field_simp; ring
      rw [e]
      apply add_ne_zero_of_norm_lt₂
      have := norm_mul_mul_le_of_norm_le k a w R hR
      have h2 := (lt_div_iff₀ M0).mp hw.2
      have h4 : ‖b‖ * θ ≤ ‖b * (k - -c / b)‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK hκ) (norm_nonneg b)
      nlinarith
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
