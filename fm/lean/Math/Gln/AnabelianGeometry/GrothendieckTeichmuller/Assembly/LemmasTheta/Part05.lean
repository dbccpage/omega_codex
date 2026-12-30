import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part04
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas

theorem eventually_eval_add_monomial_linear_ne_zero (d : ℕ) (Q : ℂ[X]) (a b : ℂ) (hQ : Q.natDegree ≤ d)
    (hn : a = 0 → b = 0 → Q ≠ 0) (θ R : ℝ) (hθ : 0 < θ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ k : ℂ, k ≠ 0 → ‖k‖ ≤ R →
      (-(Q.coeff d) / b ≠ 0 → θ ≤ ‖k - -(Q.coeff d) / b‖) →
      Q.eval w + k * w ^ d * (a * w + b) ≠ 0 := by
  by_cases hA : ∃ j < d, Q.coeff j ≠ 0
  · obtain ⟨j, hj, hc⟩ := hA
    filter_upwards [eventually_eval_add_mul_pow_mul_affine_ne_zero d Q a b j hj hc R] with w hw k _ hk _ using hw k hk
  · push_neg at hA
    have e : Q = C (Q.coeff d) * X ^ d := by
      ext i
      rw [coeff_C_mul_X_pow]
      rcases lt_trichotomy i d with h | h | h
      · rw [if_neg h.ne, hA i h]
      · rw [if_pos h, h]
      · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h)]
    have hn' : a = 0 → b = 0 → Q.coeff d ≠ 0 := fun ha hb h =>
      hn ha hb (by rw [e, h, C_0, zero_mul])
    filter_upwards [monomial_add_mul_affine_ne_zero d a b (Q.coeff d) hn' θ R hθ] with w hw k hk hR hK
    have ev : Q.eval w = Q.coeff d * w ^ d := by
      conv_lhs => rw [e]
      simp
    rw [ev]
    exact hw k hk hR hK
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
