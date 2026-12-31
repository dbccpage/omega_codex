import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part03
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas

theorem norm_mul_pow_mul_affine_le (k a b w : ℂ) (R : ℝ) (m : ℕ) (hm : m ≠ 0) (hk : ‖k‖ ≤ R) (hw : ‖w‖ ≤ 1) :
    ‖k * w ^ m * (a * w + b)‖ ≤ (|R| + 1) * (‖a‖ + ‖b‖ + 1) * ‖w‖ := by
  have h0 : ‖w‖ ^ m ≤ ‖w‖ := pow_le_of_le_one (norm_nonneg w) hw hm
  have h1 : ‖a * w + b‖ ≤ ‖a‖ + ‖b‖ + 1 := by
    calc ‖a * w + b‖ ≤ ‖a * w‖ + ‖b‖ := norm_add_le _ _
      _ = ‖a‖ * ‖w‖ + ‖b‖ := by rw [norm_mul]
      _ ≤ ‖a‖ * 1 + ‖b‖ := by gcongr
      _ ≤ ‖a‖ + ‖b‖ + 1 := by linarith
  have h2 : ‖k‖ ≤ |R| + 1 := by linarith [le_abs_self R]
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖k‖ * ‖w‖ ^ m * ‖a * w + b‖ ≤ (|R| + 1) * ‖w‖ * (‖a‖ + ‖b‖ + 1) := by gcongr
    _ = (|R| + 1) * (‖a‖ + ‖b‖ + 1) * ‖w‖ := by ring

theorem eventually_eval_add_mul_pow_mul_affine_ne_zero (d : ℕ) (Q : ℂ[X]) (a b : ℂ) (j : ℕ) (hj : j < d) (hc : Q.coeff j ≠ 0) (R : ℝ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ k : ℂ, ‖k‖ ≤ R → Q.eval w + k * w ^ d * (a * w + b) ≠ 0 := by
  have hQ : Q ≠ 0 := fun h => hc (by simp [h])
  have hn : Q.natTrailingDegree ≤ j := natTrailingDegree_le_of_ne_zero hc
  have htc : Q.coeff Q.natTrailingDegree ≠ 0 := fun h => hQ (trailingCoeff_eq_zero.mp h)
  obtain ⟨Q', hQ'⟩ : X ^ Q.natTrailingDegree ∣ Q := by
    rw [X_pow_dvd_iff]; intro i hi; exact coeff_eq_zero_of_lt_natTrailingDegree hi
  generalize Q.natTrailingDegree = n at hn htc hQ'
  have hc0 : Q'.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    have e : Q.coeff n = Q'.coeff 0 := by
      rw [hQ', coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    rw [← e]; exact htc
  have hcn : 0 < ‖Q'.eval 0‖ := norm_pos_iff.mpr hc0
  have M0 : 0 < (|R| + 1) * (‖a‖ + ‖b‖ + 1) := by positivity
  have hr : 0 < min 1 (‖Q'.eval 0‖ / (2 * ((|R| + 1) * (‖a‖ + ‖b‖ + 1)))) :=
    lt_min one_pos (by positivity)
  have h1 := Metric.tendsto_nhds.mp ((Q'.continuous.tendsto 0)) (‖Q'.eval 0‖ / 2) (by positivity)
  filter_upwards [eventually_ne_zero_and_norm_lt _ hr, h1.filter_mono nhdsWithin_le_nhds] with w hw hd k hk
  have e : Q.eval w + k * w ^ d * (a * w + b) =
      w ^ n * (Q'.eval w + k * w ^ (d - n) * (a * w + b)) := by
    have ep : w ^ d = w ^ n * w ^ (d - n) := by
      rw [← pow_add]; congr 1; omega
    conv_lhs => rw [hQ']
    rw [eval_mul, eval_pow, eval_X, ep]; ring
  rw [e]
  refine mul_ne_zero (pow_ne_zero _ hw.1) (add_ne_zero_of_norm_lt₂ ?_)
  have hw1 : ‖w‖ ≤ 1 := le_trans hw.2.le (min_le_left _ _)
  have hw2 : ‖w‖ < ‖Q'.eval 0‖ / (2 * ((|R| + 1) * (‖a‖ + ‖b‖ + 1))) := lt_of_lt_of_le hw.2 (min_le_right _ _)
  have b1 := norm_mul_pow_mul_affine_le k a b w R (d - n) (by omega) hk hw1
  have b2 := (lt_div_iff₀ (by positivity)).mp hw2
  rw [dist_eq_norm] at hd
  have b3 : ‖Q'.eval 0‖ - ‖Q'.eval w‖ ≤ ‖Q'.eval w - Q'.eval 0‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  nlinarith
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
