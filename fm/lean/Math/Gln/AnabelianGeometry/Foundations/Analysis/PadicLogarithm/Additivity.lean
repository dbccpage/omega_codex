import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.LimitFormula
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.BinomialIdentity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_N3_Msec
variable {K : Type} [NormedCommRing K] [IsUltrametricDist K] {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l)
include hp hl

theorem padicLogarithm_mem_closed_subring [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (R : Subring K) (hR : IsClosed (R : Set K))
    (hiR : Ring.inverse (l : K) ∈ R) (u : K) (hu : ‖u - 1‖ < 1) (huR : u ∈ R) : lo l u ∈ R := by
  refine hR.mem_of_tendsto (tendsto_logarithm_approx hp hl h1 hI u hu) (Eventually.of_forall fun n => ?_)
  exact R.mul_mem (R.pow_mem hiR n) (R.sub_mem (R.pow_mem huR _) R.one_mem)

theorem padicLogarithm_mul [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (u v : K) (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) :
    lo l (u * v) = lo l u + lo l v := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0:ℝ) < l := by linarith
  have hil : 1 / (l : ℝ) < 1 := by rw [div_lt_one hl0]; exact hl1
  have hil0 : 0 < 1 / (l : ℝ) := by positivity
  set f : K → ℕ → K := fun w n => Ring.inverse (l : K) ^ n * (w ^ l ^ n - 1) with hf
  have hcu := tendsto_logarithm_approx hp hl h1 hI u hu
  have hcv := tendsto_logarithm_approx hp hl h1 hI v hv
  have hprod : Tendsto (fun n => f u n * f v n) atTop (nhds (lo l u * lo l v)) := hcu.mul hcv
  have hsmall : Tendsto (fun n => (((l ^ n : ℕ)) : K) * (f u n * f v n)) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n => ‖f u n * f v n‖ * (1 / (l : ℝ)) ^ n) (fun n => ?_) ?_
    · rw [norm_prime_pow_mul hl, one_div_pow]; ring_nf; exact le_refl _
    · simpa using hprod.norm.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hil0.le hil)
  have hid : ∀ n, f (u * v) n = f u n + f v n + (((l ^ n : ℕ)) : K) * (f u n * f v n) := by
    intro n
    have hN : Ring.inverse (l : K) ^ n * (((l ^ n : ℕ)) : K) = 1 := by
      push_cast; rw [← mul_pow, Ring.inverse_mul_cancel _ hI, one_pow]
    simp only [hf]
    rw [mul_pow]
    linear_combination (-(Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1) * (v ^ l ^ n - 1))) * hN
  have ht : Tendsto (f (u * v)) atTop (nhds (lo l u + lo l v)) := by
    have := (hcu.add hcv).add hsmall
    rw [add_zero] at this
    exact this.congr (fun n => (hid n).symm)
  exact ht.limUnder_eq
end LtL_N3_Msec
end PadicSections.G.LocalCurveModels
