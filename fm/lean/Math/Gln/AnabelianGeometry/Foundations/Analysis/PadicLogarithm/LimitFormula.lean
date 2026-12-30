import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.PowerDecay
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_N3_Csec
variable {K : Type} [NormedCommRing K] [IsUltrametricDist K]
variable {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l)
include hp hl

theorem norm_logarithm_approx_succ_sub_le (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (u : K) (hu : ‖u - 1‖ ≤ 1) (n : ℕ) :
    ‖Ring.inverse (l : K) ^ (n + 1) * (u ^ l ^ (n + 1) - 1) - Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1)‖
      ≤ (l : ℝ) ^ (n + 1) * ‖u ^ l ^ n - 1‖ ^ 2 := by
  set y := u ^ l ^ n - 1 with hy
  have hyn : ‖y‖ ≤ 1 := ((norm_pow_prime_pow_succ_sub_one_le hp hl h1 u hu n).2).trans hu
  obtain ⟨T, hT, e, _⟩ := one_add_pow_prime_sub_one_expansion hl h1 y hyn
  have e2 : u ^ l ^ (n + 1) - 1 = (1 + y) ^ l - 1 := by rw [hy, pow_succ, pow_mul]; ring
  have hli : Ring.inverse (l : K) * (l : K) = 1 := Ring.inverse_mul_cancel _ hI
  have e3 : Ring.inverse (l : K) ^ (n + 1) * (u ^ l ^ (n + 1) - 1) - Ring.inverse (l : K) ^ n * y
      = Ring.inverse (l : K) ^ (n + 1) * (y ^ 2 * T) := by
    rw [e2, e]
    calc Ring.inverse (l : K) ^ (n + 1) * ((l : K) * y + y ^ 2 * T) - Ring.inverse (l : K) ^ n * y
        = Ring.inverse (l : K) ^ n * y * (Ring.inverse (l : K) * (l : K) - 1) + Ring.inverse (l : K) ^ (n + 1) * (y ^ 2 * T) := by ring
      _ = _ := by rw [hli]; ring
  rw [e3, norm_inverse_prime_pow_mul hp hl hI]
  gcongr
  calc ‖y ^ 2 * T‖ ≤ ‖y ^ 2‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ ‖y‖ ^ 2 * 1 := mul_le_mul (norm_pow_le' _ (by norm_num)) hT (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem tendsto_logarithm_approx [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (u : K) (hu : ‖u - 1‖ < 1) :
    Tendsto (fun n => Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1)) atTop (nhds (lo l u)) := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0:ℝ) < l := by linarith
  have hil : 1 / (l : ℝ) < 1 := by rw [div_lt_one hl0]; exact hl1
  have hil0 : 0 < 1 / (l : ℝ) := by positivity
  set f : ℕ → K := fun n => Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1) with hf
  obtain ⟨n0, hn0⟩ := exists_norm_pow_prime_pow_sub_one_le hp hl h1 u hu
  have hb : ∀ m, ‖f (m + n0 + 1) - f (m + n0)‖ ≤ (l : ℝ) ^ n0 * (1 / l) * (1 / l) ^ m := by
    intro m
    refine (norm_logarithm_approx_succ_sub_le hp hl h1 hI u hu.le (m + n0)).trans ?_
    have hm := hn0 m
    rw [show n0 + m = m + n0 by ring] at hm
    have hsq : ‖u ^ l ^ (m + n0) - 1‖ ^ 2 ≤ ((1 / (l : ℝ)) ^ (m + 1)) ^ 2 := by gcongr
    have key : (l : ℝ) ^ (m + 1) * (1 / (l : ℝ)) ^ (m + 1) = 1 := by
      rw [← mul_pow]; simp [hl0.ne']
    calc (l : ℝ) ^ (m + n0 + 1) * ‖u ^ l ^ (m + n0) - 1‖ ^ 2
        ≤ (l : ℝ) ^ (m + n0 + 1) * ((1 / (l : ℝ)) ^ (m + 1)) ^ 2 := by gcongr
      _ = (l : ℝ) ^ n0 * ((l : ℝ) ^ (m + 1) * (1 / (l : ℝ)) ^ (m + 1)) * (1 / (l : ℝ)) ^ (m + 1) := by ring
      _ = _ := by rw [key]; ring
  have ht : Tendsto (fun n => f (n + 1) - f n) atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat n0]
    refine squeeze_zero_norm (a := fun m => (l : ℝ) ^ n0 * (1 / l) * (1 / l) ^ m) (fun m => hb m) ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hil0.le hil).const_mul ((l : ℝ) ^ n0 * (1 / l)))
  have hc : CauchySeq f := NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero ht
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨x, hx⟩
end LtL_N3_Csec
end PadicSections.G.LocalCurveModels
