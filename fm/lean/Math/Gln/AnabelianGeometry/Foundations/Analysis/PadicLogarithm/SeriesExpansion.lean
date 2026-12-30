import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.BinomialIdentity
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.BinomialCongruence
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.LimitFormula
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_N3_Ssec
variable {K : Type} [NormedCommRing K] [IsUltrametricDist K] {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l)
include hp hl

theorem norm_binomial_sub_logarithm_term_le [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (n k : ℕ) (x : K) (hx : ‖x‖ ≤ 1) :
    ‖((((l ^ n - 1).choose k : ℕ) : K) - (-1) ^ k) * (Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1))‖
      ≤ ((k + 1).factorial : ℝ) / (l : ℝ) ^ n := by
  have hn1 : l ^ n - 1 + 1 = l ^ n := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
  obtain ⟨t, ht⟩ := succ_dvd_factorial_mul_choose_sub (l ^ n - 1) k
  rw [hn1] at ht
  set v := Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1) with hv
  obtain ⟨hF, hFb⟩ := isUnit_natCast_and_norm_inverse_mul_le hp hl h1 hI k.factorial (Nat.factorial_ne_zero k)
  have htK : ((k.factorial : ℕ) : K) * ((((l ^ n - 1).choose k : ℕ) : K) - (-1) ^ k) = (((l ^ n : ℕ)) : K) * (t : K) := by
    have := congrArg (fun z : ℤ => (z : K)) ht
    push_cast at this ⊢; exact this
  have e : ((((l ^ n - 1).choose k : ℕ) : K) - (-1) ^ k) * v = (((l ^ n : ℕ)) : K) * ((t : K) * (Ring.inverse ((k.factorial : ℕ) : K) * v)) := by
    calc ((((l ^ n - 1).choose k : ℕ) : K) - (-1) ^ k) * v
        = (Ring.inverse ((k.factorial : ℕ) : K) * ((k.factorial : ℕ) : K)) * ((((l ^ n - 1).choose k : ℕ) : K) - (-1) ^ k) * v := by
          rw [Ring.inverse_mul_cancel _ hF, one_mul]
      _ = Ring.inverse ((k.factorial : ℕ) : K) * (((k.factorial : ℕ) : K) * ((((l ^ n - 1).choose k : ℕ) : K) - (-1) ^ k)) * v := by ring
      _ = _ := by rw [htK]; ring
  rw [e, norm_prime_pow_mul hl]
  have hl0 : (0:ℝ) < (l : ℝ) ^ n := pow_pos (by exact_mod_cast hp.pos) n
  gcongr
  refine (norm_intCast_mul_le t _).trans ((hFb v).trans ?_)
  have hvb := norm_logarithm_term_le hp hl h1 hI k x
  have hxk : ‖x‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  rw [Nat.factorial_succ]; push_cast
  calc (k.factorial : ℝ) * ‖v‖ ≤ (k.factorial : ℝ) * ((k + 1) * ‖x‖ ^ (k + 1)) := by gcongr
    _ ≤ (k.factorial : ℝ) * ((k + 1) * 1) := by gcongr
    _ = _ := by ring

theorem norm_choose_sub_mul_log_term_le [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (N k : ℕ) (x : K) :
    ‖(((N.choose k : ℕ) : K) - (-1) ^ k) * (Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1))‖ ≤ (k + 1) * ‖x‖ ^ (k + 1) := by
  have e : (((N.choose k : ℕ) : K) - (-1) ^ k) = (((N.choose k : ℤ) - (-1) ^ k : ℤ) : K) := by push_cast; ring
  rw [e]
  exact (norm_intCast_mul_le _ _).trans (norm_logarithm_term_le hp hl h1 hI k x)
theorem hasSum_padicLogarithm_alternating [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (u : K) (hu : ‖u - 1‖ < 1) :
    HasSum (fun k : ℕ => (-1 : K) ^ k * (Ring.inverse ((k + 1 : ℕ) : K) * (u - 1) ^ (k + 1))) (lo l u) := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0:ℝ) < l := by linarith
  have hil : 1 / (l : ℝ) < 1 := by rw [div_lt_one hl0]; exact hl1
  have hil0 : 0 < 1 / (l : ℝ) := by positivity
  set x := u - 1 with hx
  have hr0 : 0 ≤ ‖x‖ := norm_nonneg _
  set v : ℕ → K := fun k => Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1) with hv
  set g : ℕ → K := fun k => (-1 : K) ^ k * v k with hgdef
  have hT : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ‖x‖ ^ (k + 1)) atTop (nhds 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_self_mul_const_pow_of_lt_one hr0 hu)
    simpa using this
  have hgb : ∀ k, ‖g k‖ ≤ ((k : ℝ) + 1) * ‖x‖ ^ (k + 1) := by
    intro k
    have e : (-1 : K) ^ k = ((((-1 : ℤ) ^ k : ℤ)) : K) := by push_cast; ring
    simp only [hgdef, e]
    exact (norm_intCast_mul_le _ _).trans (norm_logarithm_term_le hp hl h1 hI k x)
  have hg : Summable g := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by rw [Nat.cofinite_eq_atTop]; exact squeeze_zero_norm hgb hT)
  set f : ℕ → K := fun n => Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1) with hf
  have hmain : Tendsto f atTop (nhds (∑' k, g k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have he : 0 < ε / 2 := by positivity
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 ((tendsto_order.1 hT).2 (ε / 2) he)
    have hL : Tendsto (fun n : ℕ => ((K0 + 1).factorial : ℝ) * (1 / (l : ℝ)) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hil0.le hil).const_mul ((K0 + 1).factorial : ℝ)
    obtain ⟨n1, hn1⟩ := eventually_atTop.1 ((tendsto_order.1 hL).2 (ε / 2) he)
    refine ⟨n1, fun n hn => ?_⟩
    have hM : l ^ n - 1 + 1 = l ^ n := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
    have hU : IsUnit ((l ^ n - 1 + 1 : ℕ) : K) := (isUnit_natCast_and_norm_inverse_mul_le hp hl h1 hI _ (by omega)).1
    have hk : ∀ k : ℕ, IsUnit ((k + 1 : ℕ) : K) := fun k => (isUnit_natCast_and_norm_inverse_mul_le hp hl h1 hI _ (by omega)).1
    have hb := inverse_mul_one_add_pow_sub_one_eq_sum_choose (l ^ n - 1) hU hk x
    rw [hM] at hb
    have hfn : f n = ∑ k ∈ Finset.range (l ^ n), (((l ^ n - 1).choose k : ℕ) : K) * v k := by
      rw [← hb, hf]
      simp only [Ring.inverse_pow, Nat.cast_pow]
      rw [hx]; ring_nf
    have hs1 : HasSum (fun k => (((l ^ n - 1).choose k : ℕ) : K) * v k) (f n) := by
      rw [hfn]
      refine hasSum_sum_of_ne_finset_zero (fun k hk' => ?_)
      rw [Finset.mem_range] at hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hs2 := hs1.sub hg.hasSum
    have hbd : ∀ k, ‖(((l ^ n - 1).choose k : ℕ) : K) * v k - g k‖ ≤ ε / 2 := by
      intro k
      have e : (((l ^ n - 1).choose k : ℕ) : K) * v k - g k = ((((l ^ n - 1).choose k : ℕ) : K) - (-1) ^ k) * (Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1)) := by
        simp only [hgdef, hv]; ring
      rw [e]
      by_cases hkk : K0 ≤ k
      · exact (norm_choose_sub_mul_log_term_le hp hl h1 hI _ k x).trans (hK0 k hkk).le
      · push Not at hkk
        refine (norm_binomial_sub_logarithm_term_le hp hl h1 hI n k x hu.le).trans ?_
        have hfac : ((k + 1).factorial : ℝ) ≤ ((K0 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
        have := (hn1 n hn).le
        rw [one_div_pow] at this
        calc ((k + 1).factorial : ℝ) / (l : ℝ) ^ n ≤ ((K0 + 1).factorial : ℝ) / (l : ℝ) ^ n := by gcongr
          _ = ((K0 + 1).factorial : ℝ) * (1 / (l : ℝ) ^ n) := by ring
          _ ≤ ε / 2 := this
    have hn2 := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg he.le hbd
    rw [hs2.tsum_eq] at hn2
    rw [dist_eq_norm]; linarith
  have heq : lo l u = ∑' k, g k := tendsto_nhds_unique (tendsto_logarithm_approx hp hl h1 hI u hu) hmain
  rw [heq]; exact hg.hasSum

theorem hasSum_padicLogarithm_one_sub [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (u : K) (hu : ‖u - 1‖ < 1) :
    HasSum (fun n : ℕ => -(Ring.inverse ((n + 1 : ℕ) : K) * (1 - u) ^ (n + 1))) (lo l u) := by
  convert hasSum_padicLogarithm_alternating hp hl h1 hI u hu using 1
  funext n
  rw [show (1 : K) - u = -(u - 1) by ring, neg_pow, pow_succ]; ring
end LtL_N3_Ssec
end PadicSections.G.LocalCurveModels
