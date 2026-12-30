import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Completion.AutomorphismExtension

namespace AbsoluteGrothendieck.CurvePlaceCharts
open Polynomial Filter Topology

theorem exists_tendsto_of_tendsto_norm_prod_sub {C : Type} [NormedField C] (𝓤 : Ultrafilter ℕ) (x : ℕ → C) (s : Multiset C)
    (h : Tendsto (fun n : ℕ => ‖(s.map fun r : C => x n - r).prod‖) 𝓤 (𝓝 0)) :
    ∃ α : C, Tendsto x 𝓤 (𝓝 α) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, norm_one] at h
    exact absurd (tendsto_nhds_unique tendsto_const_nhds h) one_ne_zero
  | cons r s ih =>
    by_cases hr : Tendsto x 𝓤 (𝓝 r)
    · exact ⟨r, hr⟩
    rw [Metric.tendsto_nhds] at hr
    push Not at hr
    obtain ⟨ε, hε, hf⟩ := hr
    have h2 := h.div_const ε
    rw [zero_div] at h2
    refine ih (squeeze_zero' (Eventually.of_forall fun n : ℕ => norm_nonneg _) (hf.mono fun n hn => ?_) h2)
    rw [le_div_iff₀ hε]
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by rwa [← dist_eq_norm]) (norm_nonneg _)

variable {q : ℕ} [Fact q.Prime]

theorem exists_norm_le_one_monic_relation_of_natDegree_le (N : ℕ) (x : PadicAlgCl q) (h1 : ‖x‖ ≤ 1) (hN : (minpoly ℚ_[q] x).natDegree ≤ N) :
    ∃ a : Fin N → ℚ_[q], ‖a‖ ≤ 1 ∧ x ^ N + ∑ i : Fin N, algebraMap ℚ_[q] (PadicAlgCl q) (a i) * x ^ (i : ℕ) = 0 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[q]) x)
  have hc : ∀ n : ℕ, ‖(minpoly ℚ_[q] x).coeff n‖ ≤ 1 := (spectralValue_le_one_iff hm).1 h1
  let P : ℚ_[q][X] := minpoly ℚ_[q] x * X ^ (N - (minpoly ℚ_[q] x).natDegree)
  have hP : P.Monic := hm.mul (monic_X_pow _)
  have hd : P.natDegree = N := by
    rw [hm.natDegree_mul (monic_X_pow _), natDegree_X_pow]; omega
  have h0 : aeval x P = 0 := by rw [map_mul, minpoly.aeval, zero_mul]
  refine ⟨fun i => P.coeff i, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_, ?_⟩
  · show ‖(minpoly ℚ_[q] x * X ^ _).coeff i‖ ≤ 1
    rw [coeff_mul_X_pow']
    split_ifs
    · exact hc _
    · simp
  · rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hP.coeff_natDegree, hd, one_smul, add_comm,
      Finset.sum_range] at h0
    simpa only [Algebra.smul_def] using h0

theorem exists_tendsto_ultrafilter_of_natDegree_minpoly_le (N : ℕ) (𝓤 : Ultrafilter ℕ) (x : ℕ → PadicAlgCl q) (h1 : ∀ n : ℕ, ‖x n‖ ≤ 1)
    (hN : ∀ n : ℕ, (minpoly ℚ_[q] (x n)).natDegree ≤ N) : ∃ α : PadicAlgCl q, Tendsto x 𝓤 (𝓝 α) := by
  choose a ha hs using fun n : ℕ => exists_norm_le_one_monic_relation_of_natDegree_le N (x n) (h1 n) (hN n)
  obtain ⟨b, -, hb⟩ := (isCompact_closedBall (0 : Fin N → ℚ_[q]) 1).ultrafilter_le_nhds (𝓤.map a)
    (by
      rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
      exact univ_mem' fun n : ℕ => mem_closedBall_zero_iff.2 (ha n))
  have hb' : Tendsto a 𝓤 (𝓝 b) := hb
  let P : (PadicAlgCl q)[X] := X ^ N + ∑ i : Fin N, C (algebraMap ℚ_[q] (PadicAlgCl q) (b i)) * X ^ (i : ℕ)
  have hP : P.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  refine exists_tendsto_of_tendsto_norm_prod_sub 𝓤 x P.roots ?_
  have he : ∀ n : ℕ, (P.roots.map fun r : PadicAlgCl q => x n - r).prod =
      ∑ i : Fin N, algebraMap ℚ_[q] (PadicAlgCl q) (b i - a n i) * x n ^ (i : ℕ) := fun n => by
    rw [← (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP]
    simp only [P, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, map_sub, sub_mul,
      Finset.sum_sub_distrib]
    linear_combination hs n
  simp only [he]
  have ht : Tendsto (fun n : ℕ => (N : ℝ) * ‖b - a n‖) 𝓤 (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hb').const_mul (N : ℝ)
    simpa only [mul_zero, norm_sub_rev] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_sum_le _ _).trans ?_) ht
  refine (Finset.sum_le_card_nsmul _ _ ‖b - a n‖ fun i _ => ?_).trans (by simp)
  rw [norm_mul, norm_pow, norm_algebraMap']
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h1 n))).trans
    (norm_le_pi_norm (b - a n) i)

end AbsoluteGrothendieck.CurvePlaceCharts
