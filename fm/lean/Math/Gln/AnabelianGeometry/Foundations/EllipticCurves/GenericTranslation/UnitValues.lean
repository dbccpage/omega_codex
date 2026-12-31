import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels

section R
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem norm_eval_le_one_of_coeff_le_one (P : S[X]) (hP : ∀ n, ‖P.coeff n‖ ≤ 1) {a : S} (ha : ‖a‖ ≤ 1) : ‖P.eval a‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hP i) (by positivity) (pow_le_one₀ (norm_nonneg _) ha)

theorem norm_coeff_mul_le_one₅ (P Q : S[X]) (hP : ∀ n, ‖P.coeff n‖ ≤ 1) (hQ : ∀ n, ‖Q.coeff n‖ ≤ 1) :
    ∀ n, ‖(P * Q).coeff n‖ ≤ 1 := by
  intro n
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hP _) (norm_nonneg _) (hQ _)

theorem exists_norm_eval_eq_one [IsAlgClosed S] (Q : S[X]) (hd : 0 < Q.natDegree) (hl : ‖Q.leadingCoeff‖ = 1)
    (hc : ∀ n, ‖Q.coeff n‖ ≤ 1) : ∃ a, ‖a‖ ≤ 1 ∧ ‖Q.eval a‖ = 1 := by
  have hQ0 : Q ≠ 0 := ne_zero_of_natDegree_gt hd
  have hdp : 0 < Q.degree := by
    rw [degree_eq_natDegree hQ0]
    exact_mod_cast hd
  have hdeg : (Q - C Q.leadingCoeff).degree ≠ 0 := by
    rw [degree_sub_C hdp]
    exact ne_of_gt hdp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdeg
  have hev : Q.eval a = Q.leadingCoeff := by
    have := ha
    rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at this
    exact this
  refine ⟨a, ?_, by rw [hev, hl]⟩
  by_contra h
  push_neg at h
  obtain ⟨d, hd'⟩ : ∃ d, Q.natDegree = d + 1 := ⟨Q.natDegree - 1, by omega⟩
  have hsplit : Q.eval a = Q.coeff (d + 1) * a ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), Q.coeff i * a ^ i := by
    rw [eval_eq_sum_range, hd', Finset.sum_range_succ, add_comm]
  have h1 : 1 ≤ ‖a‖ := h.le
  have hR : ‖∑ i ∈ Finset.range (d + 1), Q.coeff i * a ^ i‖ ≤ ‖a‖ ^ d := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d := by
      have := Finset.mem_range.1 hi
      omega
    calc ‖Q.coeff i‖ * ‖a‖ ^ i ≤ 1 * ‖a‖ ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = ‖a‖ ^ i := one_mul _
      _ ≤ ‖a‖ ^ d := pow_le_pow_right₀ h1 hi'
  have hlead : ‖Q.coeff (d + 1) * a ^ (d + 1)‖ = ‖a‖ ^ (d + 1) := by
    rw [norm_mul, norm_pow, ← hd', ← leadingCoeff, hl, one_mul]
  have hlt : ‖a‖ ^ d < ‖a‖ ^ (d + 1) := pow_lt_pow_right₀ h (by omega)
  have hsum : ‖Q.eval a‖ = ‖a‖ ^ (d + 1) := by
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hlead]; linarith), hlead]
    exact max_eq_left (by linarith)
  rw [hev, hl] at hsum
  have : 1 < ‖a‖ ^ (d + 1) := one_lt_pow₀ h (by omega)
  linarith

theorem exists_forall_norm_eval_eq_one [IsAlgClosed S] {ι : Type} (s : Finset ι) (P : ι → S[X])
    (hl : ∀ i ∈ s, ‖(P i).leadingCoeff‖ = 1) (hc : ∀ i ∈ s, ∀ n, ‖(P i).coeff n‖ ≤ 1)
    (hne : ∃ i ∈ s, 0 < (P i).natDegree) : ∃ a, ‖a‖ ≤ 1 ∧ ∀ i ∈ s, ‖(P i).eval a‖ = 1 := by
  have hP0 : ∀ i ∈ s, P i ≠ 0 := fun i hi h0 => by
    have := hl i hi
    rw [h0, leadingCoeff_zero, norm_zero] at this
    exact zero_ne_one this
  have hQl : ‖(∏ i ∈ s, P i).leadingCoeff‖ = 1 := by
    rw [leadingCoeff_prod, norm_prod]
    exact Finset.prod_eq_one fun i hi => hl i hi
  have hQc : ∀ n, ‖(∏ i ∈ s, P i).coeff n‖ ≤ 1 := by
    refine Finset.prod_induction P (fun Q => ∀ n, ‖Q.coeff n‖ ≤ 1) (fun A B hA hB => norm_coeff_mul_le_one₅ A B hA hB)
      (fun n => ?_) (fun i hi => hc i hi)
    rw [coeff_one]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  have hQd : 0 < (∏ i ∈ s, P i).natDegree := by
    rw [natDegree_prod s P hP0]
    obtain ⟨i, hi, hpos⟩ := hne
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _) hi)
  obtain ⟨a, ha, hQa⟩ := exists_norm_eval_eq_one _ hQd hQl hQc
  refine ⟨a, ha, fun i hi => le_antisymm (norm_eval_le_one_of_coeff_le_one _ (hc i hi) ha) ?_⟩
  rw [eval_prod, norm_prod, ← Finset.mul_prod_erase s _ hi] at hQa
  have hrest : ∏ k ∈ s.erase i, ‖(P k).eval a‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k hk => norm_eval_le_one_of_coeff_le_one _ (hc k (Finset.mem_of_mem_erase hk)) ha
  nlinarith [norm_nonneg ((P i).eval a), Finset.prod_nonneg (s := s.erase i) (fun k _ => norm_nonneg ((P k).eval a))]
end R

end PadicSections.G.LocalCurveModels
