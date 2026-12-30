import Mathlib
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem ultrametric_norm_sum_le_of_forall_le {ι : Type} (s : Finset ι) (f : ι → S) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_inverse_series_norm_le_one (P : ℕ → S) (h0 : P 0 = 1) (h1 : ∀ n, ‖P n‖ ≤ 1) :
    ∃ Q : ℕ → S, (∀ n, ‖Q n‖ ≤ 1) ∧
      ∀ n, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, P ij.1 * Q ij.2 = if n = 0 then 1 else 0 := by
  set φ : PowerSeries S := PowerSeries.mk P
  have hc : PowerSeries.constantCoeff φ = 1 := by
    simp [φ, h0]
  refine ⟨fun n => PowerSeries.coeff n φ⁻¹, ?_, ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      show ‖PowerSeries.coeff n φ⁻¹‖ ≤ 1
      rw [PowerSeries.coeff_inv, hc]
      split_ifs with hn
      · simp
      · rw [norm_mul, norm_neg, inv_one, norm_one, one_mul]
        refine ultrametric_norm_sum_le_of_forall_le _ _ 1 zero_le_one (fun x hx => ?_)
        split_ifs with hx2
        · rw [norm_mul]
          have e1 : ‖PowerSeries.coeff x.1 φ‖ ≤ 1 := by simpa [φ] using h1 x.1
          have e2 : ‖PowerSeries.coeff x.2 φ⁻¹‖ ≤ 1 := ih x.2 hx2
          calc ‖PowerSeries.coeff x.1 φ‖ * ‖PowerSeries.coeff x.2 φ⁻¹‖ ≤ 1 * 1 :=
                mul_le_mul e1 e2 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · simp
  · intro n
    have hm : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel φ (by rw [hc]; exact one_ne_zero)
    have := congrArg (PowerSeries.coeff n) hm
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at this
    simpa [φ] using this

omit [IsUltrametricDist S] in
theorem hasSum_int_of_antidiagonal_inverse (P Q : ℕ → S)
    (h : ∀ n, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, P ij.1 * Q ij.2 = if n = 0 then 1 else 0) (n : ℤ) :
    HasSum (fun i : ℤ => (if 0 ≤ i then P i.toNat else 0) * (if 0 ≤ n - i then Q (n - i).toNat else 0))
      (if n = 0 then 1 else 0) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hz : ∀ i ∉ (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)),
        (if 0 ≤ i then P i.toNat else 0) * (if 0 ≤ (N : ℤ) - i then Q ((N : ℤ) - i).toNat else 0) = 0 := by
      intro i hi
      by_cases h1 : 0 ≤ i
      · by_cases h2 : 0 ≤ (N : ℤ) - i
        · exfalso; apply hi
          refine Finset.mem_image.2 ⟨i.toNat, Finset.mem_range.2 (by omega), by omega⟩
        · rw [if_neg h2, mul_zero]
      · simp [h1]
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hz
    convert hs using 1
    rw [Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun x _ y _ e => Nat.cast_injective e)]
    simp only [Nat.cast_eq_zero]
    rw [← h N, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    have e1 : (0 : ℤ) ≤ (N : ℤ) - (k : ℤ) := by omega
    have e2 : ((N : ℤ) - (k : ℤ)).toNat = N - k := by omega
    simp only [if_pos (Int.natCast_nonneg k), if_pos e1, Int.toNat_natCast, e2]
  · have hz : (fun i : ℤ => (if 0 ≤ i then P i.toNat else 0) * (if 0 ≤ n - i then Q (n - i).toNat else 0)) = 0 := by
      funext i
      by_cases h1 : 0 ≤ i
      · have h2 : ¬ 0 ≤ n - i := by omega
        rw [if_neg h2, mul_zero]; rfl
      · simp [h1]
    rw [hz, if_neg (by omega)]
    exact hasSum_zero
end
end PadicSections.G.LocalCurveModels
