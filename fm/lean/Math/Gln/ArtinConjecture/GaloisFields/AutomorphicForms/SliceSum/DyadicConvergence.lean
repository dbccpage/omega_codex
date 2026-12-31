import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.ProductFormulaCover
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SliceSumConvergence

theorem dyadic_sum {T : Type} (S : Set T) (Q : T → ℝ) (K C P O M : ℝ) (hK : 0 ≤ K) (hO : 0 ≤ O) (hM : P + O < M)
    (hcnt : ∀ x ≥ (1 : ℝ), {t | t ∈ S ∧ Q t ≤ x}.Finite ∧ (({t | t ∈ S ∧ Q t ≤ x}.ncard : ℝ) ≤ C * x ^ O)) :
    ∑' t, (if t ∈ S ∧ 1 < Q t then ENNReal.ofReal (K * Q t ^ (P - M)) else 0) ≠ ⊤ := by
  set ρ : ℝ := (2 : ℝ) ^ (P - M + O) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set h : T → ℕ → ℝ≥0∞ := fun t m => if t ∈ S ∧ Q t ≤ 2 ^ (m + 1) then
    ENNReal.ofReal (K * ((2 : ℝ) ^ m) ^ (P - M)) else 0 with hh
  have step1 : ∀ t, (if t ∈ S ∧ 1 < Q t then ENNReal.ofReal (K * Q t ^ (P - M)) else 0) ≤ ∑' m, h t m := by
    intro t
    split_ifs with ht
    · obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near ht.2.le (by norm_num : (1 : ℝ) < 2)
      refine le_trans ?_ (ENNReal.le_tsum m)
      simp only [hh]
      rw [if_pos ⟨ht.1, hm2.le⟩]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hK
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hm1 (by linarith)
    · exact bot_le
  have step2 : ∀ m : ℕ, ∑' t, h t m ≤ ENNReal.ofReal (K * |C| * 2 ^ O * ρ ^ m) := by
    intro m
    have hx : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    obtain ⟨hfin, hcard⟩ := hcnt _ hx
    rw [tsum_eq_sum (s := hfin.toFinset) (fun t ht => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at ht
      simp only [hh]; rw [if_neg ht])]
    rw [Finset.sum_congr rfl (fun t ht => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at ht
      simp only [hh]; rw [if_pos ht]), Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    have e1 : ((2 : ℝ) ^ m) ^ (P - M) * ((2 : ℝ) ^ (m + 1)) ^ O = 2 ^ O * ρ ^ m := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast; ring
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc (({t | t ∈ S ∧ Q t ≤ 2 ^ (m + 1)}.ncard : ℕ) : ℝ) * (K * ((2 : ℝ) ^ m) ^ (P - M))
        ≤ (|C| * ((2 : ℝ) ^ (m + 1)) ^ O) * (K * ((2 : ℝ) ^ m) ^ (P - M)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hcard.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      _ = K * |C| * (((2 : ℝ) ^ m) ^ (P - M) * ((2 : ℝ) ^ (m + 1)) ^ O) := by ring
      _ = K * |C| * 2 ^ O * ρ ^ m := by rw [e1]; ring
  have hsum : Summable fun m : ℕ => K * |C| * 2 ^ O * ρ ^ m :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum step1)
  rw [ENNReal.tsum_comm]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum step2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
  exact ENNReal.ofReal_ne_top
end ArtinGaloisProofs.SliceSumConvergence
