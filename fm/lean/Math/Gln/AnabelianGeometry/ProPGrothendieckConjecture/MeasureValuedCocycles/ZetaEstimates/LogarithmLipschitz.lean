import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

theorem wf_prod {ι : Type} (S : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ ∑ i ∈ S, |a i - b i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h0 : 0 ≤ ∏ i ∈ S, a i := Finset.prod_nonneg fun i _ => (ha i).1
    have h1 : ∏ i ∈ S, a i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ha i).1) fun i _ => (ha i).2
    have e : a j * ∏ i ∈ S, a i - b j * ∏ i ∈ S, b i = (a j - b j) * ∏ i ∈ S, a i + b j * (∏ i ∈ S, a i - ∏ i ∈ S, b i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    · rw [abs_mul, abs_of_nonneg (hb j).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb j).2).trans ih

theorem exists_lipschitz_partition_of_unity (ι : Type) [Fintype ι] : ∃ T : (ι → ℝ) → ℝ, (∀ s, 0 ≤ T s ∧ T s ≤ 1) ∧ (∀ s, T s ≠ 0 → ‖s‖ ≤ 1) ∧
    (∀ s s', |T s - T s'| ≤ Fintype.card ι * ‖s - s'‖) ∧ ∀ s, HasSum (fun n : ι → ℤ => T (s + fun i => (n i : ℝ))) 1 := by
  classical
  have ht : ∀ r : ℝ, 0 ≤ max 0 (1 - |r|) ∧ max 0 (1 - |r|) ≤ 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg r])⟩
  refine ⟨fun s => ∏ i, max 0 (1 - |s i|), fun s => ⟨Finset.prod_nonneg fun i _ => (ht _).1,
    Finset.prod_le_one₀ (fun i _ => (ht _).1) fun i _ => (ht _).2⟩, fun s hs => ?_, fun s s' => ?_, fun s => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h := Finset.prod_ne_zero_iff.1 hs i (Finset.mem_univ i)
    by_contra hc
    rw [Real.norm_eq_abs, not_le] at hc
    exact h (max_eq_left (by linarith))
  · refine (wf_prod _ _ _ (fun i => ht _) fun i => ht _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    have h1 : |s i - s' i| ≤ ‖s - s'‖ := by
      have := norm_le_pi_norm (s - s') i
      simpa using this
    have h2 := abs_abs_sub_abs_le_abs_sub (s i) (s' i)
    have h3 := abs_max_sub_max_le_abs (1 - |s i|) (1 - |s' i|) 0
    rw [max_comm _ 0, max_comm _ 0] at h3
    have h4 : (1 - |s i|) - (1 - |s' i|) = -(|s i| - |s' i|) := by ring
    rw [h4, abs_neg] at h3
    linarith
  · let t : ι → Finset ℤ := fun i => {-⌊s i⌋, -⌊s i⌋ - 1}
    have e : (1 : ℝ) = ∑ n ∈ Fintype.piFinset t, ∏ i, max 0 (1 - |s i + (n i : ℝ)|) := by
      rw [← Finset.prod_univ_sum t (fun i (j : ℤ) => max 0 (1 - |s i + (j : ℝ)|))]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have h1 := Int.floor_le (s i)
      have h2 := Int.lt_floor_add_one (s i)
      rw [Finset.sum_pair (by omega)]
      push_cast
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    have key : HasSum (fun n : ι → ℤ => ∏ i, max 0 (1 - |s i + (n i : ℝ)|))
        (∑ n ∈ Fintype.piFinset t, ∏ i, max 0 (1 - |s i + (n i : ℝ)|)) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rw [Fintype.mem_piFinset, not_forall] at hn
      obtain ⟨i, hi⟩ := hn
      refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left ?_)
      simp only [t, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 := Int.floor_le (s i)
      have h2 := Int.lt_floor_add_one (s i)
      rcases (by omega : -⌊s i⌋ + 1 ≤ n i ∨ n i ≤ -⌊s i⌋ - 2) with h | h
      · have h' : ((-⌊s i⌋ + 1 : ℤ) : ℝ) ≤ n i := by exact_mod_cast h
        push_cast at h'
        linarith [le_abs_self (s i + n i)]
      · have h' : (n i : ℝ) ≤ ((-⌊s i⌋ - 2 : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        linarith [neg_abs_le (s i + n i)]
    rw [← e] at key
    exact key

theorem wf_log {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) : |Real.log a - Real.log b| ≤ |a - b| / m := by
  have k : ∀ a b : ℝ, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := fun a b ha hb => by
    have a0 : 0 < a := hm.trans_le ha
    have b0 : 0 < b := hm.trans_le hb
    rw [← Real.log_div a0.ne' b0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos a0 b0)).trans ?_
    have : a / b - 1 = (a - b) / b := by field_simp
    rw [this]
    exact (div_le_div_of_nonneg_right (le_abs_self _) b0.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hm hb)
  refine abs_le.2 ⟨?_, k a b ha hb⟩
  have := k b a hb ha
  rw [abs_sub_comm] at this
  linarith
end ProPGrothendieck.MeasureValuedCocycles
