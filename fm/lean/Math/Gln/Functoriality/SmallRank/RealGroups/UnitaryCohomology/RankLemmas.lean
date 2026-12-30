import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.LowestComponents
open Matrix Module Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
theorem stRank : StRank := by
  classical
  intro ι _ f x w w' hx h h' hf i
  have key : ∀ (u : ι ≃ ι), (∀ i j, f i < f j → x (u i) < x (u j)) → ∀ i,
      (univ.filter fun k => x (u i) < x k).card = (univ.filter fun j => f i < f j).card := by
    intro u hu i
    refine Finset.card_equiv u.symm fun k => ?_
    obtain ⟨j, rfl⟩ := u.surjective k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    constructor
    · intro hlt
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h1 | h1
      · exact lt_asymm hlt (hu _ _ h1)
      · rw [hf h1] at hlt; exact lt_irrefl _ hlt
    · exact hu i j
  have e := (key w h i).trans (key w' h' i).symm
  have aux : ∀ (A B : ℝ) (k : ι), x k = B → A < B →
      (univ.filter fun j => B < x j).card < (univ.filter fun j => A < x j).card := by
    intro A B k hk hAB
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨k, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith
    · simp [hk, hAB]
    · simp [hk]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := aux _ _ (w' i) rfl h1; omega
  · have := aux _ _ (w i) rfl h1; omega
theorem topSetShiftDifference_holds : TopSetShiftDifference := by
  intro ι _ _ sg r ν J hJ
  have h1 : ∑ a, ν a ^ 2 - ∑ a, (ν - finsetIndicatorReal J) a ^ 2 = 2 * ∑ a ∈ J, ν a - J.card := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ a, ν a ^ 2 - (ν - finsetIndicatorReal J) a ^ 2 = if a ∈ J then 2 * ν a - 1 else 0 := by
      intro a
      by_cases h : a ∈ J
      · simp [finsetIndicatorReal, h]; ring
      · simp [finsetIndicatorReal, h]
    simp only [e]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, Finset.mul_sum]
    simp
  have h2 : ∀ a b, (if sg a = sg b ∧ r b < r a then ν a - ν b else 0) -
      (if sg a = sg b ∧ r b < r a then (ν - finsetIndicatorReal J) a - (ν - finsetIndicatorReal J) b else 0) =
      if a ∈ J then (if sg a = sg b ∧ b ∉ J then (1 : ℝ) else 0) else 0 := by
    intro a b
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
    · split_ifs <;> simp_all [finsetIndicatorReal]
    · have := hJ a ha b hb
      simp [finsetIndicatorReal, ha, hb, this]
      split_ifs <;> simp
    · have := hJ b hb a ha
      simp [finsetIndicatorReal, ha, hb, this.not_gt]
    · simp [finsetIndicatorReal, ha, hb]
  have h3 : (∑ a, ∑ b, if sg a = sg b ∧ r b < r a then ν a - ν b else 0) -
      (∑ a, ∑ b, if sg a = sg b ∧ r b < r a then (ν - finsetIndicatorReal J) a - (ν - finsetIndicatorReal J) b else 0) =
      ∑ a ∈ J, ∑ b, if sg a = sg b ∧ b ∉ J then (1 : ℝ) else 0 := by
    simp only [← Finset.sum_sub_distrib, h2]
    have : ∀ a, (∑ b, if a ∈ J then (if sg a = sg b ∧ b ∉ J then (1 : ℝ) else 0) else 0) =
        if a ∈ J then ∑ b, (if sg a = sg b ∧ b ∉ J then (1 : ℝ) else 0) else 0 := by
      intro a; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [fk]
  linarith
theorem stTel : TopSetSumsDetermine := by
  intro ι _ _ f g r hr h
  funext a
  have hB := h (univ.filter fun b => r a < r b) (by
    intro c hc b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hb
    linarith)
  have ha : a ∉ univ.filter fun b => r a < r b := by simp
  have hA := h (insert a (univ.filter fun b => r a < r b)) (by
    intro c hc b hb
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hc hb
    have : r b < r a := lt_of_le_of_ne hb.2 (fun e => hb.1 (hr e))
    rcases hc with rfl | hc
    · exact this
    · linarith)
  rw [Finset.sum_insert ha, Finset.sum_insert ha, hB] at hA
  linarith
end UnitaryBaseChange.UnitaryModuleCohomology
