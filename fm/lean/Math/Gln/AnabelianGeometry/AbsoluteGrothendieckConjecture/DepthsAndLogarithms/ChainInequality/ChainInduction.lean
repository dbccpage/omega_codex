import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ChainInequality.InductionStep
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
noncomputable section

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem exists_weights_along_chain (n : ℝ) (s : Finset (Finset Y)) :
    (∀ I ∈ s, 2 ≤ I.card ∧ 2 * (I.card : ℝ) ≤ n) → (∀ I ∈ s, ∀ J ∈ s, I ⊆ J ∨ J ⊆ I) →
    s.Nonempty → ∃ M ∈ s, (∀ I ∈ s, I ⊆ M) ∧ ∃ w : Y → ℝ, (∀ y, y ∉ M → w y = 0) ∧
      (∀ I ∈ s, ∑ y ∈ I, w y = sqrtBinomialVariance n I.card) ∧
      ∑ y, w y ^ 2 ≤ 1 - (M.card : ℝ) / n + quarterLogOdds n M.card - quarterLogOdds n 2 := by
  induction s using Finset.induction_on_max_value (fun I : Finset Y => I.card) with
  | empty => intro _ _ h; exact absurd h Finset.not_nonempty_empty
  | insert a s has hmax ih =>
    intro hsz hch _
    have ha := hsz a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      obtain ⟨w, hw0, hwa, hwsq⟩ := exists_weights_chain_base n a ha.1 ha.2
      refine ⟨a, Finset.mem_insert_self a ∅, ?_, w, hw0, ?_, hwsq⟩
      · intro I hI
        rw [Finset.mem_insert] at hI
        rcases hI with rfl | h
        · exact subset_rfl
        · simp at h
      · intro I hI
        rw [Finset.mem_insert] at hI
        rcases hI with rfl | h
        · exact hwa
        · simp at h
    · obtain ⟨M, hM, hMmax, w, hw0, hwI, hwsq⟩ := ih
        (fun I hI => hsz I (Finset.mem_insert_of_mem hI))
        (fun I hI J hJ => hch I (Finset.mem_insert_of_mem hI) J (Finset.mem_insert_of_mem hJ)) hs
      have hMne : M ≠ a := fun h => has (h ▸ hM)
      have hMa : M ⊆ a := by
        rcases hch M (Finset.mem_insert_of_mem hM) a (Finset.mem_insert_self a s) with h | h
        · exact h
        · exact absurd (Finset.eq_of_subset_of_card_le h (hmax M hM)).symm hMne
      have hlt : M.card < a.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hMa, hMne⟩)
      have hM2 := (hsz M (Finset.mem_insert_of_mem hM)).1
      obtain ⟨w', hw'0, hw'M, hw'a, hw'sq⟩ := exists_weights_chain_step n M a hMa hlt hM2 ha.2 w hw0 (hwI M hM)
      refine ⟨a, Finset.mem_insert_self a s, ?_, w', hw'0, ?_, ?_⟩
      · intro I hI
        rw [Finset.mem_insert] at hI
        rcases hI with rfl | h
        · exact subset_rfl
        · exact (hMmax I h).trans hMa
      · intro I hI
        rw [Finset.mem_insert] at hI
        rcases hI with rfl | h
        · exact hw'a
        · rw [← hwI I h]
          exact Finset.sum_congr rfl (fun y hy => hw'M y (hMmax I h hy))
      · unfold quarterLogOddsSubRatio at hw'sq
        linarith

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
