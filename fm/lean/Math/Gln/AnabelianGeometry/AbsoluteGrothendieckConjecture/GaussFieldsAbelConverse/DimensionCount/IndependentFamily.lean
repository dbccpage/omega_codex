import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.Count

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

theorem exists_frobeniusIndependent_finrank_mul_card_le {K L : Type} [Field K] [Field L] [Algebra K L] (p e : ℕ) [ExpChar L p]
    [FiniteDimensional K L] (S : IntermediateField K L) [FiniteDimensional K S]
    {ι : Type} [Fintype ι] (M : ι → K)
    (hM : ∀ r : ι → K, ∑ a, r a ^ p ^ e * M a = 0 → r = 0) :
    ∃ (m : ℕ) (u : Fin m → L), (∀ j, u j ∈ S) ∧ isFrobeniusIndependent p e u ∧
      Module.finrank K S * Fintype.card ι ≤ m * Module.finrank K L := by
  classical
  let P : ℕ → Prop := fun m => ∃ u : Fin m → L, (∀ j, u j ∈ S) ∧ isFrobeniusIndependent p e u
  let B := Module.finrank K S * Fintype.card ι
  have hL : 0 < Module.finrank K L := Module.finrank_pos
  by_cases hB : P B
  · obtain ⟨u, hu, hfi⟩ := hB
    exact ⟨B, u, hu, hfi, Nat.le_mul_of_pos_right _ hL⟩
  · have hP0 : P 0 := ⟨Fin.elim0, fun j => j.elim0, fun w _ => funext fun j => j.elim0⟩
    have hm : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le _) hP0
    have hmB : Nat.findGreatest P B ≤ B := Nat.findGreatest_le B
    have hlt : Nat.findGreatest P B < B := lt_of_le_of_ne hmB (fun h => hB (h ▸ hm))
    have hnext : ¬ P (Nat.findGreatest P B + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt
    obtain ⟨u, hu, hfi⟩ := hm
    have hmax : ∀ x ∈ S, ¬ isFrobeniusIndependent p e (Fin.cons x u : Fin (Nat.findGreatest P B + 1) → L) := by
      intro x hx hc
      refine hnext ⟨_, fun j => ?_, hc⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hx
      · simpa using hu j
    exact ⟨_, u, hu, hfi, finrank_mul_card_le_mul_finrank p e S u hu (exists_eq_sum_of_maximal_isFrobeniusIndependent p e S u hfi hmax) M hM⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
