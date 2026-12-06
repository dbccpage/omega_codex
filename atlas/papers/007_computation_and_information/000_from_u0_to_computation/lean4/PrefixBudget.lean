import FromU0ToComputation.AlgorithmicComplexity

namespace PrefixBudget

open FromU0ToComputation.AlgorithmicComplexity

theorem short_words_nodup : ∀ m, (allWordsLt m).Nodup
  | 0 => List.nodup_nil
  | m+1 => by
    rw [allWordsLt, List.nodup_append]
    refine ⟨short_words_nodup m, nodup_bitLists m, ?_⟩
    intro p hp q hq same
    subst q
    have shorter := (mem_allWordsLt m p).mp hp
    have atLevel := (mem_bitLists m p).mp hq
    omega

-- One bound on the number of *different outputs*, even when aliases halt.
theorem short_outputs_le (M : PrefixMachine) (n L : Nat) :
    (compressedStrings M n (L+1)).length ≤ 2^L := by
  let ps := (allWordsLt (L+1)).filter (fun p => (M.eval p).isSome)
  have cap : ps.length ≤ 2^L := by
    apply prefixMachine_halting_count_le M L
    · exact nodup_filter _ (short_words_nodup _)
    · intro p hp
      exact (List.mem_filter.mp hp).2
    · intro p hp
      exact Nat.le_of_lt_succ ((mem_allWordsLt _ p).mp (List.mem_filter.mp hp).1)
  have subset : ∀ x ∈ compressedStrings M n (L+1), x ∈ ps.filterMap M.eval := by
    intro x hx
    obtain ⟨p, hp, out⟩ := (isCompressible_iff M _ x).mp (List.mem_filter.mp hx).2
    apply List.mem_filterMap.mpr
    exact ⟨p, List.mem_filter.mpr ⟨(mem_allWordsLt _ p).mpr hp, by simp [out]⟩, out⟩
  exact Nat.le_trans (nodup_length_le_of_subset _ _ (nodup_filter _ (nodup_bitLists n)) subset)
    (Nat.le_trans (length_filterMap_le M.eval ps) cap)

def fixedWidth (L pad : Nat) : PrefixMachine where
  eval p := if p.length = L then some (p ++ List.replicate pad false) else none
  prefix_free p q _ _ hp hq pre := by
    split at hp <;> rename_i sp
    · split at hq <;> rename_i sq
      · exact isPrefix_eq_of_length_eq pre (sp.trans sq.symm)
      · contradiction
    · contradiction

theorem sharp_at_each_length (L pad : Nat) :
    (compressedStrings (fixedWidth L pad) (L+pad) (L+1)).length = 2^L := by
  let outputs := (bitLists L).map (fun w => w ++ List.replicate pad false)
  have injective : ∀ a b : Word, a ++ List.replicate pad false = b ++ List.replicate pad false → a = b :=
    fun _ _ h => List.append_cancel_right h
  have unique : outputs.Nodup := by
    unfold outputs List.Nodup
    rw [List.pairwise_map]
    exact (nodup_bitLists L).imp (fun h e => h (injective _ _ e))
  have sub : ∀ x ∈ outputs, x ∈ compressedStrings (fixedWidth L pad) (L+pad) (L+1) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have len := (mem_bitLists L p).mp hp
    exact List.mem_filter.mpr ⟨(mem_bitLists _ _).mpr (by simp [len]),
      (isCompressible_iff _ _ _).mpr ⟨p, by omega, by simp [fixedWidth, len]⟩⟩
  have lower := nodup_length_le_of_subset _ _ unique sub
  have size : outputs.length = 2^L := by simp [outputs, length_bitLists]
  exact Nat.le_antisymm (short_outputs_le _ _ _) (size ▸ lower)

-- Two time-indexed reports agree through any selected finite deadline.
def later (deadline fuel : Nat) : Option Bool :=
  if deadline < fuel then some true else none

theorem no_finite_timeout_decides (deadline : Nat) :
    (∀ t, t ≤ deadline → later deadline t = none) ∧ later deadline (deadline+1) = some true := by
  exact ⟨fun _ h => if_neg (Nat.not_lt.mpr h), if_pos (Nat.lt_succ_self _)⟩

-- This is the discrete consequence of a supplied recurrence in Carroll §5.16.
-- Establishing that recurrence for the underlying state is a separate premise.
theorem zero_from_silent_windows {α : Type} (zero : α) (report : Nat → α)
    (width : Nat) (start : ∀ i < width, report i = zero)
    (propagate : ∀ j, (∀ i < width, report (j+i) = zero) → report (j+width) = zero) :
    ∀ t, report t = zero := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < width
    · exact start t ht
    · let j := t - width
      have at_t : j + width = t := by dsimp [j]; omega
      rw [← at_t]
      exact propagate j (fun i hi => ih (j+i) (by omega))

end PrefixBudget
