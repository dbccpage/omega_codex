import Std

namespace ComputationReview.SortingThresholds

/-- A cut reports an ordered Boolean pair exactly when crossing it on the left
    implies crossing it on the right. -/
def passes (h a b : Nat) : Prop := h ≤ a → h ≤ b

def Complete (q : Nat) (cuts : List Nat) : Prop :=
  ∀ a < q, ∀ b < q, (∀ h ∈ cuts, passes h a b) ↔ a ≤ b

theorem adjacent_detected (h j : Nat) : ¬ passes h (j + 1) j ↔ h = j + 1 := by
  unfold passes
  omega

theorem complete_iff (q : Nat) (cuts : List Nat) :
    Complete q cuts ↔ ∀ h, 0 < h → h < q → h ∈ cuts := by
  constructor
  · intro complete h pos small
    by_cases member : h ∈ cuts
    · exact member
    exfalso
    have passed : ∀ k ∈ cuts, passes k h (h - 1) := by
      intro k mem le
      have : k ≠ h := by
        intro eq
        exact member (eq ▸ mem)
      omega
    have := (complete h small (h - 1) (by omega)).mp passed
    omega
  · intro covers a small b _hb
    constructor
    · intro reports
      by_cases ordered : a ≤ b
      · exact ordered
      exfalso
      have pos : 0 < a := by omega
      have := reports a (covers a pos small) (Nat.le_refl a)
      omega
    · intro ordered _ _ below
      exact Nat.le_trans below ordered

theorem consecutive_complete (q : Nat) : Complete q ((List.range (q - 1)).map Nat.succ) := by
  apply (complete_iff _ _).mpr
  intro h pos small
  apply List.mem_map.mpr
  exact ⟨h - 1, List.mem_range.mpr (by omega), by omega⟩

theorem consecutive_length (q : Nat) : ((List.range (q - 1)).map Nat.succ).length = q - 1 := by
  simp

theorem minimum_length (q : Nat) (cuts : List Nat) (complete : Complete q cuts) :
    q - 1 ≤ cuts.length := by
  have cover : List.range' 1 (q - 1) ⊆ cuts := by
    intro k member
    have bounds := List.mem_range'_1.mp member
    exact (complete_iff q cuts).mp complete k (by omega) (by omega)
  have nd : (List.range' 1 (q - 1)).Nodup := List.nodup_range' 1
  simpa using nd.length_le_of_subset cover

theorem omitted_pair : (∀ h ∈ [1, 3], passes h 2 1) ∧ ¬ (2 : Nat) ≤ 1 := by
  simp [passes]

end ComputationReview.SortingThresholds
