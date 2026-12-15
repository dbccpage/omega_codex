import ProfilePreorderAndGenerator

namespace ComputationReview.AlphabetReadouts
open OmegaCodex.ProfilePreorderAndGenerator

/-- These quantifiers range only over vertices that the supplied chain contains. -/
def windowSeparates (n d : Nat) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, profileD n i d = profileD n j d → i = j

theorem left_boundary (n d : Nat) (hd : 1 ≤ d) :
    profileD n 0 d = profileD n 1 d := by
  have h : 1 - d = 0 := by omega
  simp [profileD, ball, h]

theorem window_zero (n i : Nat) :
    profileD n i 0 = [profile1 (reflState n) i] := by
  simp [profileD, ball, List.range_succ]

theorem window_separates_iff (n d : Nat) :
    windowSeparates n d ↔ n = 0 ∨ (d = 0 ∧ n ≤ 2) := by
  constructor
  · intro sep
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    have hd : d = 0 := by
      by_cases h : d = 0
      · exact h
      have := sep 0 (by omega) 1 (by omega) (left_boundary n d (by omega))
      omega
    refine ⟨hd, ?_⟩
    subst d
    by_cases h : n ≤ 2
    · exact h
    have middle := (generation_never_dries n (by omega)).2
    have eq : profileD n 1 0 = profileD n 2 0 := by
      rw [window_zero, window_zero, middle]
    have := sep 1 (by omega) 2 (by omega) eq
    omega
  · rintro (rfl | ⟨rfl, hn⟩) i hi j hj eq
    · omega
    · by_cases h : i = j
      · exact h
      rw [window_zero, window_zero] at eq
      have middle := (depth1_obstructions_are_exactly_middle_pairs n i j (by omega) hi hj h).mp
        (List.cons.inj eq).1
      omega

theorem five_vertex_comparison :
    (∀ i ≤ 4, ∀ j ≤ 4, graphProfileD 4 i 1 = graphProfileD 4 j 1 → i = j) ∧
    profileD 4 0 1 = profileD 4 1 1 :=
  ⟨(graphProfileD_separates_all_iff 4 1).mpr (by decide), left_boundary 4 1 (by decide)⟩

end ComputationReview.AlphabetReadouts
