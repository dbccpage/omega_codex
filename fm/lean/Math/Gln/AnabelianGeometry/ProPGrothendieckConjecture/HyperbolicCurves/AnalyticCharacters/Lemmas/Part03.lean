import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Classical
theorem kl_holds : StableSubspacesSplitAlongLines := by
  intro K E I _ _ 𝓔 σ u W A h1 h2 v hv
  induction' hn : (Function.support v).ncard using Nat.strong_induction_on with n ih generalizing v
  have st : ∀ d ∈ W, (∀ i, v i = 0 → d i = 0) → ∀ j, v j ≠ 0 → d j = 0 → (fun i => if i ∈ A then d i else 0) ∈ W := fun d hd a j b c =>
    ih _ (hn ▸ Set.ncard_lt_ncard ⟨fun i hi e => hi (a i e), fun s => s b c⟩ (Set.toFinite _)) d hd rfl
  by_cases e : ∀ j ∉ A, v j = 0
  · convert hv using 2 with i
    split_ifs with a
    exacts [rfl, (e i a).symm]
  push Not at e
  obtain ⟨j, hj, vj⟩ := e
  by_cases c : ∃ d ∈ W, (∀ i, v i = 0 → d i = 0) ∧ d j = 0 ∧ ∃ i ∈ A, d i ≠ 0
  · obtain ⟨d, hd, a, b, i, hi, di⟩ := c
    have m := W.smul_mem (v i / d i) (st d hd a j vj b)
    have := add_mem (st _ (sub_mem hv m) (fun k e => by simp [e, a k e]) i (fun e => di (a i e)) (by simp [hi, di])) m
    convert this using 2 with k
    by_cases a : k ∈ A <;> simp [a]
  · push Not at c
    convert W.zero_mem using 2 with i
    split_ifs with a
    · refine (div_eq_zero_iff.1 (h2 i a j hj (v i / v j) (h1.mono fun e he => ?_))).resolve_right vj
      have := c _ (sub_mem (W.smul_mem (v j) (he v hv)) (W.smul_mem (u e j * σ e (v j)) hv)) (fun k e => by simp [e]) (by simp [mul_comm]) i a
      have s : σ e (v j) ≠ 0 := by simpa using vj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [map_div₀]
      field_simp
      linear_combination this
    · rfl
end ProPGrothendieck.HyperbolicCurves
