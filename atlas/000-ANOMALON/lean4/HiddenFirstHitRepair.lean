/-
FRAGMENT. This file does not compile: the definitions it depends on are lost.
Nothing cites it, and no statement in it counts as proved.
-/
    · refine Or.inl ?_
      ext s; fin_cases s <;> simp [unhitInitBelief, trapObsSys]
  · let blindSys := refineObsSys trapObsSys (fun _ => ())
    have htrap : ∀ (k : ℕ) (U : Set (Fin 4)), (3 : Fin 4) ∈ U →
        ¬ UnhitBeliefWinWithin blindSys k U := by
      intro k
      induction k with
      | zero =>
        intro U h3 hemp
        rw [hemp] at h3
        exact h3
      | succ k ih =>
        intro U h3 hwin
        rcases hwin with hemp | ⟨a, _, hpost⟩
        · rw [hemp] at h3; exact h3
        · refine ih (unhitBeliefPost blindSys U a ()) ?_ (hpost ())
          refine ⟨rfl, by decide, 3, h3, ?_⟩
          cases a <;> rfl
    intro N h
    have hbw := (residualFirstHitWithin_iff_unhitBeliefWin blindSys N).mp h ()
    have hinit : unhitInitBelief blindSys () = {0, 1} := by
      ext s; fin_cases s <;> simp [unhitInitBelief, blindSys, refineObsSys, trapObsSys]
    rw [hinit] at hbw
    cases N with
    | zero =>
      have h0 : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := hbw ▸ Set.mem_insert 0 {1}
      exact h0
    | succ m =>
      rcases hbw with hemp | ⟨a, _, hpost⟩
      · have h0 : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := hemp ▸ Set.mem_insert 0 {1}
        exact h0
      · cases a with
        | false =>
          refine htrap m (unhitBeliefPost blindSys {0, 1} false ()) ?_ (hpost ())
          exact ⟨rfl, by decide, 1, Set.mem_insert_of_mem 0 (Set.mem_singleton 1), rfl⟩
        | true =>
          refine htrap m (unhitBeliefPost blindSys {0, 1} true ()) ?_ (hpost ())
          exact ⟨rfl, by decide, 0, Set.mem_insert 0 {1}, rfl⟩
  · have hstep : UnhitReachStep toggleSys {false} ∅ := by
      refine ⟨(), (), fun s _ => ⟨!s, rfl⟩, ?_⟩
      ext s'
      simp only [unhitBeliefPost, toggleSys, Set.mem_empty_iff_false, Set.mem_setOf_eq,
        Set.mem_singleton_iff, false_iff]
      rintro ⟨_, hnt, _, rfl, rfl⟩
      exact hnt rfl
    have heqv : Relation.EqvGen (UnhitReachStep toggleSys) ∅ {false} :=
      Relation.EqvGen.symm {false} ∅ (Relation.EqvGen.rel {false} ∅ hstep)
    have hnot : ¬ Relation.ReflTransGen (UnhitReachStep toggleSys) ∅ {false} := by
      intro hr
      have hemp : ({false} : Set Bool) = ∅ := unhitReachable_from_empty_eq_empty toggleSys hr
      have hmem : false ∈ (∅ : Set Bool) := hemp ▸ Set.mem_singleton false
      exact hmem
    exact ⟨hstep, heqv, hnot⟩

end HiddenFirstHitRepair

#print axioms HiddenFirstHitRepair.run_iff_exists_trajectory
#print axioms HiddenFirstHitRepair.liveFirstHitWithin_of_simTargetWinWithin
#print axioms HiddenFirstHitRepair.residualFirstHitWithin_of_liveFirstHitWithin
#print axioms HiddenFirstHitRepair.plainRun_augmentSys_iff_run
#print axioms HiddenFirstHitRepair.liveFirstHitWithin_iff_simTargetWinWithin_augmentSys
#print axioms HiddenFirstHitRepair.unhitSlice_initBelief_augmentSys
#print axioms HiddenFirstHitRepair.unhitSlice_beliefPost_augmentSys
#print axioms HiddenFirstHitRepair.augBelief_all_hit_iff_unhitSlice_empty
#print axioms HiddenFirstHitRepair.simBeliefWinWithin_of_policy
#print axioms HiddenFirstHitRepair.exists_simTargetWinWithin_of_beliefWin
#print axioms HiddenFirstHitRepair.simTargetWinWithin_iff_beliefWin
#print axioms HiddenFirstHitRepair.liveFirstHitWithin_iff_augBeliefWin
#print axioms HiddenFirstHitRepair.unhitBeliefWinWithin_of_policy
#print axioms HiddenFirstHitRepair.exists_residualFirstHitWithin_of_unhitBeliefWin
#print axioms HiddenFirstHitRepair.residualFirstHitWithin_iff_unhitBeliefWin
#print axioms HiddenFirstHitRepair.augBeliefWinWithin_iff_unhitBeliefWinWithin_of_serial
#print axioms HiddenFirstHitRepair.liveFirstHitWithin_iff_residualFirstHitWithin_of_serial
#print axioms HiddenFirstHitRepair.unhitBeliefWin_iff_within_pow
#print axioms HiddenFirstHitRepair.finWinTable_eq_true_iff
#print axioms HiddenFirstHitRepair.effectiveUnhitPolicy_sound
#print axioms HiddenFirstHitRepair.synthMinHorizon_spec
#print axioms HiddenFirstHitRepair.obsRefinement_preserves_liveFirstHit
#print axioms HiddenFirstHitRepair.obsRefinement_preserves_residualFirstHit
#print axioms HiddenFirstHitRepair.unhitReachable_from_empty_eq_empty
#print axioms HiddenFirstHitRepair.cm1_cm2_firstHit_separates_from_simTarget_and_unaugmented_belief
#print axioms HiddenFirstHitRepair.cm3_nonserial_separates_live_and_residual_firstHit
#print axioms HiddenFirstHitRepair.cm4_infinite_state_unbounded_vs_bounded_firstHit
#print axioms HiddenFirstHitRepair.cm5_degenerate_obsRefinement_and_operational_ne_eqv