/-
FRAGMENT. This file does not compile: the definitions it depends on are lost.
Nothing cites it, and no statement in it counts as proved.
-/
negative_cost_unbounded_below :
    let obs : Unit → Unit → Unit := fun _ _ => ()
    let cost : Unit → ℤ := fun _ => -1
    let Solved : Finset Unit → Prop := fun _ => True
    bellmanCost obs cost Finset.univ Solved Finset.univ = (0 : WithTop ℤ) ∧
    ∀ n : ℕ, ValidDTree obs Finset.univ Solved Finset.univ (repeatQuery n) ∧
      worstCaseCost obs cost Finset.univ (repeatQuery n) = -(n : ℤ) := by
  let obs : Unit → Unit → Unit := fun _ _ => ()
  let cost : Unit → ℤ := fun _ => -1
  let Solved : Finset Unit → Prop := fun _ => True
  have hbell0 : bellmanCost obs cost Finset.univ Solved Finset.univ = (0 : WithTop ℤ) := by
    rw [bellmanCost_eq_recurrence]
    simp [Solved]
  have huses : ∀ n : ℕ, UsesMenu Finset.univ (repeatQuery n) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨Finset.mem_univ (), fun _ => ih⟩
  have hpc : ∀ n : ℕ, pathCost obs cost (repeatQuery n) () = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp [repeatQuery, pathCost]
    | succ n ih =>
      simp only [repeatQuery, pathCost, cost, ih]
      push_cast
      ring
  refine ⟨hbell0, fun n => ⟨⟨huses n, fun _ => trivial, fun _ _ => trivial⟩, ?_⟩⟩
  unfold worstCaseCost
  have hne : (Finset.univ : Finset Unit).Nonempty := ⟨(), Finset.mem_univ ()⟩
  rw [dif_pos hne]
  apply le_antisymm
  · refine Finset.sup'_le hne _ (fun s _ => ?_)
    cases s
    exact le_of_eq (hpc n)
  · have hle := Finset.le_sup' (pathCost obs cost (repeatQuery n)) (Finset.mem_univ ())
    rwa [hpc n] at hle

-- Countermodel 5: Empty belief, empty menu, and non-surjective menu pullback failure.
theorem cm5_empty_carriers_and_nonsurjective_menu :
    (let obs : Empty → Empty → Empty := fun q => Empty.elim q
     let cost : Empty → ℕ := Empty.elim
     bellmanCost obs cost ∅ (fun _ => True) ∅ = (0 : WithTop ℕ) ∧
     optNonadaptiveCost obs cost ∅ (fun _ => True) ∅ = (0 : WithTop ℕ) ∧
     bellmanCost obs cost ∅ (fun _ => False) ∅ = ⊤ ∧
     optNonadaptiveCost obs cost ∅ (fun _ => False) ∅ = ⊤) ∧
    (let obs : Fin 2 → Fin 2 → Bool := fun q s => if q = 0 then false else decide (s = 1)
     let cost : Fin 2 → ℕ := fun _ => 1
     let Solved : Finset (Fin 2) → Prop := fun B => B.card ≤ 1
     let φ : Fin 1 → Fin 2 := fun _ => 0
     ¬ Function.Surjective φ ∧
     bellmanCost obs cost Finset.univ Solved Finset.univ = (1 : WithTop ℕ) ∧
     bellmanCost (fun q₁ => obs (φ q₁)) (fun q₁ => cost (φ q₁)) Finset.univ Solved Finset.univ = ⊤) := by
  refine ⟨?_, ?_⟩
  · let obs : Empty → Empty → Empty := fun q => Empty.elim q
    let cost : Empty → ℕ := Empty.elim
    refine ⟨by rw [bellmanCost_eq_recurrence]; simp,
      by rw [← adaptive_eq_nonadaptive_of_solved obs cost ∅ (fun _ h => by cases h)
          (fun _ => True) ∅ trivial, bellmanCost_eq_recurrence]; simp,
      by rw [bellmanCost_eq_recurrence]; simp,
      ?_⟩
    unfold optNonadaptiveCost
    have hemp : (∅ : Finset Empty).powerset.filter (NonadaptiveSolves obs (fun _ => False) ∅) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro _ _ h
      exact h.1 rfl
    rw [hemp, Finset.inf_empty]
  · let obs : Fin 2 → Fin 2 → Bool := fun q s => if q = 0 then false else decide (s = 1)
    let cost : Fin 2 → ℕ := fun _ => 1
    let Solved : Finset (Fin 2) → Prop := fun B => B.card ≤ 1
    let φ : Fin 1 → Fin 2 := fun _ => 0
    have hdown : DownwardClosed Solved := fun _ _ hsub h => le_trans (Finset.card_le_card hsub) h
    have hnsurj : ¬ Function.Surjective φ := fun hs => let ⟨_, h⟩ := hs 1; by cases h
    have hbell1 : bellmanCost obs cost Finset.univ Solved Finset.univ = (1 : WithTop ℕ) := by
      let T₁ : DTree (Fin 2) (fun _ => Bool) := DTree.query 1 (fun _ => DTree.stop)
      have hT₁val : ValidDTree obs Finset.univ Solved Finset.univ T₁ := by
        refine ⟨⟨Finset.mem_univ 1, fun _ => trivial⟩, fun h => by simp at h, fun s _ => ?_⟩
        fin_cases s
        · have h : leafBelief obs Finset.univ T₁ 0 = {0} := by
            ext x; fin_cases x <;> simp [T₁, leafBelief, fiber, obs]
          rw [h]; simp [Solved]
        · have h : leafBelief obs Finset.univ T₁ 1 = {1} := by
            ext x; fin_cases x <;> simp [T₁, leafBelief, fiber, obs]
          rw [h]; simp [Solved]
      have hT₁cost : worstCaseCost obs cost Finset.univ T₁ = 1 := by
        unfold worstCaseCost
        have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
        rw [dif_pos hne]
        apply le_antisymm
        · exact Finset.sup'_le hne _ (fun s _ => by simp [T₁, pathCost, cost])
        · have h0 := Finset.le_sup' (pathCost obs cost T₁) (Finset.mem_univ (0 : Fin 2))
          simpa [T₁, pathCost, cost] using h0
      apply le_antisymm
      · exact hT₁cost ▸ bellmanCost_le_worstCaseCost obs cost Finset.univ
          (fun _ _ => Nat.zero_le _) Solved T₁ Finset.univ hT₁val
      · have hns : ¬ Solved Finset.univ := by simp [Solved]
        rw [bellmanCost_eq_recurrence, if_neg hns]
        refine Finset.le_inf (fun q _ => ?_)
        have hq1 : (cost q : WithTop ℕ) = (1 : WithTop ℕ) := rfl
        rw [hq1]
        exact le_add_of_nonneg_right (zero_le _)
    have hpull_top : bellmanCost (fun q₁ => obs (φ q₁)) (fun q₁ => cost (φ q₁))
        Finset.univ Solved Finset.univ = ⊤ := by
      rw [bellmanCost_eq_top_iff_exists_infeasCert _ _ _ (fun _ _ => Nat.zero_le _) Solved hdown]
      exact ⟨Finset.univ, Finset.Subset.refl _, by simp [Solved], fun _ _ _ _ _ _ => rfl⟩
    exact ⟨hnsurj, hbell1, hpull_top⟩

-- Countermodel 6: Forced-path equality on the 2-bit hypercube for arbitrary costs `c₀, c₁ : ℕ`
-- and operational `SplitStep` reachability ≠ `EqvGen (SplitStep)`.
theorem cm6_forced_path_hypercube_and_operational_ne_eqv (c₀ c₁ : ℕ) :
    (let obs : Fin 2 → Bool × Bool → Bool := fun q p => if q = 0 then p.1 else p.2
     let cost : Fin 2 → ℕ := fun q => if q = 0 then c₀ else c₁
     let Solved : Finset (Bool × Bool) → Prop := fun B => B.card ≤ 1
     bellmanCost obs cost Finset.univ Solved Finset.univ =
       optNonadaptiveCost obs cost Finset.univ Solved Finset.univ ∧
     bellmanCost obs cost Finset.univ Solved Finset.univ = ((c₀ + c₁ : ℕ) : WithTop ℕ)) ∧
    (let obsB : Unit → Bool → Bool := fun _ s => s
     SplitStep obsB Finset.univ Finset.univ {false} ∧
     SplitStep obsB Finset.univ Finset.univ {true} ∧
     Relation.EqvGen (SplitStep obsB Finset.univ) {false} {true} ∧
     ¬ Relation.ReflTransGen (SplitStep obsB Finset.univ) {false} {true}) := by
  refine ⟨?_, ?_⟩
  · let obs : Fin 2 → Bool × Bool → Bool := fun q p => if q = 0 then p.1 else p.2
    let cost : Fin 2 → ℕ := fun q => if q = 0 then c₀ else c₁
    let Solved : Finset (Bool × Bool) → Prop := fun B => B.card ≤ 1
    have hdown : DownwardClosed Solved := fun _ _ hsub h => le_trans (Finset.card_le_card hsub) h
    have hsolv : NonadaptiveSolves obs Solved Finset.univ Finset.univ := by
      refine ⟨fun h => by simp at h, fun s _ => ?_⟩
      have hsing : indistClass obs Finset.univ Finset.univ s = {s} := by
        ext ⟨a, b⟩
        rcases s with ⟨a₀, b₀⟩
        simp only [indistClass, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro h
          exact ⟨by simpa [obs] using h 0, by simpa [obs] using h 1⟩
        · rintro ⟨rfl, rfl⟩ q; rfl
      rw [hsing]; simp [Solved]
    have hforced : ∀ q ∈ (Finset.univ : Finset (Fin 2)),
        ∃ K : Finset (Bool × Bool), (false, false) ∈ K ∧
          IsInfeasCert obs (Finset.univ.erase q) Solved Finset.univ K := by
      intro q _
      fin_cases q
      · refine ⟨{(false, false), (true, false)}, by simp, Finset.subset_univ _, ?_, ?_⟩
        · have hp : ({(false, false), (true, false)} : Finset (Bool × Bool)).card = 2 :=
            Finset.card_pair (by decide)
          unfold Solved; omega
        · intro q' hq' s₁ hs₁ s₂ hs₂
          have hq'1 : q' = 1 := by
            have hne : q' ≠ 0 := (Finset.mem_erase.mp hq').1
            fin_cases q'
            · exact False.elim (hne rfl)
            · rfl
          subst hq'1
          rcases Finset.mem_insert.mp hs₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hs₂ with rfl | h2
          · rfl
          · rw [Finset.mem_singleton.mp h2]; rfl
          · rw [Finset.mem_singleton.mp h1]; rfl
          · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
      · refine ⟨{(false, false), (false, true)}, by simp, Finset.subset_univ _, ?_, ?_⟩
        · have hp : ({(false, false), (false, true)} : Finset (Bool × Bool)).card = 2 :=
            Finset.card_pair (by decide)
          unfold Solved; omega
        · intro q' hq' s₁ hs₁ s₂ hs₂
          have hq'0 : q' = 0 := by
            have hne : q' ≠ 1 := (Finset.mem_erase.mp hq').1
            fin_cases q'
            · rfl
            · exact False.elim (hne rfl)
          subst hq'0
          rcases Finset.mem_insert.mp hs₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hs₂ with rfl | h2
          · rfl
          · rw [Finset.mem_singleton.mp h2]; rfl
          · rw [Finset.mem_singleton.mp h1]; rfl
          · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    have hres := adaptive_eq_nonadaptive_of_forced_path obs cost Finset.univ
      (fun _ _ => Nat.zero_le _) Solved hdown Finset.univ Finset.univ (Finset.Subset.refl _)
      hsolv (false, false) (Finset.mem_univ _) hforced
    have hsum : nonadaptiveCost cost Finset.univ = c₀ + c₁ := by
      unfold nonadaptiveCost
      rw [Fin.sum_univ_two]
      simp [cost]
    rw [hsum] at hres
    exact hres
  · let obsB : Unit → Bool → Bool := fun _ s => s
    have hsp : Splits obsB () Finset.univ :=
      ⟨false, Finset.mem_univ false, true, Finset.mem_univ true, by decide⟩
    have hstepF : SplitStep obsB Finset.univ Finset.univ {false} :=
      ⟨(), Finset.mem_univ (), hsp, false, Finset.mem_univ false, by
        ext x; cases x <;> simp [fiber, obsB]⟩
    have hstepT : SplitStep obsB Finset.univ Finset.univ {true} :=
      ⟨(), Finset.mem_univ (), hsp, true, Finset.mem_univ true, by
        ext x; cases x <;> simp [fiber, obsB]⟩
    have heqv : Relation.EqvGen (SplitStep obsB Finset.univ) {false} {true} :=
      Relation.EqvGen.trans {false} Finset.univ {true}
        (Relation.EqvGen.symm Finset.univ {false} (Relation.EqvGen.rel _ _ hstepF))
        (Relation.EqvGen.rel _ _ hstepT)
    have hnot : ¬ Relation.ReflTransGen (SplitStep obsB Finset.univ) {false} {true} := by
      intro hr
      have hsub := (splitReachable_subset_and_card_le hr).1
      have hmem : true ∈ ({false} : Finset Bool) := hsub (Finset.mem_singleton_self true)
      exact absurd (Finset.mem_singleton.mp hmem) (by decide)
    exact ⟨hstepF, hstepT, heqv, hnot⟩

end OptimalAdaptiveAcquisition

#print axioms OptimalAdaptiveAcquisition.infeasCert_sound
#print axioms OptimalAdaptiveAcquisition.mem_pathQueryList_of_infeasCert_erase
#print axioms OptimalAdaptiveAcquisition.bellmanCost_eq_recurrence
#print axioms OptimalAdaptiveAcquisition.bellmanCost_le_worstCaseCost
#print axioms OptimalAdaptiveAcquisition.extractOptTree_spec
#print axioms OptimalAdaptiveAcquisition.extractInfeasCertAux_spec
#print axioms OptimalAdaptiveAcquisition.feasibility_characterization
#print axioms OptimalAdaptiveAcquisition.bellmanCost_eq_top_iff_exists_infeasCert
#print axioms OptimalAdaptiveAcquisition.bellmanCost_le_optNonadaptiveCost
#print axioms OptimalAdaptiveAcquisition.adaptive_eq_nonadaptive_of_solved
#print axioms OptimalAdaptiveAcquisition.adaptive_eq_nonadaptive_of_infeasCert
#print axioms OptimalAdaptiveAcquisition.adaptive_eq_nonadaptive_of_zero_cost
#print axioms OptimalAdaptiveAcquisition.adaptive_eq_nonadaptive_of_forced_path
#print axioms OptimalAdaptiveAcquisition.adaptive_eq_nonadaptive_of_card_menu_le_two
#print axioms OptimalAdaptiveAcquisition.adaptive_eq_nonadaptive_of_card_belief_le_three
#print axioms OptimalAdaptiveAcquisition.bellmanCost_image_le_reindex
#print axioms OptimalAdaptiveAcquisition.bellmanCost_reindex_eq_image
#print axioms OptimalAdaptiveAcquisition.splitReachable_subset_and_card_le
#print axioms OptimalAdaptiveAcquisition.cm1_adaptive_strictly_beats_nonadaptive
#print axioms OptimalAdaptiveAcquisition.cm2_infeasibility_certificate_blocks_all_trees
#print axioms OptimalAdaptiveAcquisition.cm3_zero_cost_redundant_query_terminates
#print axioms OptimalAdaptiveAcquisition.cm4_negative_cost_unbounded_below
#print axioms OptimalAdaptiveAcquisition.cm5_empty_carriers_and_nonsurjective_menu
#print axioms OptimalAdaptiveAcquisition.cm6_forced_path_hypercube_and_operational_ne_eqv