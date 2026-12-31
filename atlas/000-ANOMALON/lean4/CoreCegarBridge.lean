import CoreFinsetBridge
import OptimalCounterexampleAcquisition

set_option autoImplicit false

/-!
# Counterexample-guided acquisition: the core and `Finset` developments

AuthorityEffect: None.

The core side is section 5 and section 2 of `Acquisition.lean` over `BitSet n`.
The other side is `OptimalCounterexampleAcquisition.lean` over `Finset U`.
`CoreFinsetBridge.toSet e` carries bit vectors to sets along `e : Fin n ≃ U`.

Proved here:
* hitting, necessity, valid families, upward closure, additive cost, the two
  optimality predicates, obstruction oracles and the count of hitting candidates
  correspond under `toSet e`;
* the `Finset` loop `acquire` is, step for step and with the same candidate
  trace, the core loop `acquire` on transported inputs;
* from that and the core theorems: the `Finset` correctness, termination,
  trace and iteration-bound theorems, and existence of a cheapest hitting set
  exactly when a hitting set exists;
* the core loop `execCegarHS` returns the success value of the core `acquire`
  run with one unit less fuel, and `none` for both other outcomes, so its
  `none` alone does not say that no feasible set exists (witness given);
* `execCegarHS` and the `Finset` `acquire` with `exhaustiveOptimizer`, on the
  same terms, both succeed with equal cost or both report no result because no
  feasible set exists.

Terms: finite `U` with decidable equality, natural-number weights, an oracle
that is sound for the feasibility predicate, and a Boolean test equal to it.

Not proved: that the two optimizers return the same set. A minimum need not be
unique, and `exhaustiveOptimizer` scans an order chosen by `Finset.toList`.

Not derived: every theorem of `OptimalCounterexampleAcquisition.lean` without a
`_from_core` version here, among them `executable_acquisition_terminates` and
`exhaustiveOptimizer_exact`. `executable_acquisition_correct_from_core` takes
the exactness of `exhaustiveOptimizer` from that file.
-/

namespace CoreCegarBridge

open AnomalonV000 CoreFinsetBridge

variable {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ} (e : Fin n ≃ U)

/-! ## Definitions carried across -/

/-- The `Finset` family named by a core cut list. Order and repeats are dropped. -/
def fam (cuts : List (Core.BitSet n)) : Finset (Finset U) := (cuts.map (toSet e)).toFinset

/-- A core cut list naming a `Finset` family. -/
noncomputable def enum (C : Finset (Finset U)) : List (Core.BitSet n) :=
  C.toList.map (toSet e).symm

@[simp] theorem fam_enum (C : Finset (Finset U)) : fam e (enum e C) = C := by
  ext H
  simp [fam, enum]

theorem fam_cons (E : Core.BitSet n) (cuts : List (Core.BitSet n)) :
    fam e (E :: cuts) = insert (toSet e E) (fam e cuts) := by
  simp [fam]

theorem hits_iff (cuts : List (Core.BitSet n)) (B : Core.BitSet n) :
    OptimalCounterexampleAcquisition.Hits (fam e cuts) (toSet e B) ↔
      ∀ E ∈ cuts, Core.BitSet.intersects B E := by
  unfold OptimalCounterexampleAcquisition.Hits
  constructor
  · intro h E hE
    exact (intersects_iff e B E).2
      (by
        obtain ⟨u, hu⟩ := h (toSet e E) (by simp only [fam, List.mem_toFinset]; exact List.mem_map_of_mem hE)
        exact ⟨u, Finset.mem_inter.1 hu⟩)
  · intro h H hH
    simp only [fam, List.mem_toFinset, List.mem_map] at hH
    obtain ⟨E, hE, rfl⟩ := hH
    obtain ⟨u, hB, hEu⟩ := (intersects_iff e B E).1 (h E hE)
    exact ⟨u, Finset.mem_inter.2 ⟨hB, hEu⟩⟩

theorem necessary_iff (F : Finset U → Prop) (H : Core.BitSet n) :
    OptimalCounterexampleAcquisition.Necessary F (toSet e H) ↔
      Acquisition.Necessary (pull e F) H := by
  unfold OptimalCounterexampleAcquisition.Necessary Acquisition.Necessary pull
  rw [forall_iff e]
  refine forall_congr' fun S => imp_congr Iff.rfl ?_
  rw [intersects_iff e]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, Finset.mem_inter.1 hu⟩
  · rintro ⟨u, hS, hH⟩
    exact ⟨u, Finset.mem_inter.2 ⟨hS, hH⟩⟩

theorem validFamily_iff (F : Finset U → Prop) (cuts : List (Core.BitSet n)) :
    OptimalCounterexampleAcquisition.ValidFamily F (fam e cuts) ↔
      Acquisition.ValidCutList (pull e F) cuts := by
  unfold OptimalCounterexampleAcquisition.ValidFamily Acquisition.ValidCutList
  simp only [fam, List.mem_toFinset, List.forall_mem_map]
  exact forall_congr' fun E => imp_congr Iff.rfl (necessary_iff e F E)

theorem upwardClosed_iff (F : Finset U → Prop) :
    Acquisition.UpwardClosed (pull e F) ↔ OptimalCounterexampleAcquisition.UpwardClosed F :=
  CoreFinsetBridge.upwardClosed_iff e F

theorem weight_eq_cost (w : U → ℕ) (B : Core.BitSet n) :
    Core.BitSet.weight (w ∘ e) B = OptimalCounterexampleAcquisition.cost w (toSet e B) := by
  have hsum : ∀ (f : Fin n → ℕ) (l : List (Fin n)), Core.BitSet.listSum f l = (l.map f).sum := by
    intro f l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [Core.BitSet.listSum, ih]
  unfold Core.BitSet.weight OptimalCounterexampleAcquisition.cost
  rw [hsum, ← Fin.sum_univ_def]
  have himg : toSet e B = (Finset.univ.filter fun i => B i = true).map e.toEmbedding := by
    ext u
    simp only [mem_toSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨e.symm u, h, e.apply_symm_apply u⟩
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
  rw [himg, Finset.sum_map, Finset.sum_filter]
  rfl

theorem isHittingOpt_iff (w : U → ℕ) (cuts : List (Core.BitSet n)) (B : Core.BitSet n) :
    OptimalCounterexampleAcquisition.IsHittingOpt w (fam e cuts) (toSet e B) ↔
      Acquisition.IsHittingOpt (w ∘ e) cuts B := by
  unfold OptimalCounterexampleAcquisition.IsHittingOpt Acquisition.IsHittingOpt
  refine and_congr (hits_iff e cuts B) ?_
  rw [forall_iff e]
  refine forall_congr' fun S => imp_congr (hits_iff e cuts S) ?_
  rw [weight_eq_cost, weight_eq_cost]

theorem globalOptimal_iff (w : U → ℕ) (F : Finset U → Prop) (B : Core.BitSet n) :
    OptimalCounterexampleAcquisition.GlobalOptimal w F (toSet e B) ↔
      Acquisition.GlobalOptimal (w ∘ e) (pull e F) B := by
  unfold OptimalCounterexampleAcquisition.GlobalOptimal Acquisition.GlobalOptimal pull
  refine and_congr Iff.rfl ?_
  rw [forall_iff e]
  refine forall_congr' fun S => imp_congr Iff.rfl ?_
  rw [weight_eq_cost, weight_eq_cost]

theorem relaxedCard_eq (cuts : List (Core.BitSet n)) :
    OptimalCounterexampleAcquisition.relaxedCard (fam e cuts) = Acquisition.relaxedCard cuts := by
  have h : OptimalCounterexampleAcquisition.hittingSets (fam e cuts) =
      (((Core.BitSet.allSubsets n).filter (Acquisition.hitsListB cuts)).map (toSet e)).toFinset := by
    ext S
    obtain ⟨A, rfl⟩ := (toSet e).surjective S
    rw [OptimalCounterexampleAcquisition.mem_hittingSets, hits_iff]
    simp [Core.BitSet.mem_allSubsets, Acquisition.hitsListB_iff]
  unfold OptimalCounterexampleAcquisition.relaxedCard Acquisition.relaxedCard
  rw [h, List.toFinset_card_of_nodup
    (List.Nodup.map (toSet e).injective (Core.list_filter_nodup _ (Core.BitSet.allSubsets_nodup n))),
    List.length_map]

/-! ## Inputs of the loop -/

/-- A `Finset` optimizer read on core cut lists. -/
def pullOpt (opt : Finset (Finset U) → Option (Finset U))
    (cuts : List (Core.BitSet n)) : Option (Core.BitSet n) :=
  (opt (fam e cuts)).map (toSet e).symm

/-- A `Finset` oracle is a core oracle for the pulled-back predicate. -/
def pullOracle {F : Finset U → Prop}
    (oracle : OptimalCounterexampleAcquisition.ObstructionOracle F) :
    Acquisition.ObstructionOracle (pull e F) where
  answer A := (toSet e).symm (oracle.answer (toSet e A))
  disjoint_answer := by
    intro B hB i hiB hiA
    have h := oracle.disjoint_answer (toSet e B) hB
    have hm : e i ∈ toSet e B ∩ oracle.answer (toSet e B) :=
      Finset.mem_inter.2 ⟨(mem_toSet e B (e i)).2 (by simpa using hiB),
        by
          have := (mem_toSet e ((toSet e).symm (oracle.answer (toSet e B))) (e i)).2 (by simpa using hiA)
          simpa only [Equiv.apply_symm_apply] using this⟩
    rw [h] at hm
    simp at hm
  necessary_answer := by
    intro B hB
    refine (necessary_iff e F _).1 ?_
    rw [Equiv.apply_symm_apply]
    exact oracle.necessary_answer (toSet e B) hB

/-- The two complement oracles give the same answer. -/
theorem pullOracle_complement (F : Finset U → Prop)
    (hUp : OptimalCounterexampleAcquisition.UpwardClosed F) (A : Core.BitSet n) :
    (pullOracle e (OptimalCounterexampleAcquisition.complementOracle F hUp)).answer A =
      (Acquisition.complementOracle (pull e F) ((upwardClosed_iff e F).2 hUp)).answer A := by
  change (toSet e).symm (Finset.univ \ toSet e A) = Core.BitSet.compl A
  rw [← toSet_compl, Equiv.symm_apply_apply]

/-- A core outcome read as a `Finset` outcome. -/
def mapOutcome : Acquisition.AcquireOutcome n →
    OptimalCounterexampleAcquisition.AcquireOutcome U
  | .success B => .success (toSet e B)
  | .relaxedInfeasible => .relaxedInfeasible
  | .outOfFuel => .outOfFuel

/-- A Boolean test on sets read on bit vectors. -/
def pullDec (dec : Finset U → Bool) (A : Core.BitSet n) : Bool := dec (toSet e A)

/-! ## The two `acquire` loops are the same loop -/

theorem acquire_eq_core {F : Finset U → Prop}
    (opt : Finset (Finset U) → Option (Finset U))
    (oracle : OptimalCounterexampleAcquisition.ObstructionOracle F)
    (dec : Finset U → Bool) :
    ∀ (fuel : ℕ) (cuts : List (Core.BitSet n)),
      OptimalCounterexampleAcquisition.acquire opt oracle dec fuel (fam e cuts) =
        (mapOutcome e (Acquisition.acquire (pullOpt e opt) (pullOracle e oracle)
            (pullDec e dec) fuel cuts).1,
          (Acquisition.acquire (pullOpt e opt) (pullOracle e oracle)
            (pullDec e dec) fuel cuts).2.map (toSet e)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cuts
    cases h : opt (fam e cuts) with
    | none =>
      simp [OptimalCounterexampleAcquisition.acquire, Acquisition.acquire, pullOpt, h, mapOutcome]
    | some B =>
      cases hd : dec B <;>
        simp [OptimalCounterexampleAcquisition.acquire, Acquisition.acquire, pullOpt, pullDec, h, hd,
          mapOutcome]
  | succ k ih =>
    intro cuts
    cases h : opt (fam e cuts) with
    | none =>
      simp [OptimalCounterexampleAcquisition.acquire, Acquisition.acquire, pullOpt, h, mapOutcome]
    | some B =>
      cases hd : dec B with
      | true =>
        simp [OptimalCounterexampleAcquisition.acquire, Acquisition.acquire, pullOpt, pullDec, h, hd,
          mapOutcome]
      | false =>
        have hc : insert (oracle.answer B) (fam e cuts) =
            fam e ((pullOracle e oracle).answer ((toSet e).symm B) :: cuts) := by
          rw [fam_cons]
          simp [pullOracle]
        simp [OptimalCounterexampleAcquisition.acquire, Acquisition.acquire, pullOpt, pullDec, h, hd]
        rw [hc, ih]
        exact ⟨rfl, rfl⟩

/-! ## `Finset` theorems derived from the core ones -/

section Derived

variable {F : Finset U → Prop}
  (opt : Finset (Finset U) → Option (Finset U))
  (oracle : OptimalCounterexampleAcquisition.ObstructionOracle F)
  (dec : Finset U → Bool) (w : U → ℕ)

include e in
private theorem pulled_optSome
    (hOptSome : ∀ C B, opt C = some B → OptimalCounterexampleAcquisition.IsHittingOpt w C B)
    (cuts : List (Core.BitSet n)) (A : Core.BitSet n) (h : pullOpt e opt cuts = some A) :
    Acquisition.IsHittingOpt (w ∘ e) cuts A := by
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h
  refine (isHittingOpt_iff e w cuts _).1 ?_
  rw [Equiv.apply_symm_apply]
  exact hOptSome _ _ hB

/-- `acquire_correct` of the `Finset` file, from the core `acquire_correct`. -/
theorem acquire_correct_from_core
    (hOptSome : ∀ C B, opt C = some B → OptimalCounterexampleAcquisition.IsHittingOpt w C B)
    (hOptNone : ∀ C, opt C = none → ∀ S, ¬ OptimalCounterexampleAcquisition.Hits C S)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S)
    (fuel : ℕ) (C : Finset (Finset U))
    (hValid : OptimalCounterexampleAcquisition.ValidFamily F C)
    (hRank : OptimalCounterexampleAcquisition.relaxedCard C ≤ fuel) :
    (∃ B : Finset U,
      (OptimalCounterexampleAcquisition.acquire opt oracle dec fuel C).1 =
          OptimalCounterexampleAcquisition.AcquireOutcome.success B ∧
        OptimalCounterexampleAcquisition.GlobalOptimal w F B) ∨
    ((OptimalCounterexampleAcquisition.acquire opt oracle dec fuel C).1 =
        OptimalCounterexampleAcquisition.AcquireOutcome.relaxedInfeasible ∧
      ∀ S : Finset U, ¬ F S) := by
  let e := (Fintype.equivFin U).symm
  obtain ⟨cuts, rfl⟩ : ∃ cuts, C = fam e cuts := ⟨enum e C, (fam_enum e C).symm⟩
  have h := Acquisition.acquire_correct (F := pull e F) (pullOpt e opt) (pullOracle e oracle)
    (pullDec e dec) (w ∘ e) (pulled_optSome e opt w hOptSome)
    (by
      intro c hc S hS
      refine hOptNone (fam e c) (Option.map_eq_none_iff.1 hc) (toSet e S) ((hits_iff e c S).2 hS))
    (fun S => hDec (toSet e S)) fuel cuts ((validFamily_iff e F cuts).1 hValid)
    (by rwa [relaxedCard_eq] at hRank)
  rw [acquire_eq_core]
  rcases h with ⟨B, hB, hG⟩ | ⟨hI, hNo⟩
  · exact Or.inl ⟨toSet e B, by rw [hB]; rfl, (globalOptimal_iff e w F B).2 hG⟩
  · exact Or.inr ⟨by rw [hI]; rfl, (forall_iff e fun S => ¬ F S).2 hNo⟩

theorem abstract_acquisition_terminates_from_core
    (hOptSome : ∀ C B, opt C = some B → OptimalCounterexampleAcquisition.IsHittingOpt w C B)
    (hOptNone : ∀ C, opt C = none → ∀ S, ¬ OptimalCounterexampleAcquisition.Hits C S)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S) :
    (OptimalCounterexampleAcquisition.acquire opt oracle dec
        ((Finset.univ : Finset U).powerset).card (∅ : Finset (Finset U))).1 ≠
      OptimalCounterexampleAcquisition.AcquireOutcome.outOfFuel := by
  let e := (Fintype.equivFin U).symm
  have h := Acquisition.abstract_acquisition_terminates (F := pull e F) (pullOpt e opt)
    (pullOracle e oracle) (pullDec e dec) (w ∘ e) (pulled_optSome e opt w hOptSome)
    (by
      intro c hc S hS
      exact hOptNone (fam e c) (Option.map_eq_none_iff.1 hc) (toSet e S) ((hits_iff e c S).2 hS))
    (fun S => hDec (toSet e S))
  have hnil : (∅ : Finset (Finset U)) = fam e [] := by simp [fam]
  rw [Finset.card_powerset, Finset.card_univ, hnil, acquire_eq_core]
  change mapOutcome e _ ≠ _
  intro hbad
  apply h
  revert hbad
  generalize (Acquisition.acquire (pullOpt e opt) (pullOracle e oracle) (pullDec e dec)
    (2 ^ Fintype.card U) []).1 = o
  cases o <;> simp [mapOutcome]

theorem trace_candidates_hit_from_core
    (hOptHit : ∀ C B, opt C = some B → OptimalCounterexampleAcquisition.Hits C B)
    (fuel : ℕ) (C : Finset (Finset U)) (B : Finset U)
    (hB : B ∈ (OptimalCounterexampleAcquisition.acquire opt oracle dec fuel C).2) :
    OptimalCounterexampleAcquisition.Hits C B := by
  let e := (Fintype.equivFin U).symm
  obtain ⟨cuts, rfl⟩ : ∃ cuts, C = fam e cuts := ⟨enum e C, (fam_enum e C).symm⟩
  rw [acquire_eq_core] at hB
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
  refine (hits_iff e cuts A).2 ?_
  refine Acquisition.trace_candidates_hit (F := pull e F) (pullOpt e opt) (pullOracle e oracle)
    (pullDec e dec) ?_ fuel cuts A hA
  intro c X hX
  obtain ⟨Y, hY, rfl⟩ := Option.map_eq_some_iff.1 hX
  refine (hits_iff e c _).1 ?_
  rw [Equiv.apply_symm_apply]
  exact hOptHit _ _ hY

theorem acquire_trace_nodup_from_core
    (hOptSome : ∀ C B, opt C = some B → OptimalCounterexampleAcquisition.IsHittingOpt w C B)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S)
    (fuel : ℕ) (C : Finset (Finset U)) :
    (OptimalCounterexampleAcquisition.acquire opt oracle dec fuel C).2.Nodup := by
  let e := (Fintype.equivFin U).symm
  obtain ⟨cuts, rfl⟩ : ∃ cuts, C = fam e cuts := ⟨enum e C, (fam_enum e C).symm⟩
  rw [acquire_eq_core]
  exact List.Nodup.map (toSet e).injective
    (Acquisition.acquire_trace_nodup (F := pull e F) (pullOpt e opt) (pullOracle e oracle)
      (pullDec e dec) (w ∘ e) (pulled_optSome e opt w hOptSome)
      (fun S => hDec (toSet e S)) fuel cuts)

theorem unsuccessful_iterations_bounded_from_core
    (hOptSome : ∀ C B, opt C = some B → OptimalCounterexampleAcquisition.IsHittingOpt w C B)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S)
    (fuel : ℕ) (C : Finset (Finset U)) :
    (OptimalCounterexampleAcquisition.acquire opt oracle dec fuel C).2.length ≤
      ((Finset.univ : Finset U).powerset).card := by
  let e := (Fintype.equivFin U).symm
  obtain ⟨cuts, rfl⟩ : ∃ cuts, C = fam e cuts := ⟨enum e C, (fam_enum e C).symm⟩
  rw [acquire_eq_core, Finset.card_powerset, Finset.card_univ]
  change (List.map _ _).length ≤ _
  rw [List.length_map]
  exact Acquisition.unsuccessful_iterations_bounded (F := pull e F) (pullOpt e opt)
    (pullOracle e oracle) (pullDec e dec) (w ∘ e) (pulled_optSome e opt w hOptSome)
    (fun S => hDec (toSet e S)) fuel cuts

end Derived

/-! ## Cheapest hitting sets -/

/-- The core minimizer used as a `Finset` optimizer. -/
noncomputable def coreOpt (w : U → ℕ) (C : Finset (Finset U)) : Option (Finset U) :=
  (Acquisition.execMinCostHittingSet (w ∘ e) (enum e C)).map (toSet e)

theorem coreOpt_some (w : U → ℕ) (C : Finset (Finset U)) (B : Finset U)
    (h : coreOpt e w C = some B) : OptimalCounterexampleAcquisition.IsHittingOpt w C B := by
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.1 h
  have hopt : Acquisition.IsHittingOpt (w ∘ e) (enum e C) A :=
    Acquisition.execMinCostHittingSet_some_optimal (w ∘ e) (enum e C) hA
  have := (isHittingOpt_iff e w (enum e C) A).2 hopt
  rwa [fam_enum] at this

theorem coreOpt_none (w : U → ℕ) (C : Finset (Finset U)) (h : coreOpt e w C = none)
    (S : Finset U) : ¬ OptimalCounterexampleAcquisition.Hits C S := by
  intro hS
  obtain ⟨A, rfl⟩ := (toSet e).surjective S
  have hnone := Option.map_eq_none_iff.1 h
  refine (Acquisition.execMinCostHittingSet_none_iff (w ∘ e) (enum e C)).1 hnone ⟨A, ?_⟩
  refine (hits_iff e (enum e C) A).1 ?_
  rwa [fam_enum]

/-- A cheapest hitting set exists exactly when some hitting set exists. -/
theorem exists_hittingOpt_iff_from_core (w : U → ℕ) (C : Finset (Finset U)) :
    (∃ S, OptimalCounterexampleAcquisition.Hits C S) ↔
      ∃ B, OptimalCounterexampleAcquisition.IsHittingOpt w C B := by
  let e := (Fintype.equivFin U).symm
  refine ⟨fun ⟨S, hS⟩ => ?_, fun ⟨B, hB⟩ => ⟨B, hB.1⟩⟩
  cases h : coreOpt e w C with
  | none => exact absurd hS (coreOpt_none e w C h S)
  | some B => exact ⟨B, coreOpt_some e w C B h⟩

/-- The two minimizers fail together. -/
theorem optimizers_none_iff (w : U → ℕ) (C : Finset (Finset U)) :
    coreOpt e w C = none ↔
      OptimalCounterexampleAcquisition.exhaustiveOptimizer w C = none := by
  constructor
  · intro h
    cases h' : OptimalCounterexampleAcquisition.exhaustiveOptimizer w C with
    | none => rfl
    | some B =>
      exact absurd (OptimalCounterexampleAcquisition.exhaustiveOptimizer_some_spec w C h').1
        (coreOpt_none e w C h B)
  · intro h
    cases h' : coreOpt e w C with
    | none => rfl
    | some B =>
      exact absurd (coreOpt_some e w C B h').1
        (OptimalCounterexampleAcquisition.exhaustiveOptimizer_none_spec w C h B)

/-- When both minimizers answer, the costs are equal. The sets may differ. -/
theorem optimizers_cost_eq (w : U → ℕ) (C : Finset (Finset U)) (B B' : Finset U)
    (h : coreOpt e w C = some B)
    (h' : OptimalCounterexampleAcquisition.exhaustiveOptimizer w C = some B') :
    OptimalCounterexampleAcquisition.cost w B = OptimalCounterexampleAcquisition.cost w B' := by
  have hB := coreOpt_some e w C B h
  have hB' := OptimalCounterexampleAcquisition.exhaustiveOptimizer_some_spec w C h'
  exact le_antisymm (hB.2 B' hB'.1) (hB'.2 B hB.1)

/-- `executable_acquisition_correct` of the `Finset` file, from the core `acquire_correct`. -/
theorem executable_acquisition_correct_from_core (w : U → ℕ) (F : Finset U → Prop)
    (feas : Finset U → Bool) (hFeas : ∀ S : Finset U, feas S = true ↔ F S)
    (oracle : OptimalCounterexampleAcquisition.ObstructionOracle F) :
    (∃ B : Finset U,
      (OptimalCounterexampleAcquisition.acquire
          (OptimalCounterexampleAcquisition.exhaustiveOptimizer w) oracle feas
          ((Finset.univ : Finset U).powerset).card (∅ : Finset (Finset U))).1 =
          OptimalCounterexampleAcquisition.AcquireOutcome.success B ∧
        OptimalCounterexampleAcquisition.GlobalOptimal w F B) ∨
    ((OptimalCounterexampleAcquisition.acquire
          (OptimalCounterexampleAcquisition.exhaustiveOptimizer w) oracle feas
          ((Finset.univ : Finset U).powerset).card (∅ : Finset (Finset U))).1 =
        OptimalCounterexampleAcquisition.AcquireOutcome.relaxedInfeasible ∧
      ∀ S : Finset U, ¬ F S) :=
  acquire_correct_from_core (OptimalCounterexampleAcquisition.exhaustiveOptimizer w) oracle feas w
    (fun C _ h => OptimalCounterexampleAcquisition.exhaustiveOptimizer_some_spec w C h)
    (fun C h => OptimalCounterexampleAcquisition.exhaustiveOptimizer_none_spec w C h) hFeas
    ((Finset.univ : Finset U).powerset).card ∅
    (OptimalCounterexampleAcquisition.validFamily_empty F)
    (by rw [OptimalCounterexampleAcquisition.relaxedCard_empty])

/-! ## `execCegarHS` -/

/-- `execCegarHS` with fuel `k + 1` is the core `acquire` with fuel `k`, keeping only success. -/
theorem execCegarHS_eq_acquire {F : Core.BitSet n → Prop} (w : Fin n → ℕ)
    (feas : Core.BitSet n → Bool) (oracle : Acquisition.ObstructionOracle F) :
    ∀ (k : ℕ) (cuts : List (Core.BitSet n)),
      Acquisition.execCegarHS w feas oracle.answer (k + 1) cuts =
        match (Acquisition.acquire (Acquisition.execMinCostHittingSet w) oracle feas k cuts).1 with
        | .success B => some B
        | _ => none := by
  intro k
  induction k with
  | zero =>
    intro cuts
    cases h : Acquisition.execMinCostHittingSet w cuts with
    | none => simp [Acquisition.execCegarHS, Acquisition.acquire, h]
    | some B =>
      cases hd : feas B <;> simp [Acquisition.execCegarHS, Acquisition.acquire, h, hd]
  | succ k ih =>
    intro cuts
    cases h : Acquisition.execMinCostHittingSet w cuts with
    | none => simp [Acquisition.execCegarHS, Acquisition.acquire, h]
    | some B =>
      cases hd : feas B with
      | true => simp [Acquisition.execCegarHS, Acquisition.acquire, h, hd]
      | false =>
        rw [Acquisition.execCegarHS]
        simp only [h, hd, Acquisition.acquire, Bool.false_eq_true, ↓reduceIte]
        exact ih _

/-- `none` from `execCegarHS` does not by itself mean that no feasible set exists:
with one unit of fuel it returns `none` although the set `{0}` is feasible. -/
theorem execCegarHS_none_of_low_fuel :
    Acquisition.execCegarHS (n := 1) (fun _ => 1) (fun B => B 0) Core.BitSet.compl 1 [] = none ∧
      (fun B : Core.BitSet 1 => B 0) Core.BitSet.univ = true := by
  constructor <;> rfl

/-- On the same terms, `execCegarHS` and the `Finset` loop with `exhaustiveOptimizer`
both find a cheapest feasible set, of equal cost, or both find none. -/
theorem execCegarHS_agrees {F : Finset U → Prop} (w : U → ℕ) (dec : Finset U → Bool)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S)
    (oracle : OptimalCounterexampleAcquisition.ObstructionOracle F) :
    let core := Acquisition.execCegarHS (w ∘ e) (pullDec e dec) (pullOracle e oracle).answer
      (2 ^ n + 1) []
    let fs := (OptimalCounterexampleAcquisition.acquire
      (OptimalCounterexampleAcquisition.exhaustiveOptimizer w) oracle dec
      ((Finset.univ : Finset U).powerset).card (∅ : Finset (Finset U))).1
    (∃ A B, core = some A ∧ fs = OptimalCounterexampleAcquisition.AcquireOutcome.success B ∧
        OptimalCounterexampleAcquisition.GlobalOptimal w F (toSet e A) ∧
        OptimalCounterexampleAcquisition.GlobalOptimal w F B ∧
        OptimalCounterexampleAcquisition.cost w (toSet e A) =
          OptimalCounterexampleAcquisition.cost w B) ∨
    (core = none ∧ fs = OptimalCounterexampleAcquisition.AcquireOutcome.relaxedInfeasible ∧
      ∀ S, ¬ F S) := by
  intro core fs
  have hcore := Acquisition.executable_acquisition_correct (F := pull e F) (w ∘ e) (pullDec e dec)
    (fun S => hDec (toSet e S)) (pullOracle e oracle)
  have heq : core = _ := execCegarHS_eq_acquire (w ∘ e) (pullDec e dec) (pullOracle e oracle) (2 ^ n) []
  have hfs := executable_acquisition_correct_from_core w F dec hDec oracle
  rcases hcore with ⟨A, hA, hGA⟩ | ⟨hI, hNo⟩
  · have hGA' := (globalOptimal_iff e w F A).2 hGA
    rcases hfs with ⟨B, hB, hGB⟩ | ⟨_, hNoF⟩
    · refine Or.inl ⟨A, B, ?_, hB, hGA', hGB,
        le_antisymm (hGA'.2 B hGB.1) (hGB.2 _ hGA'.1)⟩
      rw [heq, hA]
    · exact absurd hGA'.1 (hNoF _)
  · have hNoF : ∀ S, ¬ F S := (forall_iff e fun S => ¬ F S).2 hNo
    rcases hfs with ⟨B, _, hGB⟩ | ⟨hB, _⟩
    · exact absurd hGB.1 (hNoF B)
    · refine Or.inr ⟨?_, hB, hNoF⟩
      rw [heq, hI]

/-! ## Same statements

Each line checks that the theorem derived from the core has the type of the original. -/

example : @acquire_correct_from_core = @OptimalCounterexampleAcquisition.acquire_correct := rfl
example : @executable_acquisition_correct_from_core = @OptimalCounterexampleAcquisition.executable_acquisition_correct := rfl
example : @abstract_acquisition_terminates_from_core = @OptimalCounterexampleAcquisition.abstract_acquisition_terminates := rfl
example : @trace_candidates_hit_from_core = @OptimalCounterexampleAcquisition.trace_candidates_hit := rfl
example : @acquire_trace_nodup_from_core = @OptimalCounterexampleAcquisition.acquire_trace_nodup := rfl
example : @unsuccessful_iterations_bounded_from_core = @OptimalCounterexampleAcquisition.unsuccessful_iterations_bounded := rfl

end CoreCegarBridge

#print axioms CoreCegarBridge.acquire_eq_core
#print axioms CoreCegarBridge.acquire_correct_from_core
#print axioms CoreCegarBridge.abstract_acquisition_terminates_from_core
#print axioms CoreCegarBridge.trace_candidates_hit_from_core
#print axioms CoreCegarBridge.acquire_trace_nodup_from_core
#print axioms CoreCegarBridge.unsuccessful_iterations_bounded_from_core
#print axioms CoreCegarBridge.exists_hittingOpt_iff_from_core
#print axioms CoreCegarBridge.optimizers_none_iff
#print axioms CoreCegarBridge.optimizers_cost_eq
#print axioms CoreCegarBridge.executable_acquisition_correct_from_core
#print axioms CoreCegarBridge.execCegarHS_eq_acquire
#print axioms CoreCegarBridge.execCegarHS_none_of_low_fuel
#print axioms CoreCegarBridge.execCegarHS_agrees
