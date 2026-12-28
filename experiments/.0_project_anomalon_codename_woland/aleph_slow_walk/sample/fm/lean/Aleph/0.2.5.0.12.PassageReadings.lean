import Aleph.«0.2.5.0.4.ContextReadings»
import Aleph.«0.4.4.0.136.TraceAlgebra»

/-!
# Aleph.«0.2.5.0.12.PassageReadings»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/PassageReadings.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# A reachable obstruction and its repair

Positions are indices into the replay's own occurrence list. A reader receives
the declared columns at a supplied position. With no declared observation
the readout is absent. A declared empty list produces a present empty reading.
-/
namespace OmegaCodex.Genesis.GenesisPassage

open PrimitivePassage OmegaCodex.Genesis.GenesisReadings
open OmegaCodex.Cosmos.EncounterPerformance

def positionView {n : Nat} (s : PState) (i : Fin n) : Option (List Bool) :=
  s.obs.map fun cols => columnReading cols i.val

/-- An active pair in a replay is formally recorded and unequal. Its old
columns give the same reading at both ends, so they cannot identify the first. -/
theorem obstruction_before (events : List PEvent)
    (i j : Fin (replayP events genesisP).occ.length)
    (active : obstP (replayP events genesisP) i.val j.val = true) :
    let s := replayP events genesisP
    (i.val, j.val) ∈ s.wit ∧ (i.val, j.val) ∈ s.asserted ∧ i ≠ j ∧
      ¬ WarrantsAt (positionView s) (fun k => k = i) i := by
  let s := replayP events genesisP
  have prot := of_decide_eq_true (gates_of_obst s i j active).2.1
  obtain ⟨retained, asserted, ne, _, _⟩ := reachable_protected_pair events i j prot
  have different : i ≠ j := fun same => ne (congrArg Fin.val same)
  refine ⟨retained, asserted, different, ?_⟩
  intro warrant
  apply different
  apply Eq.symm
  apply (warrantsAt_iff _ _ _).mp warrant j
  cases obs : s.obs with
  | none =>
    change s.obs.map _ = s.obs.map _
    rw [obs]
    rfl
  | some cols =>
    have gates := (obst_agrees_when_declared s cols obs i j).symm.trans active
    simp only [Bool.and_eq_true] at gates
    have same := (zero_iff_reading cols i j).mp gates.2
    change s.obs.map _ = s.obs.map _
    simp only [obs, Option.map_some, Option.some.injEq]
    exact same.symm

/-- At a declared singleton column the positive bit isolates its registered
position, even when other columns identify several alternatives. -/
theorem identifies_of_singleton {n : Nat} (s : PState) (i : Fin n)
    {cols : List (List Nat)} (obs : s.obs = some cols) (member : [i.val] ∈ cols) :
    WarrantsAt (positionView s) (fun k => k = i) i := by
  apply (warrantsAt_iff _ _ _).mpr
  intro k same
  simp only [positionView, obs, Option.map_some, Option.some.injEq] at same
  have iff := (reading_eq_iff cols k i).mp same [i.val] member
  apply Fin.ext
  exact List.mem_singleton.mp (iff.mpr (by simp))

/-- Execute the archived two-event proposal. The new singleton isolates i
on the original roster; the new column is delivered as part of the view. -/
theorem repair_identifies (events : List PEvent)
    (i j : Fin (replayP events genesisP).occ.length)
    (active : obstP (replayP events genesisP) i.val j.val = true)
    (live : (replayP events genesisP).halted = false)
    (license : (replayP events genesisP).licensed = true) :
    let s := replayP events genesisP
    let block := [PEvent.setBudget 1, PEvent.addCol [i.val]]
    let after := replayP block s
    block ∈ nextFamilyP s ∧ after.occ = s.occ ∧ after.budget = 0 ∧
      obstP after i.val j.val = false ∧
      (∃ cols, s.obs = some cols ∧ after.obs = some (cols ++ [[i.val]])) ∧
      WarrantsAt (positionView after) (fun k => k = i) i := by
  let s := replayP events genesisP
  have prot := of_decide_eq_true (gates_of_obst s i j active).2.1
  have pair := reachable_protected_pair events i j prot
  obtain ⟨cols, obs⟩ : ∃ cols, s.obs = some cols := by
    cases h : s.obs with
    | none => exact False.elim (Bool.noConfusion ((obst_requires_observation s i j h).symm.trans active))
    | some cols => exact ⟨cols, rfl⟩
  have proposal := extension_always_available s i j active pair.2.2.1 i.isLt prot
  have checks := (List.mem_filter.mp proposal).2
  simp only [Bool.and_eq_true] at checks
  have ok := checks.1
  have liveS : s.halted = false := live
  have fund : step s (.setBudget 1) = {s with budget := 1} := by simp [step, liveS]
  have outcome : replayP [.setBudget 1, .addCol [i.val]] s =
      TransitionAlphabet.colS {s with budget := 1} cols [i.val] := by
    change step (step s (.setBudget 1)) (.addCol [i.val]) = _
    rw [fund]
    exact TransitionAlphabet.step_addCol_acc _ cols _ live obs ok license (Nat.zero_lt_succ 0)
  have next := reachable_extension_progress events i j active
  have colsAfter := congrArg PState.obs outcome
  have occAfter := congrArg PState.occ outcome
  have budgetAfter := congrArg PState.budget outcome
  exact ⟨next.1, occAfter, budgetAfter,
    next.2 live license, ⟨cols, obs, colsAfter⟩,
    identifies_of_singleton _ i colsAfter (by simp)⟩

/-- Aligned records and their erased events yield literally the same position
view, for any roster on which the records are being read. -/
theorem trace_reading {n : Nat} (s : PState) (records : List TraceAlgebra.TRecord)
    (aligned : TraceAlgebra.Aligned s records) (i : Fin n) :
    positionView (TraceAlgebra.endState s records) i =
      positionView (replayP (TraceAlgebra.eraseTrace records) s) i :=
  congrArg (fun state => positionView state i) (TraceAlgebra.replay_erases records s aligned).symm

end OmegaCodex.Genesis.GenesisPassage
