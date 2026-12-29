import Aleph.«0.3.3.0.0.Passage»
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Declared column reports in the passage

Columns contain admitted position indices. A reader sees one membership bit per
column, in declaration order. The directed witness and protection stores select
which equal readings constitute an active demand. Reachability supplies the
off-diagonal invariant for the selected pair.
-/

namespace OmegaCodex.Genesis.GenesisReadings

open PrimitivePassage

/-- The bits a reader with access to these columns gets at one position. -/
def columnReading : List (List Nat) → Nat → List Bool
  | [], _ => []
  | c :: cs, i => decide (i ∈ c) :: columnReading cs i

theorem reading_eq_iff (cols : List (List Nat)) (i j : Nat) :
    columnReading cols i = columnReading cols j ↔
      ∀ c ∈ cols, (i ∈ c ↔ j ∈ c) := by
  induction cols with
  | nil => simp [columnReading]
  | cons c cs ih =>
    have bit : decide (i ∈ c) = decide (j ∈ c) ↔ (i ∈ c ↔ j ∈ c) := by
      by_cases hi : i ∈ c <;> by_cases hj : j ∈ c <;> simp [hi, hj]
    simp only [columnReading, List.cons.injEq, List.forall_mem_cons, bit, ih]

/-- This is the zero judgment used by the archived passage simulator. -/
theorem zero_iff_reading (cols : List (List Nat)) (i j : Nat) :
    zeroP cols i j = true ↔ columnReading cols i = columnReading cols j := by
  induction cols with
  | nil => simp [zeroP, sepP, columnReading]
  | cons c cs ih =>
    rw [zeroP_cons]
    by_cases hi : i ∈ c <;> by_cases hj : j ∈ c <;>
      simp [columnReading, sepCol, hi, hj, ih]

end OmegaCodex.Genesis.GenesisReadings

namespace Aleph.PassageReports

open PrimitivePassage OmegaCodex.Genesis.GenesisReadings

/-- Exact directed restriction of the report obstruction on a replay from genesis. -/
theorem reachable_obstruction_iff (history : List PEvent) (cols : List (List Nat))
    (observed : (replayP history genesisP).obs = some cols) (i j : Nat) :
    let s := replayP history genesisP
    obstP s i j = true ↔ (i, j) ∈ s.wit ∧ (i, j) ∈ s.prot ∧
      Obstruction.O (columnReading cols) id i j := by
  dsimp only
  rw [obst_agrees_when_declared _ cols observed]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_iff_reading]
  constructor
  · rintro ⟨⟨retained, protectedPair⟩, same⟩
    exact ⟨retained, protectedPair, same, (reachable_protected_pair history i j protectedPair).2.2.1⟩
  · rintro ⟨retained, protectedPair, same, _⟩
    exact ⟨⟨retained, protectedPair⟩, same⟩

theorem reachable_irreflexive (history : List PEvent) (i : Nat) :
    obstP (replayP history genesisP) i i = false := by
  cases h : obstP (replayP history genesisP) i i with
  | false => rfl
  | true =>
    have protectedPair := of_decide_eq_true (gates_of_obst _ _ _ h).2.1
    exact False.elim ((reachable_protected_pair history i i protectedPair).2.2.1 rfl)

/-- The ordered pair in the replay is retained and protected in one direction. -/
def forwardHistory : List PEvent :=
  [.admitOcc 0, .admitOcc 1, .assertWit 0 1, .admitWit 0 1, .protect 0 1, .declareObs]

theorem reachable_directed :
    let s := replayP forwardHistory genesisP
    obstP s 0 1 = true ∧ obstP s 1 0 = false := by decide

/-- A diagonal raw state cannot have been produced by this machine from genesis. -/
def forgedDiagonal : PState :=
  { genesisP with occ := [0], wit := [(0, 0)], prot := [(0, 0)], obs := some [] }

theorem forged_diagonal : obstP forgedDiagonal 0 0 = true := by decide

theorem forged_unreachable (history : List PEvent) : forgedDiagonal ≠ replayP history genesisP := by
  intro h
  have f := reachable_irreflexive history 0
  rw [← h, forged_diagonal] at f
  contradiction

/-- A newly declared column contributes its membership bit after all old readings. -/
theorem reading_append_column (cols : List (List Nat)) (c : List Nat) (x : Nat) :
    columnReading (cols ++ [c]) x = columnReading cols x ++ [decide (x ∈ c)] := by
  induction cols with
  | nil => rfl
  | cons d ds ih => simp [columnReading, ih]

#print axioms reachable_obstruction_iff
#print axioms reachable_irreflexive
#print axioms reachable_directed
#print axioms forged_unreachable
#print axioms reading_append_column

end Aleph.PassageReports
