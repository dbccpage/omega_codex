import Aleph.«0.2.5.0.1.ColumnInstallation»

/-!
# Aleph.«0.2.5.0.14.RosterPreparation»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/RosterPreparation.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# Preparing the finite instrument from the archived starting state

The roster uses the labels 0 through n-1. The program explicitly submits an
assertion, retention and protection event for every ordered distinct pair.
It also declares the empty observer. These are choices of this construction.
-/
namespace OmegaCodex.Genesis.GenesisRoster

open PrimitivePassage Derivation OmegaCodex.Genesis.GenesisRealization

def orderedPairs (n : Nat) : List (Nat × Nat) :=
  ((List.range n).flatMap fun i => (List.range n).map (Prod.mk i)).filter
    fun p => decide (p.1 ≠ p.2)

private theorem mem_pairs (n i j : Nat) :
    (i,j) ∈ orderedPairs n ↔ i < n ∧ j < n ∧ i ≠ j := by
  simp [orderedPairs, and_assoc]

def recordPair (p : Nat × Nat) : List PEvent :=
  [.assertWit p.1 p.2, .admitWit p.1 p.2, .protect p.1 p.2]

def prepareEvents (n : Nat) : List PEvent :=
  ((List.range n).map PEvent.admitOcc ++ [.declareObs]) ++ (orderedPairs n).flatMap recordPair

private theorem fill_roster (n : Nat) :
    replayP ((List.range n).map PEvent.admitOcc) genesisP =
      {genesisP with occ := List.range n} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, replay_append, ih]
    change step {genesisP with occ := List.range n} (.admitOcc n) =
      {genesisP with occ := List.range n ++ [n]}
    simp [step, genesisP]

private theorem record_pair (s : PState) (p : Nat × Nat)
    (live : s.halted = false) (guardedPair : wfPair s p.1 p.2 = true) :
    replayP (recordPair p) s = {s with
      asserted := insertNew s.asserted p
      wit := insertNew s.wit p
      prot := insertNew s.prot p} := by
  obtain ⟨i,j⟩ := p
  have gate := guardedPair
  simp only [wfPair, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at gate
  by_cases ha : (i,j) ∈ s.asserted <;> by_cases hw : (i,j) ∈ s.wit <;>
    by_cases hp : (i,j) ∈ s.prot <;>
    simp [recordPair, replayP, step, wfPair, live, gate.1.1, gate.1.2, gate.2, ha, hw, hp, insertNew]
  rw [← live]

private theorem stock (s : PState) (ps : List (Nat × Nat)) (live : s.halted = false)
    (guard : ∀ p ∈ ps, wfPair s p.1 p.2 = true) :
    replayP (ps.flatMap recordPair) s = {s with
      asserted := ps.foldl insertNew s.asserted,
      wit := ps.foldl insertNew s.wit, prot := ps.foldl insertNew s.prot} := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, replay_append, record_pair s p live (guard p (by simp))]
    apply ih
    · exact live
    · intro q hq
      exact guard q (List.mem_cons_of_mem p hq)

private theorem mem_stock (ps initial : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ ps.foldl insertNew initial ↔ p ∈ initial ∨ p ∈ ps := by
  induction ps generalizing initial with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_insertNew, List.mem_cons, or_assoc]

/-- Every finite roster, including the empty and singleton rosters, can be
prepared by replay from genesisP. The relations were installed by events. -/
theorem prepare_from_genesis (n : Nat) :
    let s := replayP (prepareEvents n) genesisP
    Prepared n s ∧ s.obs = some [] := by
  let initial : PState := {genesisP with occ := List.range n, obs := some []}
  have start : replayP ((List.range n).map PEvent.admitOcc ++ [.declareObs]) genesisP = initial := by
    rw [replay_append, fill_roster]
    rfl
  have guard : ∀ p ∈ orderedPairs n, wfPair initial p.1 p.2 = true := by
    rintro ⟨i,j⟩ member
    obtain ⟨hi, hj, ne⟩ := (mem_pairs n i j).mp member
    simp [wfPair, initial, hi, hj, ne]
  dsimp only
  rw [prepareEvents, replay_append, start, stock initial _ rfl guard]
  refine ⟨⟨List.length_range, rfl, rfl, ?_⟩, rfl⟩
  intro i j ne
  have mem := (mem_pairs n i.val j.val).mpr ⟨i.isLt, j.isLt, fun h => ne (Fin.ext h)⟩
  exact ⟨(mem_stock _ _ _).mpr (Or.inr mem), (mem_stock _ _ _).mpr (Or.inr mem)⟩

end OmegaCodex.Genesis.GenesisRoster
