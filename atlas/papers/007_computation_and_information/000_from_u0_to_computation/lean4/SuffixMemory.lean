import Computation.SeparatedWordsStateBound

namespace ComputationReview.SuffixMemory

open OmegaCodex.Computation.SeparatedWordsStateBound
open WitnessedDifference.BehavioralQuotient (run)

/-- Offset zero means the last bit. Missing letters have value false. -/
def language (offset : Nat) (w : List Bool) : Prop :=
  w.reverse.getD offset false = true

def push {width : Nat} (b : Bool) (s : Fin (2 ^ width)) : Fin (2 ^ width) :=
  (((BitVec.ofFin s).concat b).setWidth width).toFin

def machine (offset : Nat) : DFA (Fin (2 ^ (offset + 1))) Bool where
  delta := push
  start := (0#(offset + 1)).toFin
  accept := fun s => (BitVec.ofFin s).getLsbD offset

theorem window (width : Nat) (recent : List Bool) (i : Nat) (hi : i < width) :
    (BitVec.ofFin (run (push (width := width)) recent.reverse (0#width).toFin)).getLsbD i =
      recent.getD i false := by
  induction recent generalizing i with
  | nil => simp [run, List.getD]
  | cons b rest ih =>
    rw [List.reverse_cons, run_append]
    change (BitVec.ofFin (push b _)).getLsbD i = _
    simp only [push, BitVec.ofFin_toFin, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    cases i with
    | zero => simp [List.getD]
    | succ i =>
      simpa [List.getD] using ih i (by omega)

theorem recognizes (offset : Nat) : Recognizes (machine offset) (language offset) := by
  intro w
  have h := window (offset+1) w.reverse offset (Nat.lt_succ_self _)
  rw [List.reverse_reverse] at h
  exact iff_of_eq (congrArg (· = true) h)

/-- All words of width w, with their last bit at index zero. -/
def access {width : Nat} (s : Fin (2 ^ width)) : List Bool :=
  (List.ofFn fun j : Fin width => (BitVec.ofFin s).getLsbD j.val).reverse

theorem expose (offset i : Nat) (hi : i ≤ offset) (s : Fin (2 ^ (offset+1))) :
    ((access s ++ List.replicate (offset-i) false).reverse.getD offset false) =
      (BitVec.ofFin s).getLsbD i := by
  simp only [access, List.reverse_append, List.reverse_replicate, List.reverse_reverse,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_replicate, show offset - (offset-i) = i by omega,
    List.getElem?_ofFn, dif_pos (show i < offset+1 by omega), Option.getD_some]

theorem separated (offset : Nat) :
    PairwiseSeparated (language offset) (access (width := offset+1)) := by
  intro s t hne
  by_cases h : ∃ i : Fin (offset+1),
      (BitVec.ofFin s).getLsbD i.val ≠ (BitVec.ofFin t).getLsbD i.val
  · obtain ⟨i, differs⟩ := h
    refine ⟨List.replicate (offset-i.val) false, ?_⟩
    intro equiv
    unfold language at equiv
    rw [expose offset i.val (by omega), expose offset i.val (by omega)] at equiv
    cases hs : (BitVec.ofFin s).getLsbD i.val <;>
      cases ht : (BitVec.ofFin t).getLsbD i.val <;> simp_all
  · apply False.elim
    apply hne
    have eqv : BitVec.ofFin s = BitVec.ofFin t := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases same : (BitVec.ofFin s).getLsbD i = (BitVec.ofFin t).getLsbD i
      · exact same
      · exact False.elim (h ⟨⟨i, hi⟩, same⟩)
    exact congrArg BitVec.toFin eqv

theorem state_minimum (offset : Nat) :
    StateMinimum (language offset) (2 ^ (offset + 1)) :=
  minimum_of_separated (machine offset) (recognizes offset) access (separated offset)

/-- Decide whether the input represents a nonzero unsigned binary integer. -/
def anyMachine : DFA (Fin 2) Bool where
  delta := fun b s => if b then 1 else s
  start := 0
  accept := fun s => s == 1

theorem any_run (w : List Bool) (s : Fin 2) :
    run anyMachine.delta w s = if w.any id then 1 else s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    change run anyMachine.delta w (if b then 1 else s) = _
    rw [ih]
    cases b <;> cases h : w.any id <;> simp [List.any_cons, h]

theorem any_recognizes : Recognizes anyMachine (fun w => w.any id = true) := by
  intro w
  change ((run anyMachine.delta w 0 == (1 : Fin 2)) = true) ↔ w.any id = true
  rw [any_run]
  cases h : w.any id <;> decide

theorem any_minimum : StateMinimum (fun w => w.any id = true) 2 := by
  let words : Fin 2 → List Bool := fun i => if i = 0 then [] else [true]
  apply minimum_of_separated anyMachine any_recognizes words
  exact pairwise_of_table any_recognizes words (fun _ _ => []) (by decide)

end ComputationReview.SuffixMemory
