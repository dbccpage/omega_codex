import Std

namespace ComputationReview.WordCode

inductive Slot (α : Type) where
  | empty
  | stop
  | letter (a : α)
  deriving DecidableEq, Repr

open Slot

-- Each slot contains at most one label. A gap requires an earlier stop.
def valid : List (Slot α) → Prop
  | [] => True
  | empty :: _ => False
  | stop :: _ => True
  | letter _ :: rest => valid rest

def below : List (Slot α) → List (Slot α) → Prop
  | [], [] => True
  | a :: xs, b :: ys => (a = empty ∨ a = b) ∧ below xs ys
  | _, _ => False

def code (word : List α) (padding : Nat) : List (Slot α) :=
  word.map letter ++ stop :: List.replicate padding empty

theorem code_valid (word : List α) (padding : Nat) : valid (code word padding) := by
  induction word with
  | nil => trivial
  | cons a w ih => exact ih

theorem below_empty (n : Nat) (x : List (Slot α))
    (h : below x (List.replicate n empty)) : x = List.replicate n empty := by
  induction n generalizing x with
  | zero => cases x <;> simp_all [below]
  | succ n ih =>
    cases x with
    | nil => simp [List.replicate_succ, below] at h
    | cons a xs =>
      simp only [List.replicate_succ, below, or_self] at h ⊢
      rw [h.1, ih xs h.2]

theorem isolated (word : List α) (padding : Nat) (x : List (Slot α))
    (hx : valid x) (hle : below x (code word padding)) : x = code word padding := by
  induction word generalizing x with
  | nil =>
    cases x with
    | nil => cases hle
    | cons a xs =>
      change (a = empty ∨ a = stop) ∧ below xs (List.replicate padding empty) at hle
      rcases hle with ⟨ha, ht⟩
      rcases ha with rfl | rfl
      · cases hx
      · exact congrArg (List.cons stop) (below_empty padding xs ht)
  | cons b w ih =>
    cases x with
    | nil => cases hle
    | cons a xs =>
      change (a = empty ∨ a = letter b) ∧ below xs (code w padding) at hle
      rcases hle with ⟨ha, ht⟩
      rcases ha with rfl | rfl
      · cases hx
      · exact congrArg (List.cons (letter b)) (ih xs hx ht)

theorem below_refl (x : List (Slot α)) : below x x := by
  induction x with
  | nil => trivial
  | cons a xs ih => exact ⟨Or.inr rfl, ih⟩

theorem monomial_at_code (x : List (Slot α)) (hx : valid x) (w : List α) (k : Nat) :
    below x (code w k) ↔ x = code w k :=
  ⟨isolated w k x hx, fun h => h ▸ below_refl _⟩

-- Extend each prefix letter by every allowed suffix.
def prependEach (heads : List (Slot α)) (tails : List (List (Slot α))) :=
  heads.flatMap fun a => tails.map (List.cons a)

def freeRows (letters : List α) : Nat → List (List (Slot α))
  | 0 => [[]]
  | n+1 => prependEach (empty :: stop :: letters.map letter) (freeRows letters n)

def validRows (letters : List α) : Nat → List (List (Slot α))
  | 0 => [[]]
  | n+1 => (freeRows letters n).map (List.cons stop) ++
      prependEach (letters.map letter) (validRows letters n)

theorem cons_mem_prepend (a : Slot α) (xs : List (Slot α)) (heads : List (Slot α))
    (tails : List (List (Slot α))) :
    a :: xs ∈ prependEach heads tails ↔ a ∈ heads ∧ xs ∈ tails := by
  simp [prependEach, List.mem_flatMap, List.mem_map]

theorem free_mem (letters : List α) (all : ∀ a, a ∈ letters) (n : Nat) (x : List (Slot α)) :
    x ∈ freeRows letters n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [freeRows]
  | succ n ih =>
    cases x with
    | nil => simp [freeRows, prependEach, List.mem_flatMap, List.mem_map]
    | cons a xs =>
      rw [freeRows, cons_mem_prepend, ih]
      cases a <;> simp [all]

theorem valid_mem (letters : List α) (all : ∀ a, a ∈ letters) (n : Nat) (x : List (Slot α)) :
    x ∈ validRows letters n ↔ x.length = n ∧ valid x := by
  induction n generalizing x with
  | zero => cases x <;> simp [validRows, valid]
  | succ n ih =>
    cases x with
    | nil => simp [validRows, prependEach, List.mem_flatMap, List.mem_map]
    | cons a xs =>
      rw [validRows, List.mem_append, cons_mem_prepend, ih]
      cases a <;> simp [List.mem_map, free_mem letters all, valid, all]

theorem prepend_length (heads : List (Slot α)) (tails : List (List (Slot α))) :
    (prependEach heads tails).length = heads.length * tails.length := by
  induction heads with
  | nil => simp [prependEach]
  | cons a rest ih =>
    simp [prependEach, Nat.add_mul] at ih ⊢
    omega

theorem free_length (letters : List α) (n : Nat) :
    (freeRows letters n).length = (letters.length + 2)^n := by
  induction n with
  | zero => simp [freeRows]
  | succ n ih => simp [freeRows, prepend_length, ih, Nat.pow_succ, Nat.mul_comm]

theorem twice_valid_length (letters : List α) (n : Nat) :
    2 * (validRows letters n).length = (letters.length + 2)^n + letters.length^n := by
  induction n with
  | zero => simp [validRows]
  | succ n ih =>
    simp only [validRows, List.length_append, List.length_map, prepend_length, free_length,
      Nat.mul_add, Nat.pow_succ]
    grind

theorem two_slots_unary :
    validRows [()] 2 =
      [[stop, empty], [stop, stop], [stop, letter ()], [letter (), stop], [letter (), letter ()]] := rfl

-- Four input bits in order E0, A0, E1, A1. A mask indexes a squarefree monomial.
def bit (mask i : Nat) : Bool := mask.testBit i

def zeroStepWeight (mask : Nat) : Nat :=
  let e := bit mask 0
  let a := bit mask 1
  let f := bit mask 2
  let b := bit mask 3
  let ok := !(e && a) && !(f && b) && (e || a) && (f || b || e)
  ((List.range 3).filter fun place => ok && (place == 0) && e).length

def evalClause (input : Nat) : Nat :=
  (((List.range 16).filter fun support => (support &&& input) == support).map zeroStepWeight).sum % 2

theorem zero_step_coefficients :
    (List.range 16).filter (fun s => zeroStepWeight s != 0) = [1, 5, 9] ∧
    ((List.range 16).map zeroStepWeight).sum = 3 := by decide

theorem same_word_values : evalClause 1 = 1 ∧ evalClause 6 = 0 := by decide

theorem distinct_off_code : evalClause 5 = 0 ∧ bit 5 0 = true := by decide

end ComputationReview.WordCode
