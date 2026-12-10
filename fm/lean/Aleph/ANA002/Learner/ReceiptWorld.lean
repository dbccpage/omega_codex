/-!
Receipts on a four-occasion world.

This file defines `world4`, a `Receipt` of what practice checked, and the
need, identity, and pool lesson receipts on parity.
AuthorityEffect: None.
Results hold on the shared terms: the need `parity` and a lesson former
(`byNeed`, `byIdentity`, or `poolLesson`).
DAG section: aleph:sec_8.
Restates aleph_001.lean lines 9300-9362.
On two passes the need lesson retains one mistake, the pool lesson two, and
the identity lesson three. Each receipt ends with zero active obstructions;
the retained ledger stays non-empty. Those two counts are separate fields.
-/

namespace Aleph.ANA002.Learner.ReceiptWorld

/-- The record of what was checked against the terms. -/
structure Receipt where
  occasions : Nat
  wrongAnswers : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

/-- Added features, most recent first, and the retained mistake ledger. -/
structure State where
  features : List (Fin 4 → Bool)
  ledger : List (Fin 4 × Fin 4)

/-- A lesson former: left end, right end, then the occasion asked. -/
abbrev Lesson := Fin 4 → Fin 4 → Fin 4 → Bool

def bare : State := { features := [], ledger := [] }

def parity (h : Fin 4) : Nat := h.val % 2

def world4 : List (Fin 4) := [0, 1, 2, 3]

theorem world4_complete : ∀ h : Fin 4, h ∈ world4
  | 0 => List.Mem.head _
  | 1 => List.Mem.tail _ (List.Mem.head _)
  | 2 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

def report (σ : State) (h : Fin 4) : List Bool :=
  σ.features.map (fun f => f h)

def mistake (σ : State) (a b : Fin 4) : Bool :=
  (report σ a == report σ b) && (parity a != parity b)

/-- Oracle lesson: same need as the left end. -/
def byNeed (a _b h : Fin 4) : Bool := decide (parity h = parity a)

/-- Memorizing lesson: the occasion is the left end. -/
def byIdentity (a _b h : Fin 4) : Bool := decide (h = a)

def learn (lesson : Lesson) (σ : State) (e : Fin 4 × Fin 4) : State :=
  if mistake σ e.1 e.2 then
    { features := lesson e.1 e.2 :: σ.features, ledger := e :: σ.ledger }
  else
    σ

def consult (world : List (Fin 4)) (σ : State) (x : Fin 4) : Option (Fin 4) :=
  world.find? (fun y => report σ y == report σ x)

def answer (world : List (Fin 4)) (σ : State) (x : Fin 4) : Option Nat :=
  (consult world σ x).map parity

def act (lesson : Lesson) (world : List (Fin 4)) (σ : State) (x : Fin 4) : State :=
  match consult world σ x with
  | some h => learn lesson σ (h, x)
  | none => σ

def practice (lesson : Lesson) (world : List (Fin 4)) (σ : State) : List (Fin 4) → State
  | [] => σ
  | x :: xs => practice lesson world (act lesson world σ x) xs

def practiceWrongs (lesson : Lesson) (world : List (Fin 4)) (σ : State) : List (Fin 4) → Nat
  | [] => 0
  | x :: xs =>
    (if answer world σ x == some (parity x) then 0 else 1) +
      practiceWrongs lesson world (act lesson world σ x) xs

def pairsWith (v w : List (Fin 4)) : List (Fin 4 × Fin 4) :=
  v.flatMap (fun a => w.map (fun b => (a, b)))

def obstructions (σ : State) (world : List (Fin 4)) : Nat :=
  ((pairsWith world world).filter (fun e => mistake σ e.1 e.2)).length

def practiceReceipt (lesson : Lesson) (xs : List (Fin 4)) : Receipt :=
  let done := practice lesson world4 bare xs
  { occasions := xs.length
    wrongAnswers := practiceWrongs lesson world4 bare xs
    mistakesRetained := done.ledger.length
    obstructionsBefore := obstructions bare world4
    obstructionsAfter := obstructions done world4 }

def twoPasses : List (Fin 4) := world4 ++ world4

theorem receipt_byNeed : practiceReceipt byNeed twoPasses = ⟨8, 1, 1, 8, 0⟩ := by
  decide

theorem receipt_byIdentity : practiceReceipt byIdentity twoPasses = ⟨8, 3, 3, 8, 0⟩ := by
  decide

def isZero (h : Fin 4) : Bool := decide (h.val = 0)

def isOdd (h : Fin 4) : Bool := decide (parity h = 1)

/-- Pool features: "is zero" and "is odd". -/
def pool4 : List (Fin 4 → Bool) := [isZero, isOdd]

theorem parity_zero_or_one : ∀ h : Fin 4, parity h = 0 ∨ parity h = 1
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl
  | 2 => Or.inl rfl
  | 3 => Or.inr rfl

theorem isOdd_ne_of_parity : ∀ a b : Fin 4, parity a ≠ parity b → isOdd a ≠ isOdd b := by
  decide

theorem pool4_covers : ∀ a b : Fin 4, parity a ≠ parity b → ∃ f ∈ pool4, f a ≠ f b :=
  fun a b h => ⟨isOdd, List.Mem.tail _ (List.Mem.head _), isOdd_ne_of_parity a b h⟩

def firstSeparator (a b : Fin 4) : Option (Fin 4 → Bool) :=
  pool4.find? (fun f => f a != f b)

/-- Need-free lesson: the first pool feature that splits the witnessed pair. -/
def poolLesson (a b h : Fin 4) : Bool :=
  match firstSeparator a b with
  | some f => f h
  | none => false

theorem receipt_pool : practiceReceipt poolLesson twoPasses = ⟨8, 2, 2, 8, 0⟩ := by
  decide

end Aleph.ANA002.Learner.ReceiptWorld
