import Aleph.«0.0.0.0.1.Relation»

/-!
# Aleph.«0.1.1.1.0.TallyArithmetic» — zero, next, previous, count, order, add, multiply

AuthorityEffect: None.

Tallies of marks: `zero` and `next`. Previous carries a typed refusal at zero.
Counting a list, a strict order, addition and multiplication follow, each read
back into host `Nat` through `toNat`. The subtraction obstruction closes the
file; `Aleph.«0.1.1.2.0.SignedDifference»` removes it.

Terms: Lean core `Nat`, `List`, `Option`, and `omega` for host arithmetic after
the `toNat` crosswalk. These are host specifications adjacent to the learner,
not structures it synthesizes.

Source: §3 `Tally` of `AnomalonCosmos/TheAleph/aleph.lean` (`aleph:sec_3`).
-/

open Aleph.Relation

namespace Aleph.Arithmetic

/-- Tallies of marks. -/
inductive Tally where
  | zero : Tally
  | next : Tally → Tally
  deriving DecidableEq, Repr

namespace Tally

/-- Read a tally as a host natural number. -/
def toNat : Tally → Nat
  | zero => 0
  | next t => t.toNat + 1

/-- Write a host natural number as a tally. -/
def ofNat : Nat → Tally
  | 0 => zero
  | n + 1 => next (ofNat n)

/-- Writing then reading returns the number. -/
theorem toNat_ofNat : ∀ n, (ofNat n).toNat = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (toNat_ofNat n)

/-- Reading then writing returns the tally. -/
theorem ofNat_toNat : ∀ t, ofNat t.toNat = t
  | zero => rfl
  | next t => congrArg next (ofNat_toNat t)

/-- `next` never lands on `zero`. -/
theorem next_ne_zero (t : Tally) : next t ≠ zero := by
  intro h; cases h

/-- `next` is injective. -/
theorem next_inj {s t : Tally} (h : next s = next t) : s = t := by
  cases h; rfl

/-- Previous, with a typed refusal (`none`) at zero. -/
def prev : Tally → Option Tally
  | zero => none
  | next t => some t

/-- Previous undoes next. -/
theorem prev_next (t : Tally) : prev (next t) = some t := rfl

/-- Previous of zero is refused. -/
theorem prev_zero_refused : prev zero = none := rfl

/-- No tally has zero as its next. -/
theorem no_predecessor_of_zero : ¬ ∃ t, next t = zero :=
  fun ⟨t, h⟩ => next_ne_zero t h

/-- Count a list by tallies. -/
def card {α : Type} : List α → Tally
  | [] => zero
  | _ :: l => next (card l)

/-- The tally count reads back as the list length. -/
theorem toNat_card {α : Type} : ∀ l : List α, (card l).toNat = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (toNat_card l)

/-- The first apartness has two ends. -/
theorem card_two_ends : card [false, true] = next (next zero) := rfl

/-- Strict order on tallies, read through `toNat`. -/
def before (a b : Tally) : Prop := a.toNat < b.toNat

/-- `before` is irreflexive. -/
theorem before_irrefl : Irrefl before :=
  fun x h => Nat.lt_irrefl x.toNat h

/-- Every tally comes before its next. -/
theorem before_next (t : Tally) : before t (next t) := Nat.lt_succ_self t.toNat

/-- Ordered tallies are distinct. -/
theorem before_ne {a b : Tally} (h : before a b) : a ≠ b :=
  irrefl_witness_ne before_irrefl h

/-- Add: repeat `next`. -/
def add : Tally → Tally → Tally
  | a, zero => a
  | a, next b => next (add a b)

/-- Multiply: repeat `add`. -/
def mul : Tally → Tally → Tally
  | _, zero => zero
  | a, next b => add (mul a b) a

/-- Tally addition reads back as host addition. -/
theorem toNat_add (a : Tally) : ∀ b, (add a b).toNat = a.toNat + b.toNat
  | zero => rfl
  | next b => by
    show (add a b).toNat + 1 = a.toNat + (b.toNat + 1)
    rw [toNat_add a b]
    omega

/-- Tally multiplication reads back as host multiplication. -/
theorem toNat_mul (a : Tally) : ∀ b, (mul a b).toNat = a.toNat * b.toNat
  | zero => rfl
  | next b => by
    show (add (mul a b) a).toNat = a.toNat * (b.toNat + 1)
    rw [toNat_add, toNat_mul a b, Nat.mul_add, Nat.mul_one]

/-- The subtraction obstruction: no tally plus one is zero. -/
theorem subtraction_obstruction : ¬ ∃ x : Tally, add x (next zero) = zero :=
  fun ⟨x, h⟩ => next_ne_zero (add x zero) h

end Tally

end Aleph.Arithmetic

