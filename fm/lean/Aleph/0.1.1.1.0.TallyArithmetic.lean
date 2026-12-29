import Aleph.«0.1.1.0.0.GeneratedCounting»
import Aleph.«0.0.0.0.2.Relation»

/-!
# Aleph.«0.1.1.1.0.TallyArithmetic» — zero, next, previous, count, order, add, multiply

AuthorityEffect: None.

Tallies of marks: `zero` and `next`. Previous carries a typed refusal at zero.
Counting a list, a strict order, addition and multiplication follow, each read
back into host `Nat` through `toNat`. An explicit isomorphism crosswalk links
`Aleph.Arithmetic.Tally` to `Aleph.GeneratedCounting.Tally`. The subtraction
obstruction closes the file; `Aleph.«0.1.1.2.0.SignedDifference»` removes it.

Terms: Lean core `Nat`, `List`, and `Option` for host arithmetic after the
`toNat` crosswalk (no `omega` required). These are host specifications adjacent
to the learner, not structures it synthesizes.

Source: §3 `Tally` of `AnomalonCosmos/TheAleph/aleph.lean` (`aleph:sec_3`).
-/

open Aleph.Relation

set_option autoImplicit false

namespace Aleph.GeneratedCounting.Tally

/-- Read the generated tally as a host natural number. -/
def toNat : Aleph.GeneratedCounting.Tally → Nat
  | .empty => 0
  | .extend t => t.toNat + 1

end Aleph.GeneratedCounting.Tally

namespace Aleph.Arithmetic

/-- The generated tally, with zero/next names for the host readout. -/
abbrev Tally := Aleph.GeneratedCounting.Tally

namespace Tally

@[match_pattern] abbrev zero : Tally := Aleph.GeneratedCounting.Tally.empty
@[match_pattern] abbrev next := Aleph.GeneratedCounting.Tally.extend

abbrev toNat (t : Tally) : Nat := Aleph.GeneratedCounting.Tally.toNat t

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
theorem next_ne_zero (t : Tally) : next t ≠ zero :=
  Aleph.GeneratedCounting.tally_sep t

/-- `next` is injective. -/
theorem next_inj {s t : Tally} (h : next s = next t) : s = t :=
  Aleph.GeneratedCounting.tally_inj h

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

/-- Addition of generated tallies. -/
abbrev add := Aleph.GeneratedCounting.tAdd

/-- Multiplication of generated tallies. -/
abbrev mul := Aleph.GeneratedCounting.tMul

/-- Tally addition reads back as host addition (no `omega`). -/
theorem toNat_add (a : Tally) : ∀ b, (add a b).toNat = a.toNat + b.toNat
  | zero => rfl
  | next b => by
    show (add a b).toNat + 1 = a.toNat + (b.toNat + 1)
    rw [toNat_add a b, Nat.add_assoc]

/-- Tally multiplication reads back as host multiplication. -/
theorem toNat_mul (a : Tally) : ∀ b, (mul a b).toNat = a.toNat * b.toNat
  | zero => rfl
  | next b => by
    show (add (mul a b) a).toNat = a.toNat * (b.toNat + 1)
    have ih := toNat_mul a b
    calc
      (add (mul a b) a).toNat = (mul a b).toNat + a.toNat := toNat_add _ _
      _ = a.toNat * b.toNat + a.toNat := congrArg (· + a.toNat) ih
      _ = a.toNat * (b.toNat + 1) := by rw [Nat.mul_add, Nat.mul_one]

/-- The subtraction obstruction: no tally plus one is zero. -/
theorem subtraction_obstruction : ¬ ∃ x : Tally, add x (next zero) = zero :=
  fun ⟨x, h⟩ => next_ne_zero (add x zero) h

/-- Explicit crosswalk to `Aleph.GeneratedCounting.Tally`. -/
def toGenerated : Tally → Aleph.GeneratedCounting.Tally
  | zero => .empty
  | next t => .extend (toGenerated t)

/-- Explicit crosswalk from `Aleph.GeneratedCounting.Tally`. -/
def ofGenerated : Aleph.GeneratedCounting.Tally → Tally
  | .empty => zero
  | .extend t => next (ofGenerated t)

theorem ofGenerated_toGenerated : ∀ t, ofGenerated (toGenerated t) = t
  | zero => rfl
  | next t => congrArg next (ofGenerated_toGenerated t)

theorem toGenerated_ofGenerated : ∀ t, toGenerated (ofGenerated t) = t
  | .empty => rfl
  | .extend t => congrArg Aleph.GeneratedCounting.Tally.extend (toGenerated_ofGenerated t)

theorem toGenerated_add (a : Tally) : ∀ b,
    toGenerated (add a b) = Aleph.GeneratedCounting.tAdd (toGenerated a) (toGenerated b)
  | zero => rfl
  | next b => congrArg Aleph.GeneratedCounting.Tally.extend (toGenerated_add a b)

#print axioms toNat_ofNat
#print axioms ofNat_toNat
#print axioms next_ne_zero
#print axioms next_inj
#print axioms toNat_card
#print axioms before_irrefl
#print axioms before_ne
#print axioms toNat_add
#print axioms toNat_mul
#print axioms subtraction_obstruction
#print axioms ofGenerated_toGenerated
#print axioms toGenerated_ofGenerated
#print axioms toGenerated_add

end Tally

end Aleph.Arithmetic

/-! ## Public theorem axiom census -/

#print axioms Aleph.Arithmetic.Tally.before_irrefl
#print axioms Aleph.Arithmetic.Tally.before_ne
#print axioms Aleph.Arithmetic.Tally.before_next
#print axioms Aleph.Arithmetic.Tally.card_two_ends
#print axioms Aleph.Arithmetic.Tally.next_inj
#print axioms Aleph.Arithmetic.Tally.next_ne_zero
#print axioms Aleph.Arithmetic.Tally.no_predecessor_of_zero
#print axioms Aleph.Arithmetic.Tally.ofNat_toNat
#print axioms Aleph.Arithmetic.Tally.prev_next
#print axioms Aleph.Arithmetic.Tally.prev_zero_refused
#print axioms Aleph.Arithmetic.Tally.subtraction_obstruction
#print axioms Aleph.Arithmetic.Tally.toNat_add
#print axioms Aleph.Arithmetic.Tally.toNat_card
#print axioms Aleph.Arithmetic.Tally.toNat_mul
#print axioms Aleph.Arithmetic.Tally.toNat_ofNat
