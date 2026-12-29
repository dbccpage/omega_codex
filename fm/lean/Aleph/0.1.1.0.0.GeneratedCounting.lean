/-!
# Generated counting

This file defines the generated tally `Tally` and addition on it, with no use of `Nat`.
Associativity, cancellation, and multiplication laws live in
`Aleph.«0.1.5.1.0.GeneratedTallyLaws»` (same namespace `Aleph.GeneratedCounting`).

AuthorityEffect: None.

Terms: the addition lemmas hold on `Tally`. No further terms.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
2151-2227 (`SN.SnNat` tally and `tAdd`).
-/

set_option autoImplicit false

namespace Aleph.GeneratedCounting

inductive Tally : Type where
  | empty : Tally
  | extend : Tally → Tally
  deriving DecidableEq, Repr

def tZero : Tally := .empty
def tOne : Tally := .extend .empty

theorem tally_sep (n : Tally) : Tally.extend n ≠ Tally.empty :=
  fun h => Tally.noConfusion h

theorem tally_inj {m n : Tally} (h : Tally.extend m = Tally.extend n) : m = n :=
  Tally.noConfusion h id

def tAdd (a : Tally) : Tally → Tally
  | .empty => a
  | .extend b => .extend (tAdd a b)

theorem tAdd_empty_right (a : Tally) : tAdd a .empty = a := rfl

theorem tAdd_extend_right (a b : Tally) : tAdd a (.extend b) = .extend (tAdd a b) := rfl

theorem tAdd_empty_left (a : Tally) : tAdd .empty a = a := by
  induction a with
  | empty => rfl
  | extend a ih => rw [tAdd_extend_right, ih]

theorem tAdd_extend_left (a b : Tally) : tAdd (.extend a) b = .extend (tAdd a b) := by
  induction b with
  | empty => rfl
  | extend b ih => rw [tAdd_extend_right, ih, tAdd_extend_right]

theorem tAdd_comm (a b : Tally) : tAdd a b = tAdd b a := by
  induction b with
  | empty => exact (tAdd_empty_left a).symm
  | extend b ih => rw [tAdd_extend_right, tAdd_extend_left, ih]

theorem tAdd_one_right (a : Tally) : tAdd a tOne = Tally.extend a := by
  rw [tOne, tAdd_extend_right, tAdd_empty_right]

theorem tAdd_assoc (a b c : Tally) : tAdd (tAdd a b) c = tAdd a (tAdd b c) := by
  induction c with
  | empty => rfl
  | extend c ih => rw [tAdd_extend_right, tAdd_extend_right, tAdd_extend_right, ih]

theorem tAdd_cancel_right {a b c : Tally} (h : tAdd a c = tAdd b c) : a = b := by
  induction c with
  | empty => exact h
  | extend c ih => exact ih (tally_inj h)

theorem tAdd_cancel_left {a b c : Tally} (h : tAdd c a = tAdd c b) : a = b := by
  rw [tAdd_comm c a, tAdd_comm c b] at h
  exact tAdd_cancel_right h

theorem tAdd_eq_empty_iff (a b : Tally) :
    tAdd a b = .empty ↔ a = .empty ∧ b = .empty := by
  constructor
  · intro h
    cases b with
    | empty => exact ⟨h, rfl⟩
    | extend b => exact False.elim (tally_sep (tAdd a b) h)
  · intro ⟨ha, hb⟩
    rw [ha, hb]
    rfl

/-- Intrinsic multiplication on `Tally` (derived from `tAdd`, zero `Nat`). -/
def tMul (a : Tally) : Tally → Tally
  | .empty    => .empty
  | .extend b => tAdd (tMul a b) a

end Aleph.GeneratedCounting

/-! ## Public theorem axiom census -/

#print axioms Aleph.GeneratedCounting.tAdd_assoc
#print axioms Aleph.GeneratedCounting.tAdd_cancel_left
#print axioms Aleph.GeneratedCounting.tAdd_cancel_right
#print axioms Aleph.GeneratedCounting.tAdd_comm
#print axioms Aleph.GeneratedCounting.tAdd_empty_left
#print axioms Aleph.GeneratedCounting.tAdd_empty_right
#print axioms Aleph.GeneratedCounting.tAdd_eq_empty_iff
#print axioms Aleph.GeneratedCounting.tAdd_extend_left
#print axioms Aleph.GeneratedCounting.tAdd_extend_right
#print axioms Aleph.GeneratedCounting.tAdd_one_right
#print axioms Aleph.GeneratedCounting.tally_inj
#print axioms Aleph.GeneratedCounting.tally_sep
