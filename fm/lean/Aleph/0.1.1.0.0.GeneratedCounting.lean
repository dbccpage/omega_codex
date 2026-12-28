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

namespace Aleph.GeneratedCounting

inductive Tally : Type where
  | empty : Tally
  | extend : Tally → Tally
  deriving DecidableEq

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

#print axioms tally_sep
#print axioms tally_inj
#print axioms tAdd_empty_right
#print axioms tAdd_extend_right
#print axioms tAdd_empty_left
#print axioms tAdd_extend_left
#print axioms tAdd_comm
#print axioms tAdd_one_right

end Aleph.GeneratedCounting
