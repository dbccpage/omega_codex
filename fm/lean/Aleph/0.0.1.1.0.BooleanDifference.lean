import Aleph.«0.0.0.0.1.Relation»

/-!
# First rungs of the ladder over the host `Bool`

This file defines the two-position difference `S2` on the host `Bool`, the
counterpart map `counterpart`, and the classifier `difference`. It then
restates the first rungs of the ladder: apartness, distinctness,
distinguishability, and identity, together with four small side facts about
the two ends, the counterpart, and the empty carrier.

`AuthorityEffect: None.`

Terms: the results hold on these terms — the host is the two-element type
`Bool`; the difference is `S2 x y := x ≠ y`; the counterpart is boolean
negation; the classifier is `fun x y => x != y`. Nothing further is assumed,
and no choice and no classical reasoning are used.

Restates: `AnomalonCosmos/TheAleph/aleph.lean`, section `Ladder`,
lines 477-500.
-/

open Aleph.Relation

namespace Aleph.BooleanDifference

/-- The two-position difference on the host `Bool`: two participants stand
apart when they are not equal. -/
def S2 : Bool → Bool → Prop := fun x y => x ≠ y

/-- The counterpart map sends each participant of the host to the other end. -/
def counterpart : Bool → Bool := fun b => !b

/-- The classifier that reads off whether two participants stand apart. -/
def difference : Bool → Bool → Bool := fun x y => x != y

/-- No participant stands apart from itself. -/
theorem S2_irrefl : Irrefl S2 := fun _ h => h rfl

/-- Standing apart does not depend on the order of the two participants. -/
theorem S2_symm : Symm S2 := fun _ _ h k => h k.symm

/-- The end `false` stands apart from the end `true`. -/
theorem S2_false_true : S2 false true := fun h => Bool.noConfusion h

/-- The end `true` stands apart from the end `false`. -/
theorem S2_true_false : S2 true false := fun h => Bool.noConfusion h

/-- The classifier returns `true` exactly on the pairs that stand apart. -/
theorem difference_correct : ∀ x y : Bool, difference x y = true ↔ S2 x y
  | false, false => ⟨fun h => Bool.noConfusion h, fun h => (h rfl).elim⟩
  | false, true  => ⟨fun _ => S2_false_true, fun _ => rfl⟩
  | true,  false => ⟨fun _ => S2_true_false, fun _ => rfl⟩
  | true,  true  => ⟨fun h => Bool.noConfusion h, fun h => (h rfl).elim⟩

/-- The counterpart of a participant is never that participant. -/
theorem counterpart_ne : ∀ x : Bool, counterpart x ≠ x
  | false => fun h => Bool.noConfusion h
  | true  => fun h => Bool.noConfusion h

/-- Taking the counterpart twice returns the participant started from. -/
theorem counterpart_involution : ∀ x : Bool, counterpart (counterpart x) = x
  | false => rfl
  | true  => rfl

/-- Apartness: the first added structure is one irreflexive witnessed
difference with two ends. -/
theorem rung_apartness : Irrefl S2 ∧ S2 false true :=
  ⟨S2_irrefl, S2_false_true⟩

/-- Distinctness: the witness for apartness forces the two ends to differ. -/
theorem rung_distinctness : false ≠ true :=
  irrefl_witness_ne S2_irrefl S2_false_true

/-- Distinguishability: the classifier reads the apartness exactly. -/
theorem rung_distinguishability (x y : Bool) : difference x y = true ↔ S2 x y :=
  difference_correct x y

/-- Any map sending each participant to an `S2`-apart participant equals
`counterpart` (uniqueness of the counterpart directly from `S2`). -/
theorem counterpart_unique_from_S2 (g : Bool → Bool) (h : ∀ x, S2 x (g x)) :
    ∀ x, g x = counterpart x := by
  intro x
  cases x with
  | false => cases hg : g false with
    | false => exact False.elim (h false hg.symm)
    | true => rfl
  | true => cases hg : g true with
    | true => exact False.elim (h true hg.symm)
    | false => rfl

/-- Identity: `counterpart` fixes no participant, undoes itself, and is the
unique `S2`-derangement (`counterpart_unique_from_S2`). This does not derive
host equality `=` from `S2`; it characterizes `counterpart` on `Bool`. -/
theorem rung_identity :
    (∀ x, counterpart x ≠ x) ∧ (∀ x, counterpart (counterpart x) = x) :=
  ⟨counterpart_ne, counterpart_involution⟩

/-- The classifier returns `false` when both positions hold the same
participant. -/
theorem difference_self : ∀ x : Bool, difference x x = false
  | false => rfl
  | true  => rfl

/-- Any pair that stands apart is one of the two orderings of the two ends. -/
theorem S2_two_ends :
    ∀ x y : Bool, S2 x y → (x = false ∧ y = true) ∨ (x = true ∧ y = false)
  | false, false, h => (h rfl).elim
  | false, true,  _ => Or.inl ⟨rfl, rfl⟩
  | true,  false, _ => Or.inr ⟨rfl, rfl⟩
  | true,  true,  h => (h rfl).elim

/-- Each participant stands apart from its counterpart. -/
theorem counterpart_apart (x : Bool) : S2 (counterpart x) x :=
  counterpart_ne x

/-- On the empty carrier every relation is irreflexive and has no witness, so no
rung of the ladder is reached there. -/
theorem empty_carrier_has_no_rung
    (r : Aleph.EmptyCarrier.Presentation → Aleph.EmptyCarrier.Presentation → Prop) :
    Irrefl r ∧ ¬ ∃ a b, r a b :=
  ⟨empty_irrefl r, Aleph.EmptyCarrier.no_witness r⟩

#print axioms S2_irrefl
#print axioms S2_symm
#print axioms difference_correct
#print axioms counterpart_ne
#print axioms counterpart_involution
#print axioms counterpart_unique_from_S2
#print axioms S2_two_ends
#print axioms empty_carrier_has_no_rung

end Aleph.BooleanDifference
