import Aleph.«0.0.1.0.0.PointedRelations»

/-!
# Issue 1 — a two-end floor is not Nat-indexed

AuthorityEffect: None.

This file starts from the pointed two-end presentation.
The first file gives the mark frame `<>` as the bytes `[0x3C, 0x3E]`,
a receipt for those bytes, a two-end floor, and pointed initiality of `d2`.

`OnL2`, `ISP`, and `HilbertSpaceForm` are hosted here only as structures
that each require an injective `Nat → X`, plus an inner product, completeness,
a bounded-operator predicate, and a closed-subspace predicate. These fields
carry no analytic laws. The obstruction uses only the injection requirement.
A two-end floor has two points,
so that injection is absent and none of the three hosts is inhabited.

Terms: `markBytes`, `Receipt`, `receive`, `Ends`, `TwoPointCarrier`,
`floor_has_two_ends`, `unit_no_ends`, `d2`, `Initial`, `receive_exact`,
`NatIndexed`, `ends_not_nat_indexed`, `OnL2Host`, `NotISPHost`,
`HilbertSpaceFormHost`, `pregen_carrier`,
`pregen_blocks_onL2_notISP_hilbertSpaceForm`.
-/

set_option autoImplicit false

namespace Aleph.TwoPointIndexObstruction

open Aleph.PointedRelations

/-- The carrier the first file gives: a two-point floor, no floor on `Unit`,
initial `d2`, and a receipt only for the bytes of `<>`. -/
theorem pregen_carrier :
    (∀ {X : Type} (_e : Ends X), TwoPointCarrier X) ∧
    ¬ Nonempty (Ends Unit) ∧
    Initial d2 ∧
    (∀ frame : List UInt8, receive frame = some Receipt.mark ↔ frame = markBytes) ∧
    markBytes = [0x3C, 0x3E] :=
  ⟨floor_has_two_ends, unit_no_ends, d2_initial, receive_exact, rfl⟩

#print axioms pregen_carrier

/-- An injective map from `Nat` into `X`. -/
def NatIndexed (X : Type) : Prop :=
  ∃ f : Nat → X, Function.Injective f

/-- A two-end floor has two points, so it admits no injection from `Nat`. -/
theorem ends_not_nat_indexed {X : Type} (e : Ends X) : ¬ NatIndexed X := by
  intro ⟨f, inj⟩
  obtain ⟨_a, _b, _hab, cover⟩ := floor_has_two_ends e
  have n01 : f 0 ≠ f 1 := fun h => absurd (inj h) (by decide : (0 : Nat) ≠ 1)
  have n02 : f 0 ≠ f 2 := fun h => absurd (inj h) (by decide : (0 : Nat) ≠ 2)
  have n12 : f 1 ≠ f 2 := fun h => absurd (inj h) (by decide : (1 : Nat) ≠ 2)
  cases cover (f 0) with
  | inl h0 =>
    cases cover (f 1) with
    | inl h1 => exact n01 (h0.trans h1.symm)
    | inr h1 =>
      cases cover (f 2) with
      | inl h2 => exact n02 (h0.trans h2.symm)
      | inr h2 => exact n12 (h1.trans h2.symm)
  | inr h0 =>
    cases cover (f 1) with
    | inr h1 => exact n01 (h0.trans h1.symm)
    | inl h1 =>
      cases cover (f 2) with
      | inl h2 => exact n12 (h1.trans h2.symm)
      | inr h2 => exact n02 (h0.trans h2.symm)

/-- The three readings of the supplied host data. -/
inductive HostRole where
  | onL2
  | notISP
  | hilbertSpaceForm

/-- Each role requires an injective indexing and the same supplied analytic fields. -/
structure IndexedHost (role : HostRole) (X : Type) where
  coords : Nat → X
  inj : Function.Injective coords
  innerProduct : X → X → Prop
  completeness : Prop
  boundedOperator : (X → X) → Prop
  closedSubspace : (X → Prop) → Prop

abbrev OnL2Host := IndexedHost .onL2
abbrev NotISPHost := IndexedHost .notISP
abbrev HilbertSpaceFormHost := IndexedHost .hilbertSpaceForm

theorem ends_no_indexed_host {X : Type} (e : Ends X) (role : HostRole) :
    ¬ Nonempty (IndexedHost role X) :=
  fun ⟨h⟩ => ends_not_nat_indexed e ⟨h.coords, h.inj⟩

/-- A two-end floor blocks `OnL2`, `not ISP`, and `HilbertSpaceForm`:
each host requires an injection from `Nat`, and `ends_not_nat_indexed` refuses it. -/
theorem pregen_blocks_onL2_notISP_hilbertSpaceForm {X : Type} (e : Ends X) :
    ¬ Nonempty (OnL2Host X) ∧
    ¬ Nonempty (NotISPHost X) ∧
    ¬ Nonempty (HilbertSpaceFormHost X) :=
  ⟨ends_no_indexed_host e .onL2, ends_no_indexed_host e .notISP,
    ends_no_indexed_host e .hilbertSpaceForm⟩

#print axioms ends_not_nat_indexed
#print axioms ends_no_indexed_host
#print axioms pregen_blocks_onL2_notISP_hilbertSpaceForm

end Aleph.TwoPointIndexObstruction

/-! ## Public theorem axiom census -/

#print axioms Aleph.TwoPointIndexObstruction.ends_not_nat_indexed
