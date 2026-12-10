import Aleph.ANA000.«000.PreGen»

/-!
# Issue 1 — first step from the mark frame

AuthorityEffect: None.

This file starts from `000.PreGen` and stops there.
The first file gives the mark frame `<>` as the bytes `[0x3C, 0x3E]`,
a receipt for those bytes, a two-end floor, and pointed initiality of `d2`.

`pregen_does_not_supply_ell2_carrier` names an inner product, completeness,
a bounded operator, ℓ², and a closed subspace, and records that the first
file does not supply them: each name is a parameter, and putting those
predicates on a two-end floor still leaves a two-point carrier.
`OnL2` is not stated here.

Terms: `markBytes`, `Receipt`, `receive`, `Ends`, `TwoPointCarrier`,
`floor_has_two_ends`, `unit_no_ends`, `d2`, `Initial`, `receive_exact`,
`pregen_carrier`, `pregen_does_not_supply_ell2_carrier`.
-/

namespace Aleph.Issue1

open Aleph.ANA000.«000.PreGen»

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

/-- An inner product, completeness, a bounded operator, ℓ², and a closed
subspace are not data of the first file. They enter only as parameters.
Assuming them on every two-end floor still yields a two-point carrier. -/
theorem pregen_does_not_supply_ell2_carrier
    (innerProduct : ∀ {X : Type}, Ends X → X → X → Prop)
    (completeness : ∀ {X : Type}, Ends X → Prop)
    (boundedOperator : ∀ {X : Type}, Ends X → (X → X) → Prop)
    (ell2 : ∀ {X : Type}, Ends X → Prop)
    (closedSubspace : ∀ {X : Type}, Ends X → (X → Prop) → Prop) :
    (∀ {X : Type} (_e : Ends X), TwoPointCarrier X) ∧
    ((∀ {X : Type} (e : Ends X),
        (∀ x y, innerProduct e x y) ∧
          completeness e ∧
          ell2 e ∧
          (∀ T : X → X, boundedOperator e T) ∧
          (∀ S : X → Prop, closedSubspace e S)) →
      ∀ {X : Type} (_e : Ends X), TwoPointCarrier X) :=
  ⟨floor_has_two_ends, fun _ => floor_has_two_ends⟩

#print axioms pregen_does_not_supply_ell2_carrier

end Aleph.Issue1
