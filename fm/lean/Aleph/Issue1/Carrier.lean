import Aleph.ANA000.«000.PreGen»

/-!
# Issue 1 — first step from the mark frame

AuthorityEffect: None.

This file starts from `000.PreGen` and stops there.
The first file gives the mark frame `<>` as the bytes `[0x3C, 0x3E]`,
a receipt for those bytes, a two-end floor, and pointed initiality of `d2`.

`OnL2`, `ISP`, and `HilbertSpaceForm` are not stated here.
A later file can take up ℓ², a bounded operator, and closed subspaces.

Terms: `markBytes`, `Receipt`, `receive`, `Ends`, `TwoPointCarrier`,
`floor_has_two_ends`, `unit_no_ends`, `d2`, `Initial`, `receive_exact`.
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

end Aleph.Issue1
