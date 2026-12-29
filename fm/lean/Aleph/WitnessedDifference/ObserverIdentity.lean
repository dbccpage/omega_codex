import WitnessedDifference.PresentationIdentity

/-!
# ObserverIdentity: the Lean residue of the retired Cubical Agda modules

This module is the Lean successor, for the residue only, of the retired
`fm/agda/ObserverIdentity.agda` and `fm/agda/XorPresentation.agda`
(OWE-350; retired 2026-12-25, reconstruction ledger:
`dag/derivations/owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md`).

Almost everything in the Agda modules already has a Lean owner and is *not*
restated here: `DiffObs`/`Bij`/`PresIso` and their groupoid laws live in
`WitnessedDifference.FamilyClosureNaturality` (DER-130) and
`WitnessedDifference.PresentationIdentity` (DER-700/701); the untruncated
univalence statement, with witnessed paths `WPath A B := PresIso A.obs B.obs`
in place of the cubical path type, is `wpathUnivalenceBij` in
`WitnessedDifference.WitnessedUnivalencePrice` (DER-14302), which also proves
that the host-`Eq` form of the Agda equivalence is *refutable* in Lean
(`not_global_hostEqUnivalence`): the cubical `(P ≡ Q) ≃ PresIso P Q` itself
has no Lean `Eq` counterpart, and that gap is the priced content of OWE-350,
not a defect this module repairs.

Two Agda declarations had no Lean counterpart statement:

1. `fixed : (u ≡ v) ≃ Keeps u v ids` — identity of two observers on the same
   sorts is the same as preservation data at the identity maps. Section 1
   states and proves the Lean form, with `Eq` in place of the cubical path
   type and pointwise `delta`/`Zero` agreement in place of `Keeps`.
2. `XorPresentation.xor-preserved` — negating both inputs of `xor` leaves the
   readout unchanged. In Lean this fact was only present as the
   `delta_transport` field of `PresentationIdentity.negIso`; Section 2 states
   it standalone, together with the carrier action that the cubical
   `flip-path-transports-false` expresses by transport along `ua`.

Terms used: `S0_lean_core_host` (Lean core only; `funext`/`propext`, i.e.
`Quot.sound`/`propext`, as in DER-700).
-/

set_option autoImplicit false

namespace WitnessedDifference.ObserverIdentity

open WitnessedDifference.FamilyClosureNaturality (DiffObs Bij PresIso)
open WitnessedDifference.PresentationIdentity (xorObs negIso)

/-! ## 1. Identity of observers on fixed sorts (the Agda `fixed`) -/

/-- Preservation data at the identity maps between two observers on the same
carrier and readout types: the Lean form of the Agda `Keeps u v ids`. The
readout bijection is the identity, so `delta` must agree on the nose and the
zero predicates must agree pointwise. -/
def KeepsId {X R : Type} (P Q : DiffObs X R) : Prop :=
  (∀ a b : X, P.delta a b = Q.delta a b) ∧ (∀ r : R, P.Zero r ↔ Q.Zero r)

/-- An equality of observers yields identity-map preservation data. -/
theorem keepsId_of_eq {X R : Type} {P Q : DiffObs X R} (h : P = Q) : KeepsId P Q :=
  ⟨fun a b => by rw [h], fun r => by rw [h]⟩

/-- Identity-map preservation data yields an equality of observers: the two
data fields agree by `funext`/`propext`, and the three law fields are
propositions, so proof irrelevance closes the record equality. -/
theorem eq_of_keepsId {X R : Type} {P Q : DiffObs X R} (h : KeepsId P Q) : P = Q := by
  obtain ⟨hd, hz⟩ := h
  cases P with
  | mk d1 z1 _ _ _ =>
    cases Q with
    | mk d2 z2 _ _ _ =>
      have hdelta : d1 = d2 := funext fun a => funext (hd a)
      have hzero : z1 = z2 := funext fun r => propext (hz r)
      subst hdelta
      subst hzero
      rfl

/-- The Lean form of the Agda `fixed`: identity of observers on the same
sorts is exactly identity-map preservation. -/
theorem eq_iff_keepsId {X R : Type} (P Q : DiffObs X R) :
    (P = Q) ↔ KeepsId P Q :=
  ⟨keepsId_of_eq, eq_of_keepsId⟩

/-- The same equivalence as explicit two-sided data, in the estate's `Bij`
idiom (the Agda statement is an equivalence `≃`; `Bij` is its explicit form,
as in `wpathUnivalenceBij`). Both sides are propositions, so they are
lifted with `PLift`, exactly as `WitnessedIdentityGroupoid.wpath2EquivEq`
lifts `K = L`; the two round trips then close by proof irrelevance inside
the lift. -/
def fixedBij {X R : Type} (P Q : DiffObs X R) :
    Bij (PLift (P = Q)) (PLift (KeepsId P Q)) where
  fwd := fun h => PLift.up (keepsId_of_eq h.down)
  bwd := fun j => PLift.up (eq_of_keepsId j.down)
  fwd_bwd := fun ⟨_j⟩ => congrArg PLift.up (Subsingleton.elim _ _)
  bwd_fwd := fun ⟨_i⟩ => congrArg PLift.up (Subsingleton.elim _ _)

/-! ## 2. The XOR fixture (the Agda `XorPresentation`) -/

/-- Negating both inputs of `xor` leaves the readout unchanged: the Agda
`xor-preserved`, stated standalone. It is the `delta_transport` field of
`negIso`, whose readout bijection is the identity. -/
theorem xor_preserved (a b : Bool) : xor a b = xor (!a) (!b) :=
  WitnessedDifference.PresentationIdentity.negIso.delta_transport a b

/-- The carrier action of the flip: the negation automorphism sends `false`
to `true`. This is the Lean-provable content of the cubical
`flip-path-transports-false` (transport of `false` along the `ua notEquiv`
path is `true`); in Lean the action is carried by the witnessed path
`negIso` itself, not by transport along an equality, and
`WitnessedUnivalencePrice.not_hostEqUnivalentAt_xorPres` records that no
host equality carries it. -/
theorem negIso_car_false : negIso.car.fwd false = true := rfl

/-- The two witnessed self-identifications of the XOR observer are distinct
as records: the Lean form of the Agda `xorLoopsDistinct` and
`flip-path-distinct`, at the level of `PresIso` records (the level Lean's
witnessed paths live at), restated from `PresentationIdentity.negIso_ne_refl`
so the fixture's full content is named in one place. -/
theorem xorFlip_ne_refl : negIso ≠ PresIso.refl xorObs :=
  WitnessedDifference.PresentationIdentity.negIso_ne_refl

end WitnessedDifference.ObserverIdentity
