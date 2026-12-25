/-
CarrierBridge.lean  (Paper 008, 0.2.0 development; revised after the PR #19 review)

Mechanized bridge between the deposit's carrier model (`WTFATA.lean`, Paper 008)
and the finite observer model (`ObserverBridge.lean`, Paper 007).

This file IMPORTS both modules and states its theorems about THEIR types:
`WTFATA.CarrierOp`, `WTFATA.LawfulTransport`, `ObserverBridge.KerLE`,
`ObserverBridge.Translates`.  Build (see tools/replay_papers_007_008.py):

  lean -o build/WTFATA.olean         papers/008_.../lean/WTFATA.lean
  lean -o build/ObserverBridge.olean papers/007_.../lean/ObserverBridge.lean
  LEAN_PATH=build lean               papers/008_.../lean/CarrierBridge.lean

2026-12-25 build note (this repository): the `papers/007_...` /
`papers/008_...` paths above are the original deposit's layout and do
not exist here.  In omega_codex the canonical `ObserverBridge` owner
is `fm/lean/Aleph/0.2.3.0.0.ObserverBridge.lean` (namespace
`ObserverBridge`, module `Aleph.«0.2.3.0.0.ObserverBridge»`), so
`import ObserverBridge` resolves only in an assembled closure that
also builds that file as module `ObserverBridge`, together with its
import closure (Aleph Refinement/Observation/Obstruction spine and
`ReportFiberDescent`).  Verified in exactly that assembled form under
Lean v4.35.0 at main 60b87d57: exit 0, axiom footprints identical to
receipts/carrier_bridge_axioms.txt.  See
receipts/verification_2026-12-25.json.  The exact-tree fm/lean lake
build of the Aleph owner is a separate receipt and is not claimed
here.

Sections
  1. Adapter: a WTFATA lawful transport is an ObserverBridge translation of
     the interpretation maps, hence forces kernel inclusion.
  2. Interpretation transport iff kernel inclusion (classical in general,
     computed from an admitted enumeration), for carriers over any
     inscription type (`CarrierOn`), with `CarrierOp` as the `Unit` case.
  3. Acceptance is independent of interpretation: the deposit's own
     `KHAccept`/`KAReject` admit an interpretation translation yet no lawful
     transport (`WTFATA.no_transport_accept_reject`).
  4. Negative fixture from the review: kernel inclusion + image-level
     homomorphism + image-level acceptance do NOT yield a lawful transport,
     because `preserves_accept`/`preserves_op` quantify over ALL semantic
     elements, not only the image.  (Refutes the criterion proposed in
     Paper 007 §IX.7 as first written.)
  5. Sender-side undecidability: alias of Paper 007 candidate 5.  It is an
     input-insufficiency theorem (no function of the sender's map alone),
     NOT a computability statement and NOT a protocol ordering.
  6. Erratum for the deposit's Def. 9.4 / Thm 9.5: a terminalizer whose
     definition carries the "all evidence fields present" clause, and the
     theorem that a raw inscription alone never terminalizes to Contact.
-/
import WTFATA
import ObserverBridge

set_option autoImplicit false

namespace CarrierBridge

open ObserverBridge (KerLE Translates)

/-! ## 1. Adapter from the deposit's types to Paper 007's -/

/-- A lawful transport's `map` is a translation of the interpretation maps. -/
theorem translates_of_lawful (KH KA : WTFATA.CarrierOp)
    (T : WTFATA.LawfulTransport KH KA) : Translates KH.interp KA.interp :=
  ⟨T.map, T.preserves_interp⟩

/-- Hence a lawful transport forces kernel inclusion of the interpretations. -/
theorem kerLE_of_lawful (KH KA : WTFATA.CarrierOp)
    (T : WTFATA.LawfulTransport KH KA) : KerLE KH.interp KA.interp :=
  ObserverBridge.kerLE_of_translates (translates_of_lawful KH KA T)

/-- A communication event (Paper 008 §12, `WTFATA.CommEvent`) also forces it. -/
theorem kerLE_of_commEvent (e : WTFATA.Inscription) (KH KA : WTFATA.CarrierOp)
    (c : WTFATA.CommEvent e KH KA) : KerLE KH.interp KA.interp :=
  kerLE_of_lawful KH KA c.transport

/-! ## 2. Carriers over an arbitrary inscription type

`WTFATA.CarrierOp` fixes `Inscription = Unit`.  `CarrierOn Insc` is the same
record with the inscription type as a parameter; `ofCarrierOp` and
`toCarrierOp` show the deposit's record is exactly the `Unit` instance. -/

structure CarrierOn (Insc : Type) where
  Sem    : Type
  interp : Insc → Sem
  op     : Sem → Sem → Sem
  accept : Sem → Prop

def ofCarrierOp (K : WTFATA.CarrierOp) : CarrierOn Unit := ⟨K.Sem, K.interp, K.op, K.accept⟩
def toCarrierOp (K : CarrierOn Unit) : WTFATA.CarrierOp := ⟨K.Sem, K.interp, K.op, K.accept⟩

theorem to_of_carrierOp (K : WTFATA.CarrierOp) : toCarrierOp (ofCarrierOp K) = K := rfl
theorem of_to_carrierOp (K : CarrierOn Unit) : ofCarrierOp (toCarrierOp K) = K := rfl

/-- `WTFATA.LawfulTransport` with the inscription type as a parameter. -/
structure LawfulOn {Insc : Type} (KH KA : CarrierOn Insc) where
  map              : KH.Sem → KA.Sem
  preserves_interp : ∀ e, map (KH.interp e) = KA.interp e
  preserves_op     : ∀ x y, map (KH.op x y) = KA.op (map x) (map y)
  preserves_accept : ∀ x, KH.accept x → KA.accept (map x)

def lawfulOn_of_wtfata {KH KA : WTFATA.CarrierOp} (T : WTFATA.LawfulTransport KH KA) :
    LawfulOn (ofCarrierOp KH) (ofCarrierOp KA) :=
  ⟨T.map, T.preserves_interp, T.preserves_op, T.preserves_accept⟩

def wtfata_of_lawfulOn {KH KA : WTFATA.CarrierOp}
    (T : LawfulOn (ofCarrierOp KH) (ofCarrierOp KA)) : WTFATA.LawfulTransport KH KA :=
  ⟨T.map, T.preserves_interp, T.preserves_op, T.preserves_accept⟩

/-- The interpretation component of lawfulness, alone. -/
def InterpTransport {Insc : Type} (KH KA : CarrierOn Insc) : Prop :=
  Translates KH.interp KA.interp

theorem kerLE_of_interpTransport {Insc : Type} (KH KA : CarrierOn Insc)
    (h : InterpTransport KH KA) : KerLE KH.interp KA.interp :=
  ObserverBridge.kerLE_of_translates h

theorem interpTransport_of_kerLE {Insc : Type} (KH KA : CarrierOn Insc) [Inhabited KA.Sem]
    (h : KerLE KH.interp KA.interp) : InterpTransport KH KA :=
  ObserverBridge.translates_of_kerLE_classical h

/-- Interpretation transport exists iff kernel inclusion (classical). -/
theorem interpTransport_iff_kerLE {Insc : Type} (KH KA : CarrierOn Insc) [Inhabited KA.Sem] :
    InterpTransport KH KA ↔ KerLE KH.interp KA.interp :=
  ⟨kerLE_of_interpTransport KH KA, interpTransport_of_kerLE KH KA⟩

/-- Constructive sufficiency: with an admitted enumeration `l` of the
inscriptions and decidable equality on the sender's semantic domain, the
translation is `ObserverBridge.listTranslate`; no choice principle. -/
theorem interpTransport_computed {Insc : Type} (KH KA : CarrierOn Insc)
    [DecidableEq KH.Sem] [Inhabited KA.Sem] (l : List Insc) (hl : ∀ e, e ∈ l)
    (h : KerLE KH.interp KA.interp) :
    ∀ e, ObserverBridge.listTranslate l KH.interp KA.interp (KH.interp e) = KA.interp e :=
  fun e => ObserverBridge.listTranslate_spec l KH.interp KA.interp h e (hl e)

/-! ## 3. Acceptance is independent of interpretation (deposit fixtures) -/

theorem accept_reject_translates :
    Translates WTFATA.KHAccept.interp WTFATA.KAReject.interp :=
  ⟨id, fun _ => rfl⟩

theorem accept_reject_same_kernel :
    KerLE WTFATA.KHAccept.interp WTFATA.KAReject.interp :=
  fun _ _ _ => rfl

/-- Same interpretation kernel, interpretation translation exists, and the
deposit's Theorem 4 says no lawful transport exists. -/
theorem acceptance_blocks_despite_interp_transport :
    Translates WTFATA.KHAccept.interp WTFATA.KAReject.interp ∧
    (WTFATA.LawfulTransport WTFATA.KHAccept WTFATA.KAReject → False) :=
  ⟨accept_reject_translates, WTFATA.no_transport_accept_reject⟩

/-! ## 4. Review fixture: image-level conditions are insufficient

Paper 007 §IX.7 (draft 0.2) proposed: lawful transport iff kernel inclusion,
plus homomorphism and acceptance monotonicity "on the image".  The reviewer's
counterexample: sender `Sem = Bool`, interpretation constantly `false`,
accepts only `true` (off the image); receiver `Sem = Unit`, accepts nothing.
All image-level conditions hold; `preserves_accept` must hold at `true`. -/

def ImageAccept (KH KA : WTFATA.CarrierOp) : Prop :=
  ∀ e, KH.accept (KH.interp e) → KA.accept (KA.interp e)

def ImageOp (KH KA : WTFATA.CarrierOp) : Prop :=
  ∀ e e' e'', KH.op (KH.interp e) (KH.interp e') = KH.interp e'' →
    KA.op (KA.interp e) (KA.interp e') = KA.interp e''

def KHOffImage : WTFATA.CarrierOp where
  Sem    := Bool
  interp := fun _ => false
  op     := fun _ _ => false
  accept := fun x => x = true

def KANone : WTFATA.CarrierOp where
  Sem    := Unit
  interp := fun _ => ()
  op     := fun _ _ => ()
  accept := fun _ => False

theorem offImage_kerLE : KerLE KHOffImage.interp KANone.interp := fun _ _ _ => rfl
theorem offImage_imageOp : ImageOp KHOffImage KANone := fun _ _ _ _ => rfl
theorem offImage_imageAccept : ImageAccept KHOffImage KANone :=
  fun _ h => Bool.noConfusion h
theorem offImage_no_lawful : WTFATA.LawfulTransport KHOffImage KANone → False :=
  fun T => T.preserves_accept true rfl

/-- **The proposed image-level criterion is false.** -/
theorem image_conditions_insufficient :
    KerLE KHOffImage.interp KANone.interp ∧ ImageOp KHOffImage KANone ∧
    ImageAccept KHOffImage KANone ∧ (WTFATA.LawfulTransport KHOffImage KANone → False) :=
  ⟨offImage_kerLE, offImage_imageOp, offImage_imageAccept, offImage_no_lawful⟩

/-! ## 5. Sender-side input insufficiency (alias of Paper 007 candidate 5)

No function of the sender's interpretation map alone decides kernel inclusion
with an unknown receiver.  This is a statement about what information suffices,
not about computability, and it says nothing about full lawfulness or about
the temporal order of a protocol. -/

theorem kerLE_not_decidable_from_sender :
    ¬ ∃ d : (Fin 3 → Bool) → Bool,
        ∀ QH QA : Fin 3 → Bool, d QH = true ↔ KerLE QH QA :=
  ObserverBridge.kerLE_not_decidable_from_A_alone

/-! ## 6. Erratum: terminalizer with the completeness clause in the definition -/

inductive Terminal
  | contact | noise | ambiguous | gaugeMismatch
  | transportFailed | replayFailed | oracleNeeded | refused
  deriving DecidableEq

/-- Evidence tuple of Def. 9.4; a missing field is `none`. -/
structure Evidence (C G T R : Type) where
  carrier   : Option C
  gauge     : Option G
  transport : Option T
  replay    : Option R

/-- Def. 9.4′ (erratum): the clause that Thm 9.5 needs is part of the record. -/
structure Terminalizer (C G T R : Type) where
  decide : Evidence C G T R → Terminal
  contact_needs_all : ∀ E, decide E = Terminal.contact →
    E.carrier.isSome ∧ E.gauge.isSome ∧ E.transport.isSome ∧ E.replay.isSome

/-- Thm 9.5, now a theorem of the corrected definition. -/
theorem missing_field_not_contact {C G T R : Type} (τ : Terminalizer C G T R)
    (E : Evidence C G T R)
    (h : E.carrier = none ∨ E.gauge = none ∨ E.transport = none ∨ E.replay = none) :
    τ.decide E ≠ Terminal.contact := by
  intro hc
  have hall := τ.contact_needs_all E hc
  rcases h with h | h | h | h <;> simp [h] at hall

/-- A raw inscription supplies carrier evidence at most; it never terminalizes to Contact. -/
def rawInscription {C G T R : Type} (e : C) : Evidence C G T R := ⟨some e, none, none, none⟩

theorem raw_inscription_not_contact {C G T R : Type} (τ : Terminalizer C G T R) (e : C) :
    τ.decide (rawInscription e) ≠ Terminal.contact :=
  missing_field_not_contact τ _ (Or.inr (Or.inl rfl))

end CarrierBridge

#print axioms CarrierBridge.kerLE_of_lawful
#print axioms CarrierBridge.kerLE_of_commEvent
#print axioms CarrierBridge.interpTransport_iff_kerLE
#print axioms CarrierBridge.interpTransport_computed
#print axioms CarrierBridge.acceptance_blocks_despite_interp_transport
#print axioms CarrierBridge.image_conditions_insufficient
#print axioms CarrierBridge.kerLE_not_decidable_from_sender
#print axioms CarrierBridge.missing_field_not_contact
#print axioms CarrierBridge.raw_inscription_not_contact
