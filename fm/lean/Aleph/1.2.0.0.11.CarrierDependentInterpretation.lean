/-!
# Aleph.«1.2.0.0.11.CarrierDependentInterpretation»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/CarrierDependentInterpretation.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.11.CarrierDependentInterpretation` is a filing address.
-/

/-
Carrier-dependent interpretation of inscriptions
Historical source: WTFATA Lean kernel (v001)
Module: OmegaCore.WTFATA

Proves the toy-model version of the Carrier-Selection Lemma
(Lemma 2.2 / Lemma 4.1 in wtfata_v002.md):

  There is no function f : Inscription → Meaning that agrees with every
  carrier interpretation, because two admissible carriers can interpret the
  same inscription differently.

This supports the narrowest defensible claim of the WTFATA paper:

  inscription alone ≠ meaning

Authority levels (from wtfata_v002.md §0):
  A0 = Definition (stipulative)
  A1 = Theorem-in-model (mechanizable)
  A2 = Structural / typing claim

Scope:
  Does NOT prove alien communication is impossible.
  Does NOT prove the STFT equation is wrong.
  Proves only: no canonical carrier-independent interpretation exists.

Next step: OmegaCore.LawfulTransport
  Add CarrierOp (carrier with operations) and LawfulTransport structure.
  Show no CommEvent is derivable from inscription alone when carriers
  have incompatible operations.
-/

namespace WTFATA

-- ─────────────────────────────────────────────────────────────────
-- Part I: Toy model
-- ─────────────────────────────────────────────────────────────────

/-- A raw inscription is a finite mark with no semantic structure.
    Toy model: Unit (exactly one mark). (A0) -/
abbrev Inscription := Unit

/-- A toy semantic domain with two distinguishable meanings.
    Toy model: Bool. (A0) -/
abbrev Meaning := Bool

/-- A carrier supplies an interpretation of inscriptions into meanings. (A0) -/
structure Carrier where
  interp : Inscription → Meaning

/-- Admissible carrier KFalse: interprets the sole mark as `false`. -/
def KFalse : Carrier where
  interp := fun _ => false

/-- Admissible carrier KTrue: interprets the same mark as `true`. -/
def KTrue : Carrier where
  interp := fun _ => true


-- ─────────────────────────────────────────────────────────────────
-- Theorem 1: No carrier-independent interpretation function (A1)
-- ─────────────────────────────────────────────────────────────────

/--
**Lemma 2.2 / Lemma 4.1** (Carrier-Selection Lemma, toy model).

There is no carrier-independent interpretation function `f` that agrees
with every carrier's interpretation.

Proof: `KFalse` and `KTrue` are both admissible. Any `f` agreeing with
both would need `f () = false` and `f () = true` — contradiction.
-/
theorem no_carrier_independent_interpretation :
    ¬ ∃ f : Inscription → Meaning,
        ∀ K : Carrier, ∀ e : Inscription, f e = K.interp e := by
  intro ⟨f, hf⟩
  have h_false : f () = false := hf KFalse ()
  have h_true  : f () = true  := hf KTrue ()
  rw [h_false] at h_true
  exact Bool.noConfusion h_true


-- ─────────────────────────────────────────────────────────────────
-- Theorem 2: Carrier-selection rule suffices (A2)
-- ─────────────────────────────────────────────────────────────────

/--
If a carrier-selection rule is supplied, interpretation is well-defined.

The selector is the added structure — it is not derivable from the
inscription alone (Theorem 1 shows this).
-/
theorem carrier_selection_suffices
    (select : Inscription → Carrier) :
    ∃ f : Inscription → Meaning,
      ∀ e : Inscription, f e = (select e).interp e :=
  ⟨fun e => (select e).interp e, fun _ => rfl⟩


-- ─────────────────────────────────────────────────────────────────
-- Theorem 3: A given carrier suffices (A2)
-- ─────────────────────────────────────────────────────────────────

/--
If a carrier `K` is provided directly, interpretation is unique and
well-defined.

The carrier is the added data — not supplied by the inscription (Thm 1).
-/
theorem selected_carrier_suffices
    (K : Carrier) :
    ∃ f : Inscription → Meaning,
      ∀ e : Inscription, f e = K.interp e :=
  ⟨K.interp, fun _ => rfl⟩


-- ─────────────────────────────────────────────────────────────────
-- Part II: Extended model — stubs for next proof step
-- (OmegaCore.LawfulTransport will contain the full development)
-- ─────────────────────────────────────────────────────────────────

/--
A richer carrier with a semantic operation and an acceptance predicate.
(A0) — Definition only; theorems in OmegaCore.LawfulTransport.
-/
structure CarrierOp where
  Sem    : Type
  interp : Inscription → Sem
  op     : Sem → Sem → Sem
  accept : Sem → Prop

/--
A lawful transport from carrier KH to carrier KA.
Must preserve interpretation, the semantic operation, and acceptance.
(A0) — Corresponds to Definition 6.1 in wtfata_v002.md.
-/
structure LawfulTransport (KH KA : CarrierOp) where
  map              : KH.Sem → KA.Sem
  preserves_interp : ∀ e : Inscription, map (KH.interp e) = KA.interp e
  preserves_op     : ∀ x y : KH.Sem, map (KH.op x y) = KA.op (map x) (map y)
  preserves_accept : ∀ x : KH.Sem, KH.accept x → KA.accept (map x)

/--
A communication event for inscription `e` from KH to KA.
A triple: a lawful transport + agreement proof.
(A0) — Corresponds to Comm(e,H,A) in Prop 11.1 / §11 of wtfata_v002.md.
-/
structure CommEvent (e : Inscription) (KH KA : CarrierOp) where
  transport : LawfulTransport KH KA
  agrees    : transport.map (KH.interp e) = KA.interp e

-- ─────────────────────────────────────────────────────────────────
-- Theorem 4: Acceptance-incompatible carriers block all transports
-- ─────────────────────────────────────────────────────────────────

/--
Carrier that accepts its interpreted mark.
Sem = Unit (trivial), op = trivial, accept = True everywhere.
-/
def KHAccept : CarrierOp where
  Sem    := Unit
  interp := fun _ => ()
  op     := fun _ _ => ()
  accept := fun _ => True

/--
Carrier that rejects its interpreted mark.
Sem = Unit, op = trivial, accept = False everywhere.
-/
def KAReject : CarrierOp where
  Sem    := Unit
  interp := fun _ => ()
  op     := fun _ _ => ()
  accept := fun _ => False

/--
**Theorem 4 — Transport impossibility via acceptance incompatibility.**

KHAccept accepts its mark. KAReject rejects its mark.
Any lawful transport must preserve acceptance (preserves_accept).
But `KHAccept.accept () = True` and `KAReject.accept () = False`.
The transport's preservation obligation forces `False` — contradiction.

This proves: there exist carrier pairs for which no lawful transport exists.
Therefore CommEvent is not automatically inhabited from inscription alone.
-/
theorem no_transport_accept_reject :
    LawfulTransport KHAccept KAReject → False := by
  intro T
  exact T.preserves_accept () trivial

/--
Corollary: no communication event exists between KHAccept and KAReject.
-/
theorem no_comm_accept_reject (e : Inscription) :
    CommEvent e KHAccept KAReject → False := by
  intro ⟨T, _⟩
  exact no_transport_accept_reject T

end WTFATA
