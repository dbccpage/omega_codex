import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Aleph.Discovery.ObserverRelativeNonidentifiability

AuthorityEffect: None.

Source: `atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/TEMP/`
`130_witnessed_constraint_guided_repair/sources/`
`observer_relative_presentation_nonidentifiability_2026-10-30.md`
at main `d54ac5a1afea9b48b35f5f01d1b70d388d4c21af` (claims C1--C14 as
atomized in the staging crosswalk). The reading address `0.2.3.1.7` is a
proposal in the `0.2.3.1.x` descent/adequacy family, not a recovered rule.

Owner recovery (statement level, before writing; relationship is recorded
separately from verification status in the staging crosswalk):

- The general no-decoder schema is already owned three times:
  `CognitiveWarfare.CapabilityAdequacy.same_public_different_capability_no_decoder`
  (`0.2.4.0.0.CapabilityAdequacy`: declared model list, one observe map,
  one profile map), `OmegaCodex.MirrorNonIdentification.mirror_non_identification`
  (`1.2.0.0.34.MirrorNonIdentification`: two models, identical observation,
  different answer, exact extra-observation completion criterion), and
  `ObserverBridge.kerLE_not_decidable_from_A_alone`
  (`0.2.3.0.0.ObserverBridge`: two maps on one shared carrier, no contexts).
  Canonical `O`/`Factors` is `Aleph.Obstruction` (`0.0.0.0.4.FiberObstruction`).
  This module does not reprove the general schema as a new result; it
  proves the finite directed instantiation and packages its hypotheses in
  exactly the CapabilityAdequacy shape (`schema_shape_instantiation`:
  observe := transcript, profile := reverseAnswer, models := [M0, M1]).
  The no-decoder conclusions are specializations of the canonical owner
  `Aleph.Obstruction.O_blocks_factors`, imported here
  (`Aleph.«0.0.0.0.4.FiberObstruction»`): `no_decoder_over_uncoupled_class` is
  that theorem at pi := transcript, need := reverseAnswer, pair `M0`/`M1`;
  `no_decoder_from_transcript` and `constant_receipt_fails` are the same
  specialization over the subtype of models in `[M0, M1]` (report
  `fun m => transcript m.1`, resp. `fun m => (transcript m.1, bit)`).
  The owner's dependency closure (`0.0.0.0.1.Mark` ← `0.0.0.0.2.Relation`
  ← `0.0.0.0.3.MarkReports` ← `0.0.0.0.4.FiberObstruction`) was fetched and
  compiled locally under both toolchains for this repair; the remaining
  owners (CapabilityAdequacy, MirrorNonIdentification, ObserverBridge,
  FiberDescent, ObserverCompletion) are still not imported — their
  dependencies are not staged with this slice, so co-import with them
  remains fenced in the staging crosswalk, and their relationship to this
  module is statement-level only.
- `Aleph.Discovery.FiberDescent.one_bit_side_insufficient`
  (`0.2.3.1.3.FiberDescent`) already refutes naive one-bit universality:
  no single `Bool` side record repairs the constant report on `Fin 3`
  with identity demand. `one_bit_cannot_separate_three` below is the
  three-reverse-value reading of that boundary, not a new pigeonhole.
- Panel-covering completion is owned by
  `CognitiveWarfare.ObserverCompletion.panel_decodes_iff_covers_unresolved`
  (`0.2.4.11.0.ObserverCompletion`). Minimum-cost completion (C9) is not
  owned. What is proved here (§7): the definition shape with the original
  admissible class and a restriction field (extensions cannot introduce
  new models, so a completing residual introduces no new answer values
  and empty original evidence admits no completion); conditional minimum
  existence — if some extension completes, a minimum-cost completing
  extension exists for `Nat` cost, by well-ordering
  (`exists_minimum_completion_of_exists_completing`, classical axioms
  audited below); and non-uniqueness of the minimum in general
  (`minimum_completion_not_unique`: constant cost, two distinct minima on
  the `M0`/`M1` pair). Still OPEN for a sharp C9: existence of a
  completing extension in a permitted family (not implied by anything
  here), a cost that separates extensions (without it "the smallest
  witness" is not unique, as just shown), and a reverse-view witness
  relation that is an equivalence and separates the queried values for
  the quotient reading. The former `empty_extension_completes_of_identifiable`
  was removed in this repair: as stated it was the identity
  `Identifiable (admissibleAfter w₀) → Completes w₀`; its substantive
  replacement is `completing_extension_restricts_of_not_identifiable`
  (a completing extension of a non-identifiable query must actually
  exclude some originally admissible model).

Residue formalized here:

1. (C2) Typed context-indexed directed presentations: forward and reverse
   maps have per-direction context, state, and presentation types.
   Sampled presentations do not certify constancy of the underlying state
   (`sampled_presentations_do_not_certify_constancy`): constancy is an
   added Term, present in no hypothesis below unless stated.
2. (C5/C3/C14) Finite models `M0`/`M1` agreeing on A's two-context
   transcript, disagreeing on B's reverse view, with no coupling law:
   no decoder from the A transcript recovers the reverse answer, and a
   forward change neither entails nor is entailed by a reverse change.
3. (C4) Witness procedures `D_w` as a parameterized object whose only
   consistency Term is irreflexivity; completeness is not implied
   (trivial-witness boundary).
4. (C7) The set-valued residual `R(E_A; q)` over an admissible model
   class, with the exact criterion: identifiable (singleton residual)
   iff the admissible class is nonempty and the answer is constant on
   it. Empty class: residual empty, not identifiable, although agreement
   is vacuous. Witness agreement (`WitnessAgrees`: no two residual values
   distinguished) is therefore kept separate from witness-relative
   identifiability (`WitnessIdentifiable`: nonempty admissible class and
   agreement), so inconsistent evidence is not witness-identifiable
   either (`inconsistent_evidence_not_witness_identifiable`). Two
   distinguishable residual values block both exact and
   witness-relative identifiability; an incomplete witness can make a
   nonempty two-value residual witness-identifiable without exact
   identifiability.
5. (C9, conditional) Completion problems carry the original admissible
   class and a restriction field; conditional minimum existence for
   `Nat` cost and a two-minima non-uniqueness countermodel. Existence of
   a completing extension and uniqueness of a minimum are not claimed.
6. (C10) Fixed-pair one-bit receipt sufficiency and constant-receipt
   failure; three distinct reverse values defeat any one-bit receipt.
7. Boundary: adding a coupling law (reverse view a function of the
   forward presentation) restores identifiability on the same transcript.
   The absence of coupling in C5 is load-bearing.

Terms: contexts, states, presentations, admissible class, query answer,
witness procedure, and coupling law are supplied. The empirical report
(C1), experimental protocol (C11), product-defect reading (C12), and
programme placement (C13) are not theorems and are not formalized. This
module establishes nothing about any application's implementation,
nothing about novelty, and no cohomological-obstruction, irreducibility,
or metric-residual reading of `R` (C6/C8 fences stand).
-/

set_option autoImplicit false

namespace Aleph.Discovery.ObserverRelativeNonidentifiability

/-! ## 1. Typed directed presentations (C2) -/

/-- A directed pair of observer-relative presentations. The two directions
have independent context, state, and presentation types; nothing in the
structure couples `forward` to `reverse`, and no field asserts that any
underlying state stayed constant between sampled contexts. -/
structure DirectedPresentation where
  ContextA : Type
  ContextB : Type
  StateA : Type
  StateB : Type
  PresentationOfBToA : Type
  PresentationOfAToB : Type
  forward : ContextA → StateB → PresentationOfBToA
  reverse : ContextB → StateA → PresentationOfAToB

/-- Two sampled forward presentations at chosen contexts, for a supplied
state. Sampling two contexts asserts nothing about other contexts, and
supplying one state `xB` for both samples is itself the constancy Term. -/
def sampledForward (P : DirectedPresentation) (c0 c1 : P.ContextA)
    (xB : P.StateB) : P.PresentationOfBToA × P.PresentationOfBToA :=
  (P.forward c0 xB, P.forward c1 xB)

/-- Sampled presentations do not certify state constancy: the same sampled
pair `(true, false)` arises from a constant state read through a
context-dependent presentation and from a changing state read directly.
Constancy must be supplied as a Term; it is not in the transcript. -/
theorem sampled_presentations_do_not_certify_constancy :
    (∃ (forward : Bool → Bool → Bool) (stateAt : Bool → Bool),
      (forward false (stateAt false), forward true (stateAt true)) = (true, false)
        ∧ stateAt false = stateAt true)
    ∧ (∃ (forward : Bool → Bool → Bool) (stateAt : Bool → Bool),
      (forward false (stateAt false), forward true (stateAt true)) = (true, false)
        ∧ stateAt false ≠ stateAt true) := by
  constructor
  · exact ⟨(fun c _ => !c : Bool → Bool → Bool), (fun _ => true : Bool → Bool), rfl, rfl⟩
  · exact ⟨(fun _ x => !x : Bool → Bool → Bool), (id : Bool → Bool), rfl, by decide⟩

/-! ## 2. Witness procedures (C4) -/

/-- A witness procedure `w` on presentations of type `Y`, parameterized by
its distinguishing relation. The only consistency Term is irreflexivity:
completeness, symmetry, and transitivity are not fields and not implied. -/
structure WitnessProcedure (Y : Type) where
  distinguishes : Y → Y → Prop
  irreflexive : ∀ p, ¬ distinguishes p p

/-- Irreflexivity, cited from the structure: a presentation is never
distinguished from itself by a consistent witness procedure. (Generic
irreflexivity for report/demand pairs is owned by
`Aleph.Obstruction.O_irrefl` / `relWitness_irrefl`; this is the
parameterized-procedure form.) -/
theorem witness_not_distinguishes_self {Y : Type} (w : WitnessProcedure Y)
    (p : Y) : ¬ w.distinguishes p p :=
  w.irreflexive p

/-- The inequality witness: distinguishes exactly the unequal pairs. -/
def neWitness (Y : Type) : WitnessProcedure Y where
  distinguishes p q := p ≠ q
  irreflexive _ h := h rfl

/-- The trivial witness: irreflexive, distinguishes nothing. Boundary
check: irreflexivity does not imply completeness. -/
def trivialWitness (Y : Type) : WitnessProcedure Y where
  distinguishes _ _ := False
  irreflexive _ h := h

theorem trivialWitness_distinguishes_nothing {Y : Type} (p q : Y) :
    ¬ (trivialWitness Y).distinguishes p q :=
  fun h => h

/-! ## 3. Finite models M0/M1 (C5) -/

/-- Forward presentation values: the field is visible or hidden. -/
inductive ForwardValue where
  | visible
  | hidden
deriving DecidableEq, Repr

/-- Reverse-view values `u` and `v`. -/
inductive ReverseValue where
  | u
  | v
deriving DecidableEq, Repr

/-- A finite directed model over two sampled conditions (`false` =
condition 0, `true` = condition 1). No field couples `forward` to
`reverse`: the absence of a coupling law is the model class itself. -/
structure FiniteModel where
  forward : Bool → ForwardValue
  reverse : Bool → ReverseValue

/-- A's evidence: the two-context forward transcript. -/
def transcript (m : FiniteModel) : ForwardValue × ForwardValue :=
  (m.forward false, m.forward true)

/-- The reverse-view query `q`: B's view of A in condition 1. -/
def reverseAnswer (m : FiniteModel) : ReverseValue :=
  m.reverse true

/-- Whether B's view of A changes between the two conditions. -/
abbrev reverseChanges (m : FiniteModel) : Prop :=
  m.reverse false ≠ m.reverse true

/-- Whether A's presentation of B changes between the two conditions. -/
abbrev forwardChanges (m : FiniteModel) : Prop :=
  m.forward false ≠ m.forward true

/-- `M0`: B sees `u` in both conditions. -/
def M0 : FiniteModel where
  forward c := if c then .hidden else .visible
  reverse _ := .u

/-- `M1`: B sees `u` in condition 0 and `v` in condition 1. -/
def M1 : FiniteModel where
  forward c := if c then .hidden else .visible
  reverse c := if c then .v else .u

theorem transcript_M0 : transcript M0 = (.visible, .hidden) := rfl

theorem transcript_M1 : transcript M1 = (.visible, .hidden) := rfl

/-- Both models agree on all of A's stipulated observations. -/
theorem transcript_agree : transcript M0 = transcript M1 := rfl

theorem forward_changes_M0 : forwardChanges M0 := by decide

theorem forward_changes_M1 : forwardChanges M1 := by decide

theorem reverse_constant_M0 : ¬ reverseChanges M0 := by decide

theorem reverse_changes_M1 : reverseChanges M1 := by decide

/-- The models disagree on the reverse-view query. -/
theorem reverse_answer_disagree : reverseAnswer M0 ≠ reverseAnswer M1 := by
  decide

/-- Instantiation packaging: `M0`/`M1` supply exactly the hypotheses of
the owned general schema
`CapabilityAdequacy.same_public_different_capability_no_decoder`
(observe := transcript, profile := reverseAnswer, models := [M0, M1],
same observation, different profile). Relationship recorded here;
verification of the conclusion for this instantiation is
`no_decoder_from_transcript` below, a specialization of the canonical
owner `Aleph.Obstruction.O_blocks_factors` (imported); the
CapabilityAdequacy module itself is not imported (its dependencies are
not staged with this slice), so that relationship remains
statement-level. -/
theorem schema_shape_instantiation :
    M0 ∈ [M0, M1] ∧ M1 ∈ [M0, M1]
      ∧ transcript M0 = transcript M1
      ∧ reverseAnswer M0 ≠ reverseAnswer M1 :=
  ⟨by simp, by simp, rfl, by decide⟩

/-- C5/C14, exact finite form: no decoder from A's transcript recovers
B's reverse answer on the declared pair. Specialization of the canonical
owner `Aleph.Obstruction.O_blocks_factors` over the subtype of models in
`[M0, M1]` (report `fun m => transcript m.1`, demand
`fun m => reverseAnswer m.1`, obstructing pair `M0`/`M1`); the general
schema is the owner's, only the pair data is supplied here. -/
theorem no_decoder_from_transcript :
    ¬ ∃ decode : ForwardValue × ForwardValue → ReverseValue,
      ∀ m ∈ [M0, M1], decode (transcript m) = reverseAnswer m := by
  rintro ⟨decode, h⟩
  exact Aleph.Obstruction.O_blocks_factors
    (fun m : {m : FiniteModel // m ∈ [M0, M1]} => transcript m.1)
    (fun m : {m : FiniteModel // m ∈ [M0, M1]} => reverseAnswer m.1)
    (a := ⟨M0, by simp⟩) (b := ⟨M1, by simp⟩)
    ⟨transcript_agree, reverse_answer_disagree⟩
    ⟨decode, fun m => h m.1 m.2⟩

/-- Stronger form over the whole uncoupled finite model class: no decoder
from the transcript recovers the reverse answer for every finite model.
The pair `M0`/`M1` already blocks it. This is exactly the canonical
owner `Aleph.Obstruction.O_blocks_factors` at pi := transcript,
need := reverseAnswer: `Factors transcript reverseAnswer` is
definitionally the decoder existence negated here. -/
theorem no_decoder_over_uncoupled_class :
    ¬ ∃ decode : ForwardValue × ForwardValue → ReverseValue,
      ∀ m : FiniteModel, decode (transcript m) = reverseAnswer m :=
  Aleph.Obstruction.O_blocks_factors transcript reverseAnswer
    (a := M0) (b := M1) ⟨transcript_agree, reverse_answer_disagree⟩

/-! ## 4. Forward change vs reverse change (C3) -/

/-- C3: a forward change does not entail a reverse change (`M0`), and is
also compatible with one (`M1`). The transcript settles neither. -/
theorem forward_change_settles_neither_reverse :
    (∃ m : FiniteModel, forwardChanges m ∧ ¬ reverseChanges m)
      ∧ ∃ m : FiniteModel, forwardChanges m ∧ reverseChanges m :=
  ⟨⟨M0, forward_changes_M0, reverse_constant_M0⟩,
    ⟨M1, forward_changes_M1, reverse_changes_M1⟩⟩

/-- Converse non-entailment: a reverse change does not entail a forward
change either. The two directions are independent in this model class. -/
theorem reverse_change_does_not_entail_forward_change :
    ∃ m : FiniteModel, reverseChanges m ∧ ¬ forwardChanges m :=
  ⟨{ forward := fun _ => .visible
     reverse := fun c => if c then .v else .u }, by decide, by decide⟩

/-- The reported distinction, at witness resolution: the inequality
witness distinguishes the two sampled forward presentations in both
models, and (by irreflexivity) neither from itself. This warrants the
display difference only; it identifies no underlying state change. -/
theorem reported_distinction_witnessed (m : FiniteModel)
    (h : transcript m = (.visible, .hidden)) :
    (neWitness ForwardValue).distinguishes (m.forward false) (m.forward true)
      ∧ ¬ (neWitness ForwardValue).distinguishes (m.forward false)
          (m.forward false) := by
  constructor
  · show m.forward false ≠ m.forward true
    have h0 : m.forward false = .visible := congrArg Prod.fst h
    have h1 : m.forward true = .hidden := congrArg Prod.snd h
    rw [h0, h1]
    decide
  · exact witness_not_distinguishes_self _ _

/-! ## 5. Residual set and identifiability criterion (C7) -/

/-- The set-valued residual `R(E_A; q)`, as a predicate on the common
reverse codomain: values taken by the query answer on admissible
(evidence-consistent) models. A compatible-output set; no obstruction,
irreducibility, or metric reading is asserted (C8). -/
def Residual {M Y : Type} (admissible : M → Prop) (answer : M → Y) :
    Y → Prop :=
  fun y => ∃ m, admissible m ∧ answer m = y

/-- Exact identifiability for the query: the residual is a singleton. -/
def Identifiable {M Y : Type} (admissible : M → Prop) (answer : M → Y) :
    Prop :=
  ∃ y, ∀ z, Residual admissible answer z ↔ z = y

/-- Witness agreement: no two residual values are distinguished by the
supplied witness procedure. This is agreement only: on an empty
admissible class (inconsistent evidence) it holds vacuously, so by
itself it is not identifiability of anything. -/
def WitnessAgrees {M Y : Type} (w : WitnessProcedure Y)
    (admissible : M → Prop) (answer : M → Y) : Prop :=
  ∀ y z, Residual admissible answer y → Residual admissible answer z →
    ¬ w.distinguishes y z

/-- Witness-relative identifiability: the admissible class is nonempty
and the residual values agree at the witness's resolution. The
nonemptiness conjunct separates identifiability from vacuous agreement
on inconsistent evidence, matching `Identifiable` / `identifiable_iff`.
Weaker than exact identifiability when the witness is incomplete. -/
def WitnessIdentifiable {M Y : Type} (w : WitnessProcedure Y)
    (admissible : M → Prop) (answer : M → Y) : Prop :=
  (∃ m, admissible m) ∧ WitnessAgrees w admissible answer

/-- C7 criterion, exact form: identifiable iff the admissible class is
nonempty and the answer is constant on it. The nonemptiness conjunct is
load-bearing: on an empty class agreement is vacuous but the residual is
empty, not a singleton. -/
theorem identifiable_iff {M Y : Type} (admissible : M → Prop)
    (answer : M → Y) :
    Identifiable admissible answer
      ↔ (∃ m, admissible m)
        ∧ ∀ m n, admissible m → admissible n → answer m = answer n := by
  constructor
  · rintro ⟨y, hy⟩
    have hyR : Residual admissible answer y := (hy y).mpr rfl
    obtain ⟨m, hm, _⟩ := hyR
    refine ⟨⟨m, hm⟩, fun a b ha hb => ?_⟩
    have ha' : answer a = y := (hy (answer a)).mp ⟨a, ha, rfl⟩
    have hb' : answer b = y := (hy (answer b)).mp ⟨b, hb, rfl⟩
    rw [ha', hb']
  · rintro ⟨⟨m, hm⟩, hconst⟩
    refine ⟨answer m, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · obtain ⟨n, hn, rfl⟩ := hz
      exact hconst n m hn hm
    · exact ⟨m, hm, hz.symm⟩

/-- Two distinct residual values block exact identifiability. -/
theorem not_identifiable_of_two_values {M Y : Type}
    {admissible : M → Prop} {answer : M → Y} {y z : Y}
    (hy : Residual admissible answer y)
    (hz : Residual admissible answer z) (hyz : y ≠ z) :
    ¬ Identifiable admissible answer := by
  rintro ⟨w, hw⟩
  exact hyz (((hw y).mp hy).trans ((hw z).mp hz).symm)

/-- Two witness-distinguishable residual values block witness-relative
identifiability (C7's stated sufficient condition for non-identifiability). -/
theorem not_witness_identifiable_of_distinguishable {M Y : Type}
    (w : WitnessProcedure Y) {admissible : M → Prop} {answer : M → Y}
    {y z : Y} (hy : Residual admissible answer y)
    (hz : Residual admissible answer z) (hyz : w.distinguishes y z) :
    ¬ WitnessIdentifiable w admissible answer :=
  fun h => h.2 y z hy hz hyz

/-- Exact identifiability implies witness-relative identifiability for
every witness procedure: nonemptiness comes from the singleton residual
(`identifiable_iff`), agreement from irreflexivity. -/
theorem witness_identifiable_of_identifiable {M Y : Type}
    (w : WitnessProcedure Y) {admissible : M → Prop} {answer : M → Y}
    (h : Identifiable admissible answer) :
    WitnessIdentifiable w admissible answer := by
  refine ⟨((identifiable_iff admissible answer).mp h).1, ?_⟩
  obtain ⟨y, hy⟩ := h
  intro a b ha hb hdist
  have ha' : a = y := (hy a).mp ha
  have hb' : b = y := (hy b).mp hb
  rw [ha', hb'] at hdist
  exact w.irreflexive _ hdist

/-- Edge case, empty admissible class (inconsistent evidence): the
residual is empty. -/
theorem residual_empty_of_empty_class {M Y : Type}
    {admissible : M → Prop} {answer : M → Y}
    (hempty : ∀ m, ¬ admissible m) (y : Y) :
    ¬ Residual admissible answer y :=
  fun ⟨m, hm, _⟩ => hempty m hm

/-- Edge case: an empty admissible class is not identifiable, despite
vacuous agreement. "All compatible models agree" does not suffice
without nonemptiness. -/
theorem empty_class_not_identifiable {M Y : Type}
    {admissible : M → Prop} {answer : M → Y}
    (hempty : ∀ m, ¬ admissible m) :
    ¬ Identifiable admissible answer := by
  rw [identifiable_iff]
  rintro ⟨⟨m, hm⟩, _⟩
  exact hempty m hm

/-- Edge case, empty admissible class: witness agreement holds, but only
vacuously — there are no residual values to distinguish. Agreement is
not identifiability. -/
theorem empty_class_witness_agrees {M Y : Type} (w : WitnessProcedure Y)
    {admissible : M → Prop} {answer : M → Y}
    (hempty : ∀ m, ¬ admissible m) :
    WitnessAgrees w admissible answer :=
  fun y _ hy _ _ => residual_empty_of_empty_class hempty y hy

/-- Edge case: an empty admissible class is not witness-identifiable for
any witness procedure, despite vacuous agreement. Inconsistent evidence
identifies nothing, at any resolution. -/
theorem empty_class_not_witness_identifiable {M Y : Type}
    (w : WitnessProcedure Y) {admissible : M → Prop} {answer : M → Y}
    (hempty : ∀ m, ¬ admissible m) :
    ¬ WitnessIdentifiable w admissible answer :=
  fun h => match h.1 with
    | ⟨m, hm⟩ => hempty m hm

/-- Inconsistent evidence, stated as one distinct verdict: the residual
is empty, witness agreement holds vacuously, and yet the query is
neither exactly nor witness-relatively identifiable. The three
components must not be conflated. -/
theorem inconsistent_evidence_not_witness_identifiable {M Y : Type}
    (w : WitnessProcedure Y) {admissible : M → Prop} {answer : M → Y}
    (hempty : ∀ m, ¬ admissible m) :
    (∀ y, ¬ Residual admissible answer y)
      ∧ WitnessAgrees w admissible answer
      ∧ ¬ WitnessIdentifiable w admissible answer
      ∧ ¬ Identifiable admissible answer :=
  ⟨residual_empty_of_empty_class hempty,
    empty_class_witness_agrees w hempty,
    empty_class_not_witness_identifiable w hempty,
    empty_class_not_identifiable hempty⟩

/-- Edge case, singleton admissible class: identifiable. -/
theorem singleton_class_identifiable {M Y : Type} (m₀ : M)
    (answer : M → Y) :
    Identifiable (fun m => m = m₀) answer := by
  rw [identifiable_iff]
  exact ⟨⟨m₀, rfl⟩, fun a b ha hb => by rw [ha, hb]⟩

/-- The C5 residual: over models consistent with A's transcript, both
reverse values occur, so the query is not identifiable, exactly or
relative to the inequality witness. -/
theorem transcript_residual_not_identifiable :
    Residual (fun m : FiniteModel => transcript m = (.visible, .hidden))
        reverseAnswer .u
      ∧ Residual (fun m : FiniteModel => transcript m = (.visible, .hidden))
          reverseAnswer .v
      ∧ ¬ Identifiable
          (fun m : FiniteModel => transcript m = (.visible, .hidden))
          reverseAnswer
      ∧ ¬ WitnessIdentifiable (neWitness ReverseValue)
          (fun m : FiniteModel => transcript m = (.visible, .hidden))
          reverseAnswer := by
  have hu : Residual (fun m : FiniteModel =>
      transcript m = (.visible, .hidden)) reverseAnswer .u :=
    ⟨M0, transcript_M0, rfl⟩
  have hv : Residual (fun m : FiniteModel =>
      transcript m = (.visible, .hidden)) reverseAnswer .v :=
    ⟨M1, transcript_M1, rfl⟩
  refine ⟨hu, hv, not_identifiable_of_two_values hu hv (by decide), ?_⟩
  exact not_witness_identifiable_of_distinguishable _ hu hv
    (by show ReverseValue.u ≠ ReverseValue.v; decide)

/-- Boundary: witness-relative identifiability does not imply exact
identifiability. The same nonempty two-value residual is identifiable
relative to the trivial (incomplete) witness: nonemptiness is supplied
by `M0`, agreement by the witness distinguishing nothing. The witness
relation is a load-bearing Term in C7/C9 quotient readings. -/
theorem witness_identifiable_not_exact :
    WitnessIdentifiable (trivialWitness ReverseValue)
        (fun m : FiniteModel => transcript m = (.visible, .hidden))
        reverseAnswer
      ∧ ¬ Identifiable
          (fun m : FiniteModel => transcript m = (.visible, .hidden))
          reverseAnswer :=
  ⟨⟨⟨M0, transcript_M0⟩, fun _ _ _ _ h => h⟩,
    transcript_residual_not_identifiable.2.2.1⟩

/-! ## 6. Coupling boundary: adding the missing law restores identifiability -/

/-- A coupling law: the reverse view is a fixed function of the forward
presentation (reciprocity in its strongest finite form). This is an added
Term, absent from the C5 model class. -/
def Coupled (m : FiniteModel) : Prop :=
  ∀ c, m.reverse c = match m.forward c with
    | .visible => .u
    | .hidden => .v

theorem M1_coupled : Coupled M1 := by
  intro c
  cases c <;> rfl

theorem M0_not_coupled : ¬ Coupled M0 := by
  intro h
  have h' : ReverseValue.u = ReverseValue.v := h true
  exact absurd h' (by decide)

/-- Boundary check: on the same transcript, restricting to coupled models
makes the reverse answer identifiable (residual `{v}`). The verdict
flips exactly when the coupling Term is added, so its absence in C5 is
load-bearing, not decorative. -/
theorem coupled_transcript_identifiable :
    Identifiable
      (fun m : FiniteModel =>
        transcript m = (.visible, .hidden) ∧ Coupled m)
      reverseAnswer := by
  rw [identifiable_iff]
  constructor
  · exact ⟨M1, transcript_M1, M1_coupled⟩
  · rintro a b ⟨ha, hca⟩ ⟨hb, hcb⟩
    have hfa : a.forward true = .hidden := congrArg Prod.snd ha
    have hfb : b.forward true = .hidden := congrArg Prod.snd hb
    show a.reverse true = b.reverse true
    rw [hca true, hcb true, hfa, hfb]

/-! ## 7. Completion: restriction, conditional minimum, degenerates (C9)

Conditional minimum existence for `Nat` cost is proved below; existence
of a completing extension, uniqueness of a minimum, and the quotient
reading remain open / refuted as stated in the header. -/

/-- Completion problem shape. All Terms are explicit fields because the
source fixes none of them: the original admissible class `admissible`,
the witness-extension family `W`, its `cost`, how each extension
restricts the admissible class (`admissibleAfter`), and the restriction
law `restricts`: every model admissible after an extension was already
admissible before it. Extensions therefore cannot introduce new models
(or, by `residual_after_subset`, new answer values); without the
`admissible`/`restricts` fields an "extension" could complete a query
by fiat, replacing the model class instead of restricting it. -/
structure CompletionProblem (M Y W : Type) where
  admissible : M → Prop
  answer : M → Y
  cost : W → Nat
  admissibleAfter : W → M → Prop
  restricts : ∀ w m, admissibleAfter w m → admissible m

/-- An extension completes the query when the residual after it is a
singleton. Note this already excludes the empty residual: inconsistent
evidence cannot be completed by restriction alone. -/
def Completes {M Y W : Type} (P : CompletionProblem M Y W) (w : W) : Prop :=
  Identifiable (P.admissibleAfter w) P.answer

/-- A completing extension of minimum cost among completing extensions. -/
def IsMinimumCompletion {M Y W : Type} (P : CompletionProblem M Y W)
    (w : W) : Prop :=
  Completes P w ∧ ∀ w', Completes P w' → P.cost w ≤ P.cost w'

/-- Restriction, at residual level: every answer value realizable after
an extension was already realizable before it. No extension introduces
a new answer value; in particular a completing extension's singleton
residual is a value the original evidence already allowed
(`completing_no_new_answer_values`). -/
theorem residual_after_subset {M Y W : Type} (P : CompletionProblem M Y W)
    (w : W) (y : Y) :
    Residual (P.admissibleAfter w) P.answer y →
      Residual P.admissible P.answer y :=
  fun ⟨m, hm, hmy⟩ => ⟨m, P.restricts w m hm, hmy⟩

/-- A completing extension introduces no new answer values: its unique
residual value already lies in the original residual. Completion
selects among originally possible answers; it does not create one. -/
theorem completing_no_new_answer_values {M Y W : Type}
    (P : CompletionProblem M Y W) {w : W} (_hw : Completes P w) (y : Y)
    (hy : Residual (P.admissibleAfter w) P.answer y) :
    Residual P.admissible P.answer y :=
  residual_after_subset P w y hy

/-- Empty original evidence admits no completion: if the original
admissible class is empty, the restriction law makes every
after-extension class empty, and an empty residual is not a singleton.
Inconsistent evidence cannot be completed by restriction, at any cost.
This is the completion form of `inconsistent_evidence_not_witness_identifiable`'s
verdict, now derived from the original class rather than assumed of
each extension separately (cf. `empty_after_no_completion`). -/
theorem empty_original_no_completion {M Y W : Type}
    (P : CompletionProblem M Y W)
    (hempty : ∀ m, ¬ P.admissible m) (w : W) :
    ¬ Completes P w :=
  empty_class_not_identifiable
    (fun m hm => hempty m (P.restricts w m hm))

/-- Substantive replacement for the removed identity theorem
`empty_extension_completes_of_identifiable` (which merely unfolded
`Completes`): if the query is not already identifiable on the original
class, any completing extension must actually exclude at least one
originally admissible model. A no-restriction extension cannot complete
a non-identifiable query; completion, when it happens, is earned by
restriction, not by relabeling. -/
theorem completing_extension_restricts_of_not_identifiable {M Y W : Type}
    (P : CompletionProblem M Y W) {w : W} (hw : Completes P w)
    (hnot : ¬ Identifiable P.admissible P.answer) :
    ∃ m, P.admissible m ∧ ¬ P.admissibleAfter w m := by
  apply Classical.byContradiction
  intro hnone
  apply hnot
  have hw' := (identifiable_iff (P.admissibleAfter w) P.answer).mp hw
  rw [identifiable_iff]
  refine ⟨?_, fun a b ha hb => ?_⟩
  · obtain ⟨m, hm⟩ := hw'.1
    exact ⟨m, P.restricts w m hm⟩
  · have ha' : P.admissibleAfter w a :=
      Classical.byContradiction fun hna => hnone ⟨a, ha, hna⟩
    have hb' : P.admissibleAfter w b :=
      Classical.byContradiction fun hnb => hnone ⟨b, hb, hnb⟩
    exact hw'.2 a b ha' hb'

/-- Conditional minimum existence (C9, attainment half): for `Nat` cost,
if some extension completes, then a minimum-cost completing extension
exists, by well-ordering of `Nat` (strong recursion on an attained
completing cost, with a classical case split on whether a cheaper
completing extension exists; axioms audited below). This does not
show a completing extension exists in any permitted family, and it does
not show the minimum is unique (`minimum_completion_not_unique`). -/
theorem exists_minimum_completion_of_exists_completing {M Y W : Type}
    (P : CompletionProblem M Y W)
    (h : ∃ w, Completes P w) :
    ∃ w, IsMinimumCompletion P w := by
  classical
  obtain ⟨w₀, hw₀⟩ := h
  have key : ∀ n, ∀ w, Completes P w → P.cost w = n →
      ∃ u, IsMinimumCompletion P u := fun n =>
    Nat.strongRecOn n (fun n ih w hw hcost => by
      by_cases hex : ∃ w', Completes P w' ∧ P.cost w' < P.cost w
      · obtain ⟨w', hw', hlt⟩ := hex
        exact ih (P.cost w') (hcost ▸ hlt) w' hw' rfl
      · refine ⟨w, hw, fun w' hw' => ?_⟩
        apply Nat.le_of_not_gt
        intro hgt
        exact hex ⟨w', hw', hgt⟩)
  exact key (P.cost w₀) w₀ hw₀ rfl

/-- Concrete completion problem on the `M0`/`M1` transcript class: the
two extensions (`false`/`true`) restrict to `M0`-only / `M1`-only, both
at constant cost `0`. Both complete, so this also witnesses that the
hypothesis of `exists_minimum_completion_of_exists_completing` is
realizable on the C5 class — by restriction to a singleton, not by
introducing models (`restricts` holds by construction). -/
def pairCompletionProblem : CompletionProblem FiniteModel ReverseValue Bool where
  admissible m := transcript m = (.visible, .hidden)
  answer := reverseAnswer
  cost _ := 0
  admissibleAfter b m :=
    transcript m = (.visible, .hidden) ∧ m = if b then M1 else M0
  restricts _ _ hm := hm.1

theorem pairCompletionProblem_completes (b : Bool) :
    Completes pairCompletionProblem b := by
  rw [Completes, identifiable_iff]
  constructor
  · cases b
    · exact ⟨M0, transcript_M0, rfl⟩
    · exact ⟨M1, transcript_M1, rfl⟩
  · rintro a c ⟨-, rfl⟩ ⟨-, rfl⟩
    rfl

/-- Non-uniqueness of the minimum (C9, uniqueness half, refuted in
general): on `pairCompletionProblem` the two distinct extensions are
both minimum-cost completions. Conditional existence
(`exists_minimum_completion_of_exists_completing`) therefore cannot be
strengthened to "the smallest witness" without a further Term: a cost
that separates completing extensions. -/
theorem minimum_completion_not_unique :
    ∃ (P : CompletionProblem FiniteModel ReverseValue Bool) (w w' : Bool),
      w ≠ w' ∧ IsMinimumCompletion P w ∧ IsMinimumCompletion P w' :=
  ⟨pairCompletionProblem, false, true, by decide,
    ⟨pairCompletionProblem_completes false, fun _ _ => Nat.le_refl 0⟩,
    ⟨pairCompletionProblem_completes true, fun _ _ => Nat.le_refl 0⟩⟩

/-- Degenerate control: constant cost makes every completing extension a
minimum. "The smallest witness" is meaningless until cost separates
extensions; uniqueness of a minimum needs still more. -/
theorem constant_cost_every_completion_minimum {M Y W : Type}
    (P : CompletionProblem M Y W) (k : Nat)
    (hcost : ∀ w, P.cost w = k) {w : W} (hw : Completes P w) :
    IsMinimumCompletion P w :=
  ⟨hw, fun w' _ => by rw [hcost w, hcost w']; exact Nat.le_refl k⟩

/-- Degenerate control: if every extension leaves an empty admissible
class (evidence already inconsistent, extensions only restrict), no
extension completes, at any cost. C9 needs a nonempty-class hypothesis. -/
theorem empty_after_no_completion {M Y W : Type}
    (P : CompletionProblem M Y W)
    (hempty : ∀ w m, ¬ P.admissibleAfter w m) (w : W) :
    ¬ Completes P w :=
  empty_class_not_identifiable (hempty w)

/-- Quotient-form completion relative to a supplied relation on residual
values: some residual value is related to every residual value. The
source's `|R / ∼| = 1` needs `∼` to be an equivalence; this form is
stated without that Term to expose the degeneracy below. -/
def CompletesUpTo {M Y W : Type} (P : CompletionProblem M Y W)
    (rel : Y → Y → Prop) (w : W) : Prop :=
  ∃ y, Residual (P.admissibleAfter w) P.answer y
    ∧ ∀ z, Residual (P.admissibleAfter w) P.answer z → rel z y

/-- Degenerate control: a total relation makes every nonempty residual
complete up to that relation, however many values it contains. The
witness relation must separate the queried values or the quotient
cardinality condition is vacuous. -/
theorem total_relation_trivializes {M Y W : Type}
    (P : CompletionProblem M Y W) (w : W)
    (hnonempty : ∃ m, P.admissibleAfter w m) :
    CompletesUpTo P (fun _ _ => True) w := by
  obtain ⟨m, hm⟩ := hnonempty
  exact ⟨P.answer m, ⟨m, hm, rfl⟩, fun _ _ => trivial⟩

/-! ## 8. One-bit receipts: fixed pair vs universality (C10) -/

/-- A discriminating one-bit B-side receipt for the fixed pair: it reports
whether the reverse answer is `v`. With it, a decoder exists on the pair.
This is the fixed-pair sufficiency of C10 (general form owned by
`MirrorNonIdentification.extra_observation_completion`); it constructs no
sensor and guarantees nothing for other models or future contexts. -/
theorem one_bit_receipt_separates_pair :
    ∃ (receipt : FiniteModel → Bool)
      (decode : (ForwardValue × ForwardValue) × Bool → ReverseValue),
      ∀ m ∈ [M0, M1], decode (transcript m, receipt m) = reverseAnswer m :=
  ⟨fun m => reverseAnswer m = .v,
    fun p => if p.2 then .v else .u,
    by decide⟩

/-- A constant receipt does not separate the pair: the receipt must
actually discriminate (cf. `MirrorNonIdentification.constant_extra_fails`).
Same owner specialization as `no_decoder_from_transcript`, with report
`fun m => (transcript m.1, bit)` over the `[M0, M1]` subtype. -/
theorem constant_receipt_fails (bit : Bool) :
    ¬ ∃ decode : (ForwardValue × ForwardValue) × Bool → ReverseValue,
      ∀ m ∈ [M0, M1], decode (transcript m, bit) = reverseAnswer m := by
  rintro ⟨decode, h⟩
  exact Aleph.Obstruction.O_blocks_factors
    (fun m : {m : FiniteModel // m ∈ [M0, M1]} => (transcript m.1, bit))
    (fun m : {m : FiniteModel // m ∈ [M0, M1]} => reverseAnswer m.1)
    (a := ⟨M0, by simp⟩) (b := ⟨M1, by simp⟩)
    ⟨by show (transcript M0, bit) = (transcript M1, bit); rw [transcript_agree],
      reverse_answer_disagree⟩
    ⟨decode, fun m => h m.1 m.2⟩

/-- Boundary: three distinct reverse values defeat every one-bit receipt.
No `Bool`-valued side record, however chosen, lets a decoder recover a
`Fin 3` answer. This is the three-value reading of the owned
`FiberDescent.one_bit_side_insufficient` boundary; one bit suffices for a
fixed pair (above), not universally. -/
theorem one_bit_cannot_separate_three (receipt : Fin 3 → Bool) :
    ¬ ∃ decode : Bool → Fin 3, ∀ i, decode (receipt i) = i := by
  rintro ⟨decode, h⟩
  have h01 : receipt 0 ≠ receipt 1 := by
    intro heq
    have := congrArg decode heq
    rw [h 0, h 1] at this
    exact absurd this (by decide)
  have h02 : receipt 0 ≠ receipt 2 := by
    intro heq
    have := congrArg decode heq
    rw [h 0, h 2] at this
    exact absurd this (by decide)
  have h12 : receipt 1 ≠ receipt 2 := by
    intro heq
    have := congrArg decode heq
    rw [h 1, h 2] at this
    exact absurd this (by decide)
  cases hr0 : receipt 0 <;> cases hr1 : receipt 1 <;> cases hr2 : receipt 2 <;>
    simp_all

/-! ## Axiom audit

`#print axioms` for every theorem in this file, exactly once each.
Census reconciled in the staging receipt. -/

#print axioms sampled_presentations_do_not_certify_constancy
#print axioms witness_not_distinguishes_self
#print axioms trivialWitness_distinguishes_nothing
#print axioms transcript_M0
#print axioms transcript_M1
#print axioms transcript_agree
#print axioms forward_changes_M0
#print axioms forward_changes_M1
#print axioms reverse_constant_M0
#print axioms reverse_changes_M1
#print axioms reverse_answer_disagree
#print axioms schema_shape_instantiation
#print axioms no_decoder_from_transcript
#print axioms no_decoder_over_uncoupled_class
#print axioms forward_change_settles_neither_reverse
#print axioms reverse_change_does_not_entail_forward_change
#print axioms reported_distinction_witnessed
#print axioms identifiable_iff
#print axioms not_identifiable_of_two_values
#print axioms not_witness_identifiable_of_distinguishable
#print axioms witness_identifiable_of_identifiable
#print axioms residual_empty_of_empty_class
#print axioms empty_class_not_identifiable
#print axioms empty_class_witness_agrees
#print axioms empty_class_not_witness_identifiable
#print axioms inconsistent_evidence_not_witness_identifiable
#print axioms singleton_class_identifiable
#print axioms transcript_residual_not_identifiable
#print axioms witness_identifiable_not_exact
#print axioms M1_coupled
#print axioms M0_not_coupled
#print axioms coupled_transcript_identifiable
#print axioms residual_after_subset
#print axioms completing_no_new_answer_values
#print axioms empty_original_no_completion
#print axioms completing_extension_restricts_of_not_identifiable
#print axioms exists_minimum_completion_of_exists_completing
#print axioms pairCompletionProblem_completes
#print axioms minimum_completion_not_unique
#print axioms constant_cost_every_completion_minimum
#print axioms empty_after_no_completion
#print axioms total_relation_trivializes
#print axioms one_bit_receipt_separates_pair
#print axioms constant_receipt_fails
#print axioms one_bit_cannot_separate_three

end Aleph.Discovery.ObserverRelativeNonidentifiability
