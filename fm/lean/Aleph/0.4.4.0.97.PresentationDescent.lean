import Aleph.«0.4.4.0.98.PresentationNaturality»
import Aleph.«1.1.0.0.204.BehavioralQuotient»
import Aleph.«1.2.0.0.33.LocalToGlobalConfluence»
import Aleph.«1.1.0.0.198.FiniteDistinction»

/-!
# Aleph.«0.4.4.0.97.PresentationDescent»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/PresentationDescent.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: ee3c6c5f79ef419fae9c7d3524ca2743dfe877eb202a19a87ad07b382d668227 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisDerivation.Derivation.PresentationDescent
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   Renamed        : 2026-10-27, directory and namespace names only (lean4/RENAMES.json).
   AuthorityEffect: None. -/

/-!
# Premetric presentation descent

This module starts with two presentation carriers `P` and `Q`.  They
are not assumed to be views of a prior common carrier.

Scoped typed translations are the 1-cells.  When both translations
are totalized, their two round-trip equations are the coherence
2-cell.  A faithful common descent is not primitive: it is a proposed
carrier together with injective presentation maps that identify the
two translations.

The central result is exact:

* coherent round trips produce a faithful common descent;
* any faithful common descent forces both round trips to cohere;
* therefore a failed round trip for this declared translation pair
  forbids faithful elimination of its presentation index.

Nothing discovers a new object or decides which distinctions matter.
When coherence fails, the former identification simply cannot descend
through the declared arrows without collapsing one of the presentations
internally.  The two presentations must remain typed separately at this
interface.  Another translation pair may still be coherent; no universal
impossibility over all possible or admissible arrows is claimed.

No metric, addition, scalar, magnitude, observer, truth predicate,
global world, preferred quotient, or authority is introduced.
-/

namespace PresentationDescent

open PresentationNaturality

/-! ## 1. Scoped translations and totalization -/

/-- Two typed scoped translations. Neither carrier is declared to be
the substrate of the other. -/
structure TranslationAttempt (P Q : Type) where
  forward : P -> Option Q
  backward : Q -> Option P

/-- A supplied total realization of both scoped translations. The
realizing equations bind the total maps to the original scoped
arrows; totality is not inferred from their types. -/
structure Totalization {P Q : Type} (t : TranslationAttempt P Q) where
  forward : P -> Q
  backward : Q -> P
  forward_realizes : forall p, t.forward p = some (forward p)
  backward_realizes : forall q, t.backward q = some (backward q)

/-- An explicit failure of one scoped arrow to be defined. -/
inductive TranslationGap {P Q : Type} (t : TranslationAttempt P Q)
    where
  | forward (p : P) (missing : t.forward p = none)
  | backward (q : Q) (missing : t.backward q = none)

/-- An undefined translation prevents any totalization that preserves
the exact declared scoped-arrow equations. This says nothing about a
different arrow obtained by overwriting or extending those constraints. -/
theorem translation_gap_refuses_totalization
    {P Q : Type} {t : TranslationAttempt P Q}
    (gap : TranslationGap t) :
    Not (Nonempty (Totalization t)) := by
  rintro ⟨u⟩
  cases gap with
  | forward p missing =>
      have hreal := u.forward_realizes p
      rw [missing] at hreal
      simp at hreal
  | backward q missing =>
      have hreal := u.backward_realizes q
      rw [missing] at hreal
      simp at hreal

/-! ## 2. Coherence as a 2-cell -/

/-- The two triangle equations for a supplied totalization.  This is
the coherence 2-cell; it is data/proof between the two composites, not
an observation made from another presentation. -/
structure RoundTripCoherent
    {P Q : Type} {t : TranslationAttempt P Q}
    (u : Totalization t) : Prop where
  left : forall p, u.backward (u.forward p) = p
  right : forall q, u.forward (u.backward q) = q

/-- A round-trip failure.  It is internal to the two supplied arrows. -/
inductive CoherenceResidual
    {P Q : Type} {t : TranslationAttempt P Q}
    (u : Totalization t) : Type where
  | left (p : P) (not_closed : u.backward (u.forward p) ≠ p)
  | right (q : Q) (not_closed : u.forward (u.backward q) ≠ q)

theorem coherence_residual_refutes_round_trip
    {P Q : Type} {t : TranslationAttempt P Q}
    {u : Totalization t} (residual : CoherenceResidual u) :
    Not (RoundTripCoherent u) := by
  intro h
  cases residual with
  | left p hfail => exact hfail (h.left p)
  | right q hfail => exact hfail (h.right q)

/-- A closed pair of typed translations is exactly sufficient to
enter the repository's existing presentation-isomorphism carrier
layer.  This bridge does not add observations or residual values. -/
def coherent_to_bij
    {P Q : Type} {t : TranslationAttempt P Q}
    {u : Totalization t} (h : RoundTripCoherent u) : Bij P Q where
  fwd := u.forward
  bwd := u.backward
  fwd_bwd := h.right
  bwd_fwd := h.left

/-! ## 3. Faithful common descent is equivalent to coherence -/

/-- The two presentation maps have exactly the same image in a supplied
carrier.  This excludes the trivial claim that the coproduct `P ⊕ Q` is
already a descent merely because it is a common carrier. -/
def CoincidentImages {P Q C : Type} (left : P -> C) (right : Q -> C) : Prop :=
  (forall p, exists q, left p = right q) ∧
    (forall q, exists p, right q = left p)

/-- A proposed elimination of the presentation index.  `Carrier` is
existential output data, not a common world assumed before `P` and
`Q`.  Injectivity prevents the descent from manufacturing coherence by
collapsing either presentation internally. -/
structure FaithfulCommonDescent
    {P Q : Type} {t : TranslationAttempt P Q}
    (u : Totalization t) where
  Carrier : Type
  left : P -> Carrier
  right : Q -> Carrier
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  forward_identified : forall p, left p = right (u.forward p)
  backward_identified : forall q, right q = left (u.backward q)

/-- The defining translation equalities make the two embedded images
coincident.  This is derived independently from round-trip coherence. -/
theorem faithful_common_descent_has_coincident_images
    {P Q : Type} {t : TranslationAttempt P Q}
    {u : Totalization t} (d : FaithfulCommonDescent u) :
    CoincidentImages d.left d.right := by
  constructor
  · intro p
    exact ⟨u.forward p, d.forward_identified p⟩
  · intro q
    exact ⟨u.backward q, d.backward_identified q⟩

/-- Coherent translations make the indices eliminable.  The witness
uses `P` as one possible descent carrier; it is not a preferred or
natural choice. -/
def coherent_to_faithful_descent
    {P Q : Type} {t : TranslationAttempt P Q}
    {u : Totalization t} (h : RoundTripCoherent u) :
    FaithfulCommonDescent u where
  Carrier := P
  left := id
  right := u.backward
  left_injective := Function.injective_id
  right_injective := by
    intro q q' heq
    have hf := congrArg u.forward heq
    simpa [h.right] using hf
  forward_identified p := (h.left p).symm
  backward_identified _ := rfl

/-- A faithful common descent forces both triangle equations.  The
proof uses only the two identification laws and injectivity of the
presentation maps. -/
theorem faithful_descent_to_coherent
    {P Q : Type} {t : TranslationAttempt P Q}
    {u : Totalization t} (d : FaithfulCommonDescent u) :
    RoundTripCoherent u where
  left p := by
    apply d.left_injective
    calc
      d.left (u.backward (u.forward p)) = d.right (u.forward p) :=
        (d.backward_identified (u.forward p)).symm
      _ = d.left p := (d.forward_identified p).symm
  right q := by
    apply d.right_injective
    calc
      d.right (u.forward (u.backward q)) = d.left (u.backward q) :=
        (d.forward_identified (u.backward q)).symm
      _ = d.right q := (d.backward_identified q).symm

/-- **Presentation indices are faithfully eliminable exactly when the
two translations close coherently.** -/
theorem faithful_descent_iff_round_trip_coherent
    {P Q : Type} {t : TranslationAttempt P Q}
    (u : Totalization t) :
    Nonempty (FaithfulCommonDescent u) ↔ RoundTripCoherent u := by
  constructor
  · rintro ⟨d⟩
    exact faithful_descent_to_coherent d
  · intro h
    exact ⟨coherent_to_faithful_descent h⟩

/-- Failure of coherence for this declared totalization forbids every
faithful common descent compatible with it.  A different translation
pair may still close.  A descent for this pair could be forced only by
dropping injectivity or one of the identification equations; that would
erase an internal distinction or cease to represent the declared
translations. -/
theorem incoherence_forces_index_retention
    {P Q : Type} {t : TranslationAttempt P Q}
    {u : Totalization t} (hfail : Not (RoundTripCoherent u)) :
    Not (Nonempty (FaithfulCommonDescent u)) := by
  intro hdescent
  exact hfail ((faithful_descent_iff_round_trip_coherent u).mp hdescent)

/-- A concrete residual for the declared arrows is therefore enough to
force retention of the two typed presentations at this interface.  It
does not quantify over alternative translation pairs. -/
theorem residual_forces_index_retention
    {P Q : Type} {t : TranslationAttempt P Q}
    {u : Totalization t} (residual : CoherenceResidual u) :
    Not (Nonempty (FaithfulCommonDescent u)) :=
  incoherence_forces_index_retention
    (coherence_residual_refutes_round_trip residual)

end PresentationDescent

/-! The emission and compression development below is preserved from
`OmegaCodex.Presentation` at bb86846114079ed53b4d5112833be1181fe3acb0. -/

/-!
# Presentation, compressed presentation, emission (DER-600, Codex spine rung 5)

One shared vocabulary for rung 5 of `docs/codex_spine.md`, whose recorded gap
is that each node carries its own notion of presentation, and whose exit test
reads: "For two presentations of one thing, sameness is decided or the price of
deciding it is stated."

## Supplied (admitted, never derived here)

* The carrier `State` of a presentation, its action `act` and its readout
  `observe`; the start state of a pointed presentation.
* For the rewriting adapter: the step relation, the hypotheses
  `IsTerminating Step` and `IsLocallyConfluent Step`, and a `Normaliser`
  (a function with proofs that it reaches a normal form). Termination is used
  only through Newman's lemma (DER-89); it is not used to construct the
  normaliser.
* For the decision procedure: finite carriers `Fin n`, `Fin m`, a finite list
  `cs` of contexts, and decidable equality of readouts.
* `quotient_coarsest_of_section` takes a section of the compression map as
  data, and the factor map is built from that section. An earlier sectionless
  version of the proof used `Classical.choice` and is not in this module. No
  theorem here says a section or a choice principle is necessary or
  independent. The choice-free kernel form is `kernelComparison_unique`.

## Derived

Formal distinction (statements about equality of emissions; nothing is run):
* `Presentation`, `Pointed`, `emit`, `Same`, `Compression`.
* `Compression.emit_eq`, `Compression.same`, `Compression.preserves_same`,
  `Compression.refl`, `Compression.comp`.
* `quotient`, `quotientMap`, `Compression.kernel_le_behavioral`,
  `Compression.factor_unique`, `quotient_coarsest_of_section`,
  `kernelComparison_unique`, `quotient_same_iff_eq`.
* Adapters: `same_iff_behavioralEq` (DER-39), `rewrite_same_iff_nf_eq`,
  `rewrite_same_iff_eqv`, `normalise` (DER-89).

Structural obstruction (a witness that two presentations differ):
* `exists_word_of_rel_false`, `distinguishing_word_lt`,
  `not_sameOn_iff_short_word`: a distinguishing word over `cs` of length
  `< n * m`.

Operational procedure (a Bool-valued function and its stated price):
* `decideSame`: Moore-style refinement of a table over `Fin n × Fin m`, run for
  `rounds n m = n * m - 1` rounds. `decideSame_correct`, `decideSame_iff_same`.
* Price. Task: decide equality of emissions of two pointed finite
  presentations on all words over the finite context list `cs` (equality with
  `Same` needs `cs` to list every context), with decidable readout equality.
  Comparison class: this one procedure (no lower bound is claimed, and `n * m`
  is not claimed optimal). Three kinds of result, kept apart:
  - Theorems about the refinement relation: stabilisation after
    `rounds n m = n * m - 1` rounds (`price_rounds`, `rounds_lt`) and a short
    distinguishing word (`distinguishing_word_lt`).
  - A theorem about the tables: the round-0 table has `n * m` entries, one
    readout comparison each (`readoutComparisons_eq`, `entries_tables`).
  - Arithmetic on a supplied accounting model: `lookupBudget` is an expression
    written down here, and `price_total` is an inequality about that expression.
    It is not an instrumented count of lookups made by any execution, and not a
    runtime or optimality result.

The readout-comparison count is a count of entries of the initial table that
the procedure builds, one comparison per entry; the refinement step
`refineRel` has no readout in its signature. The lookup budget is a stated
upper bound on the shape of `refineRel` (one lookup plus one per context, per
entry, per round); it is not extracted from an instrumented run.

No performed witnessing is claimed: the two `decide` examples at the end are
kernel evaluations of the procedure, not observations of any system.
Lean 4 core only.
-/

namespace OmegaCodex.Presentation

open WitnessedDifference

universe u v w w₁ w₂ w₃ w₄

/-! ## 1. The one definition -/

/-- A presentation: a carrier, a total action of contexts, and a readout. -/
structure Presentation (Context : Type u) (Readout : Type v) where
  State : Type w
  act : Context → State → State
  observe : State → Readout

/-- A pointed presentation: a presentation with a start state. -/
structure Pointed (Context : Type u) (Readout : Type v) where
  pres : Presentation.{u, v, w} Context Readout
  start : pres.State

section Basic

variable {Context : Type u} {Readout : Type v}

/-- Run a word, head first. This is DER-39's `run` on the presentation's action. -/
def run (P : Presentation.{u, v, w} Context Readout) : List Context → P.State → P.State :=
  BehavioralQuotient.run P.act

/-- Emission: run the word from `x`, head first, then observe. -/
def emit (P : Presentation.{u, v, w} Context Readout) (x : P.State) : List Context → Readout :=
  fun word => P.observe (run P word x)

/-- The emission of a pointed presentation. -/
def Pointed.emission (p : Pointed.{u, v, w} Context Readout) : List Context → Readout :=
  emit p.pres p.start

/-- Two pointed presentations are the same thing when their emissions are equal
as functions on words. -/
def Same (p : Pointed.{u, v, w₁} Context Readout) (q : Pointed.{u, v, w₂} Context Readout) :
    Prop :=
  p.emission = q.emission

theorem emit_nil (P : Presentation.{u, v, w} Context Readout) (x : P.State) :
    emit P x [] = P.observe x := rfl

theorem emit_cons (P : Presentation.{u, v, w} Context Readout) (x : P.State)
    (c : Context) (word : List Context) :
    emit P x (c :: word) = emit P (P.act c x) word := rfl

theorem same_iff (p : Pointed.{u, v, w₁} Context Readout)
    (q : Pointed.{u, v, w₂} Context Readout) :
    Same p q ↔ ∀ word, emit p.pres p.start word = emit q.pres q.start word :=
  ⟨fun h word => congrFun h word, fun h => funext h⟩

theorem Same.refl (p : Pointed.{u, v, w} Context Readout) : Same p p := rfl

theorem Same.symm {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout} (h : Same p q) : Same q p := Eq.symm h

theorem Same.trans {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout} {r : Pointed.{u, v, w₃} Context Readout}
    (h₁ : Same p q) (h₂ : Same q r) : Same p r := Eq.trans h₁ h₂

/-- Adapter to DER-39: sameness of two start states of one presentation is
`BehavioralEq`. -/
theorem same_iff_behavioralEq (P : Presentation.{u, v, w} Context Readout) (x y : P.State) :
    Same (⟨P, x⟩ : Pointed Context Readout) ⟨P, y⟩ ↔
      BehavioralQuotient.BehavioralEq P.act P.observe x y :=
  same_iff _ _

/-! ## 2. Compressed presentations -/

/-- A compression of `P` onto `Q`: a surjective map of carriers that commutes
with the action and preserves the readout. `Q` is a compressed presentation of
`P`. -/
structure Compression (P : Presentation.{u, v, w₁} Context Readout)
    (Q : Presentation.{u, v, w₂} Context Readout) where
  map : P.State → Q.State
  surjective : ∀ q : Q.State, ∃ p : P.State, map p = q
  map_act : ∀ (c : Context) (x : P.State), map (P.act c x) = Q.act c (map x)
  map_observe : ∀ x : P.State, Q.observe (map x) = P.observe x

namespace Compression

variable {P : Presentation.{u, v, w₁} Context Readout}
  {Q : Presentation.{u, v, w₂} Context Readout}

theorem map_run (f : Compression P Q) (word : List Context) (x : P.State) :
    f.map (run P word x) = run Q word (f.map x) := by
  induction word generalizing x with
  | nil => rfl
  | cons c word ih =>
    show f.map (run P word (P.act c x)) = run Q word (Q.act c (f.map x))
    rw [ih, f.map_act]

/-- A compression preserves emission. -/
theorem emit_eq (f : Compression P Q) (x : P.State) : emit Q (f.map x) = emit P x := by
  funext word
  show Q.observe (run Q word (f.map x)) = P.observe (run P word x)
  rw [← f.map_run, f.map_observe]

/-- A state and its image under a compression are the same thing. -/
theorem same (f : Compression P Q) (x : P.State) :
    Same (⟨P, x⟩ : Pointed Context Readout) (⟨Q, f.map x⟩ : Pointed Context Readout) :=
  (f.emit_eq x).symm

/-- Compression never changes sameness. -/
theorem preserves_same {P' : Presentation.{u, v, w₃} Context Readout}
    {Q' : Presentation.{u, v, w₄} Context Readout}
    (f : Compression P Q) (g : Compression P' Q') (x : P.State) (y : P'.State) :
    Same (⟨Q, f.map x⟩ : Pointed Context Readout) (⟨Q', g.map y⟩ : Pointed Context Readout) ↔
      Same (⟨P, x⟩ : Pointed Context Readout) (⟨P', y⟩ : Pointed Context Readout) := by
  show emit Q (f.map x) = emit Q' (g.map y) ↔ emit P x = emit P' y
  rw [f.emit_eq, g.emit_eq]

/-- Two compressions with the same underlying map are equal. -/
theorem ext {f g : Compression P Q} (h : f.map = g.map) : f = g := by
  rcases f with ⟨m1, _, _, _⟩
  rcases g with ⟨m2, _, _, _⟩
  have h' : m1 = m2 := h
  subst h'
  rfl

/-- The identity compression. -/
def refl (P : Presentation.{u, v, w} Context Readout) : Compression P P where
  map := fun x => x
  surjective := fun q => ⟨q, rfl⟩
  map_act := fun _ _ => rfl
  map_observe := fun _ => rfl

/-- Compressions compose. -/
def comp {T : Presentation.{u, v, w₃} Context Readout}
    (g : Compression Q T) (f : Compression P Q) : Compression P T where
  map := fun x => g.map (f.map x)
  surjective := fun t => by
    obtain ⟨q, hq⟩ := g.surjective t
    obtain ⟨p, hp⟩ := f.surjective q
    exact ⟨p, by rw [hp, hq]⟩
  map_act := fun c x => by rw [f.map_act, g.map_act]
  map_observe := fun x => by rw [g.map_observe, f.map_observe]

/-- The kernel of a compression lies inside DER-39's behavioural equivalence.
Proved by DER-39's `greatest_invariant_relation`. -/
theorem kernel_le_behavioral (f : Compression P Q) {x y : P.State}
    (h : f.map x = f.map y) : BehavioralQuotient.BehavioralEq P.act P.observe x y :=
  BehavioralQuotient.greatest_invariant_relation P.act P.observe
    (fun a b => f.map a = f.map b)
    (fun a b hab => by
      have hab' : f.map a = f.map b := hab
      rw [← f.map_observe a, ← f.map_observe b, hab'])
    (fun c a b hab => by
      have hab' : f.map a = f.map b := hab
      show f.map (P.act c a) = f.map (P.act c b)
      rw [f.map_act, f.map_act, hab'])
    x y h

end Compression

/-- The behavioural quotient of a presentation, with DER-39's carrier, action
and readout. -/
def quotient (P : Presentation.{u, v, w} Context Readout) :
    Presentation.{u, v, w} Context Readout where
  State := BehavioralQuotient.BehavioralState P.act P.observe
  act := BehavioralQuotient.quotientAction P.act P.observe
  observe := BehavioralQuotient.quotientObserve P.act P.observe

/-- The quotient map is a compression. -/
def quotientMap (P : Presentation.{u, v, w} Context Readout) : Compression P (quotient P) where
  map := Quotient.mk (BehavioralQuotient.behavioralSetoid P.act P.observe)
  surjective := fun q => Quotient.inductionOn q (fun x => ⟨x, rfl⟩)
  map_act := fun _ _ => rfl
  map_observe := fun _ => rfl

/-- In the behavioural quotient, two states are the same thing exactly when
they are equal. Uses DER-39's `quotient_is_observable`. -/
theorem quotient_same_iff_eq (P : Presentation.{u, v, w} Context Readout)
    (a b : (quotient P).State) :
    Same (⟨quotient P, a⟩ : Pointed Context Readout) ⟨quotient P, b⟩ ↔ a = b := by
  constructor
  · intro h
    exact BehavioralQuotient.quotient_is_observable P.act P.observe a b
      ((same_iff_behavioralEq (quotient P) a b).mp h)
  · intro h
    subst h
    exact Same.refl _

namespace Compression

variable {P : Presentation.{u, v, w₁} Context Readout}
  {Q : Presentation.{u, v, w₂} Context Readout}

/-- The factor of the quotient map through a compression, built from a supplied
section of the compression map. No choice principle is used. -/
def factor (f : Compression P Q) (s : Q.State → P.State) (hs : ∀ q, f.map (s q) = q) :
    Compression Q (quotient P) where
  map := fun q => (quotientMap P).map (s q)
  surjective := fun b =>
    Quotient.inductionOn b (fun x =>
      ⟨f.map x, Quotient.sound (f.kernel_le_behavioral (hs (f.map x)))⟩)
  map_act := fun c q => by
    show (quotientMap P).map (s (Q.act c q)) = (quotientMap P).map (P.act c (s q))
    apply Quotient.sound
    apply f.kernel_le_behavioral
    rw [hs, f.map_act, hs]
  map_observe := fun q => by
    show P.observe (s q) = Q.observe q
    rw [← f.map_observe, hs]

theorem factor_spec (f : Compression P Q) (s : Q.State → P.State)
    (hs : ∀ q, f.map (s q) = q) (x : P.State) :
    (f.factor s hs).map (f.map x) = (quotientMap P).map x :=
  Quotient.sound (f.kernel_le_behavioral (hs (f.map x)))

/-- Any two maps that factor the quotient map through a compression are equal.
Only surjectivity of the compression is used. -/
theorem factor_unique (f : Compression P Q) (g h : Q.State → (quotient P).State)
    (hg : ∀ x, g (f.map x) = (quotientMap P).map x)
    (hh : ∀ x, h (f.map x) = (quotientMap P).map x) : g = h := by
  funext q
  obtain ⟨p, hp⟩ := f.surjective q
  rw [← hp, hg, hh]

end Compression

/-- Coarsest compression, choice-free form. Given a compression `f : P → Q`
and a section of its map, the quotient map of `P` factors through `f` by a
compression `Q → quotient P`, and that compression is unique. -/
theorem quotient_coarsest_of_section
    {P : Presentation.{u, v, w₁} Context Readout} {Q : Presentation.{u, v, w₂} Context Readout}
    (f : Compression P Q) (s : Q.State → P.State) (hs : ∀ q, f.map (s q) = q) :
    ∃ g : Compression Q (quotient P),
      (∀ x, g.map (f.map x) = (quotientMap P).map x) ∧
      ∀ g' : Compression Q (quotient P),
        (∀ x, g'.map (f.map x) = (quotientMap P).map x) → g' = g :=
  ⟨f.factor s hs, f.factor_spec s hs, fun g' hg' =>
    Compression.ext (f.factor_unique g'.map (f.factor s hs).map hg' (f.factor_spec s hs))⟩

/-- The kernel of a compression, as a setoid on the source carrier. -/
def kernelSetoid {P : Presentation.{u, v, w₁} Context Readout}
    {Q : Presentation.{u, v, w₂} Context Readout} (f : Compression P Q) : Setoid P.State where
  r := fun a b => f.map a = f.map b
  iseqv := ⟨fun _ => rfl, fun h => Eq.symm h, fun h₁ h₂ => Eq.trans h₁ h₂⟩

/-- Coarsest compression, kernel form, choice-free: a map from the kernel
quotient of any compression to the behavioural quotient that commutes with the
two quotient maps is DER-39's `comparisonMap`. -/
theorem kernelComparison_unique
    {P : Presentation.{u, v, w₁} Context Readout} {Q : Presentation.{u, v, w₂} Context Readout}
    (f : Compression P Q)
    (g : Quotient (kernelSetoid f) → (quotient P).State)
    (hg : ∀ x, g (Quotient.mk (kernelSetoid f) x) = (quotientMap P).map x) :
    g = BehavioralQuotient.comparisonMap P.act P.observe (kernelSetoid f)
      (fun a b hab => BehavioralQuotient.behavioral_eq_observation
        (f.kernel_le_behavioral hab))
      (fun c a b hab => by
        have hab' : f.map a = f.map b := hab
        show f.map (P.act c a) = f.map (P.act c b)
        rw [f.map_act, f.map_act, hab']) :=
  BehavioralQuotient.comparison_unique P.act P.observe (kernelSetoid f) _ _ g hg

end Basic

/-! ## Adapter to DER-89: rewriting presents its equivalence classes -/

section Rewriting

open LocalToGlobalConfluence

variable {C : Type u} (Step : C → C → Prop)

/-- A supplied normaliser: a function that reaches a normal form from every
term. It is an admission; it is not constructed from termination here. -/
structure Normaliser where
  nf : C → C
  reaches : ∀ x, ReflTransStep Step x (nf x)
  normal : ∀ x, IsNormalForm Step (nf x)

/-- A rewrite system with a normaliser as a presentation: terms are states,
the single context does nothing, and the readout is the normal form. -/
def rewritePresentation (N : Normaliser Step) : Presentation.{0, u, u} Unit C where
  State := C
  act := fun _ x => x
  observe := N.nf

/-- The carrier of normal forms as a presentation whose readout is the term. -/
def normalFormPresentation : Presentation.{0, u, u} Unit C where
  State := { t : C // IsNormalForm Step t }
  act := fun _ t => t
  observe := Subtype.val

theorem rewrite_emit (N : Normaliser Step) (x : C) (word : List Unit) :
    emit (rewritePresentation Step N) x word = N.nf x := by
  induction word with
  | nil => rfl
  | cons c word ih => exact ih

/-- Two terms are the same thing exactly when their normal forms are equal. -/
theorem rewrite_same_iff_nf_eq (N : Normaliser Step) (x y : C) :
    Same (⟨rewritePresentation Step N, x⟩ : Pointed Unit C)
        (⟨rewritePresentation Step N, y⟩ : Pointed Unit C) ↔
      N.nf x = N.nf y := by
  constructor
  · intro h
    exact congrFun h []
  · intro h
    funext word
    exact (rewrite_emit Step N x word).trans (h.trans (rewrite_emit Step N y word).symm)

/-- A terminating, locally confluent rewrite system presents its equivalence
classes: sameness is the equivalence closure of the step relation. Termination
and local confluence are explicit hypotheses and enter through DER-89's
`local_to_global_confluence` and `canonical_minimizer_elimination`. -/
theorem rewrite_same_iff_eqv (h_term : IsTerminating Step) (h_lc : IsLocallyConfluent Step)
    (N : Normaliser Step) (x y : C) :
    Same (⟨rewritePresentation Step N, x⟩ : Pointed Unit C)
        (⟨rewritePresentation Step N, y⟩ : Pointed Unit C) ↔
      Eqv Step x y :=
  (rewrite_same_iff_nf_eq Step N x y).trans
    (canonical_minimizer_elimination Step (local_to_global_confluence Step h_term h_lc)
      (N.reaches x) (N.reaches y) (N.normal x) (N.normal y)).symm

/-- Normalisation is a compression of the term presentation onto the normal
forms. -/
def normalise (N : Normaliser Step) :
    Compression (rewritePresentation Step N) (normalFormPresentation Step) where
  map := fun x => ⟨N.nf x, N.normal x⟩
  surjective := fun t =>
    ⟨t.val, Subtype.ext (normal_form_terminal t.property (N.reaches t.val)).symm⟩
  map_act := fun _ _ => rfl
  map_observe := fun _ => rfl

end Rewriting

/-! ## 3. The exit test, priced -/

section Finite

variable {Context Readout : Type}

/-- A presentation on the carrier `Fin n`. -/
structure FinPresentation (Context Readout : Type) (n : Nat) where
  act : Context → Fin n → Fin n
  observe : Fin n → Readout

/-- A finite presentation is a presentation. -/
@[reducible] def FinPresentation.toPresentation {n : Nat}
    (A : FinPresentation Context Readout n) : Presentation.{0, 0, 0} Context Readout where
  State := Fin n
  act := A.act
  observe := A.observe

/-- A word all of whose letters are in the list `cs`. -/
def WordOver (cs : List Context) (word : List Context) : Prop := ∀ c, c ∈ word → c ∈ cs

/-- Sameness restricted to words over `cs`. -/
def SameOn (cs : List Context) (p q : Pointed.{0, 0, 0} Context Readout) : Prop :=
  ∀ word, WordOver cs word → p.emission word = q.emission word

/-- If `cs` lists every context, sameness on words over `cs` is sameness. -/
theorem sameOn_iff_same (cs : List Context) (hcs : ∀ c, c ∈ cs)
    (p q : Pointed.{0, 0, 0} Context Readout) : SameOn cs p q ↔ Same p q :=
  ⟨fun h => funext fun word => h word (fun c _ => hcs c), fun h word _ => congrFun h word⟩

/-! ### Counting lemmas -/

/-- Number of list entries on which `p` is true. -/
def countTrue {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: l => (if p a = true then 1 else 0) + countTrue p l

theorem countTrue_le_length {α : Type} (p : α → Bool) :
    ∀ l : List α, countTrue p l ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := countTrue_le_length p l
    simp only [countTrue, List.length_cons]
    split <;> omega

theorem countTrue_mono {α : Type} (p q : α → Bool) (himp : ∀ a, p a = true → q a = true) :
    ∀ l : List α, countTrue p l ≤ countTrue q l
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := countTrue_mono p q himp l
    simp only [countTrue]
    by_cases hp : p a = true
    · rw [if_pos hp, if_pos (himp a hp)]
      omega
    · rw [if_neg hp]
      split <;> omega

theorem eq_of_countTrue_eq {α : Type} (p q : α → Bool) (himp : ∀ a, p a = true → q a = true) :
    ∀ l : List α, countTrue p l = countTrue q l → ∀ a, a ∈ l → p a = q a
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    have hmono := countTrue_mono p q himp l
    simp only [countTrue] at h
    by_cases hp : p b = true
    · rw [if_pos hp, if_pos (himp b hp)] at h
      have htail : countTrue p l = countTrue q l := by omega
      cases List.mem_cons.mp ha with
      | inl e => rw [e, hp, himp b hp]
      | inr e => exact eq_of_countTrue_eq p q himp l htail a e
    · rw [if_neg hp] at h
      by_cases hq : q b = true
      · rw [if_pos hq] at h
        omega
      · rw [if_neg hq] at h
        have htail : countTrue p l = countTrue q l := by omega
        cases List.mem_cons.mp ha with
        | inl e =>
          rw [e, Bool.eq_false_iff.mpr hp, Bool.eq_false_iff.mpr hq]
        | inr e => exact eq_of_countTrue_eq p q himp l htail a e

theorem all_false_of_countTrue_zero {α : Type} (p : α → Bool) :
    ∀ l : List α, countTrue p l = 0 → ∀ a, a ∈ l → p a = false
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    simp only [countTrue] at h
    by_cases hp : p b = true
    · rw [if_pos hp] at h
      omega
    · rw [if_neg hp] at h
      cases List.mem_cons.mp ha with
      | inl e => rw [e]; exact Bool.eq_false_iff.mpr hp
      | inr e => exact all_false_of_countTrue_zero p l (by omega) a e

theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) : ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const f k hf l,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- All pairs of `Fin n × Fin m`. -/
def allPairs (n m : Nat) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun x => (List.finRange m).map fun y => (x, y)

theorem mem_allPairs {n m : Nat} (x : Fin n) (y : Fin m) : (x, y) ∈ allPairs n m := by
  simp [allPairs]

theorem allPairs_length (n m : Nat) : (allPairs n m).length = n * m := by
  unfold allPairs
  rw [length_flatMap_const _ m (fun a => by simp), List.length_finRange]

theorem bool_not_inj {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ### The refinement relation (specification level) -/

variable [DecidableEq Readout] {n m : Nat}

/-- Round 0: one readout comparison. -/
def agree0 (A : FinPresentation Context Readout n) (B : FinPresentation Context Readout m)
    (x : Fin n) (y : Fin m) : Bool :=
  decide (A.observe x = B.observe y)

/-- One refinement round. It reads the previous relation at the pair and at
each successor pair. No readout appears in its signature. -/
def refineRel (actA : Context → Fin n → Fin n) (actB : Context → Fin m → Fin m)
    (cs : List Context) (R : Fin n → Fin m → Bool) (x : Fin n) (y : Fin m) : Bool :=
  R x y && cs.all (fun c => R (actA c x) (actB c y))

/-- The relation after `k` refinement rounds. -/
def rel (A : FinPresentation Context Readout n) (B : FinPresentation Context Readout m)
    (cs : List Context) : Nat → Fin n → Fin m → Bool
  | 0 => agree0 A B
  | k + 1 => refineRel A.act B.act cs (rel A B cs k)

variable (A : FinPresentation Context Readout n) (B : FinPresentation Context Readout m)
  (cs : List Context)

/-- Round `k` is true at a pair exactly when the two states emit the same
readout on every word over `cs` of length at most `k`. -/
theorem rel_true_iff (k : Nat) (x : Fin n) (y : Fin m) :
    rel A B cs k x y = true ↔
      ∀ word, WordOver cs word → word.length ≤ k →
        emit A.toPresentation x word = emit B.toPresentation y word := by
  induction k generalizing x y with
  | zero =>
    constructor
    · intro h word _ hlen
      cases word with
      | nil => exact of_decide_eq_true h
      | cons c word => exact absurd hlen (Nat.not_succ_le_zero _)
    · intro h
      exact decide_eq_true (h [] (by intro c hc; simp at hc) (Nat.le_refl 0))
  | succ k ih =>
    show (rel A B cs k x y && cs.all (fun c => rel A B cs k (A.act c x) (B.act c y))) = true ↔ _
    rw [Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro hboth word hover hlen
      cases word with
      | nil => exact (ih x y).mp hboth.1 [] hover (Nat.zero_le k)
      | cons c word =>
        have hc : c ∈ cs := hover c (List.mem_cons.mpr (Or.inl rfl))
        exact (ih _ _).mp (hboth.2 c hc) word
          (fun d hd => hover d (List.mem_cons.mpr (Or.inr hd))) (Nat.le_of_succ_le_succ hlen)
    · intro h
      refine ⟨(ih x y).mpr (fun word hover hlen => h word hover (Nat.le_succ_of_le hlen)), ?_⟩
      intro c hc
      apply (ih _ _).mpr
      intro word hover hlen
      refine h (c :: word) ?_ (Nat.succ_le_succ hlen)
      intro d hd
      cases List.mem_cons.mp hd with
      | inl e => rw [e]; exact hc
      | inr e => exact hover d e

/-- Obstruction: a false entry at round `k` yields a distinguishing word over
`cs` of length at most `k`. Uses DER-34's `exists_of_list_all_eq_false`. -/
theorem exists_word_of_rel_false (k : Nat) (x : Fin n) (y : Fin m)
    (h : rel A B cs k x y = false) :
    ∃ word, WordOver cs word ∧ word.length ≤ k ∧
      emit A.toPresentation x word ≠ emit B.toPresentation y word := by
  induction k generalizing x y with
  | zero =>
    exact ⟨[], by intro c hc; simp at hc, Nat.le_refl 0, of_decide_eq_false h⟩
  | succ k ih =>
    have h' : (rel A B cs k x y &&
        cs.all (fun c => rel A B cs k (A.act c x) (B.act c y))) = false := h
    cases h0 : rel A B cs k x y with
    | false =>
      obtain ⟨word, hover, hlen, hne⟩ := ih x y h0
      exact ⟨word, hover, Nat.le_succ_of_le hlen, hne⟩
    | true =>
      rw [h0, Bool.true_and] at h'
      obtain ⟨c, hc, hcf⟩ := Wd2.exists_of_list_all_eq_false _ cs h'
      obtain ⟨word, hover, hlen, hne⟩ := ih _ _ hcf
      refine ⟨c :: word, ?_, Nat.succ_le_succ hlen, hne⟩
      intro d hd
      cases List.mem_cons.mp hd with
      | inl e => rw [e]; exact hc
      | inr e => exact hover d e

/-- Round `k` is stable: one more round changes no entry. -/
def Stable (k : Nat) : Prop := ∀ (x : Fin n) (y : Fin m), rel A B cs (k + 1) x y = rel A B cs k x y

variable {A B cs}

theorem rel_succ_eq_of_stable {k : Nat} (h : Stable A B cs k) :
    rel A B cs (k + 1) = rel A B cs k :=
  funext fun x => funext fun y => h x y

theorem stable_succ {k : Nat} (h : Stable A B cs k) : Stable A B cs (k + 1) := by
  intro x y
  show refineRel A.act B.act cs (rel A B cs (k + 1)) x y = rel A B cs (k + 1) x y
  rw [rel_succ_eq_of_stable h]
  exact h x y

theorem stable_add {k : Nat} (h : Stable A B cs k) : ∀ j, Stable A B cs (k + j)
  | 0 => h
  | j + 1 => stable_succ (stable_add h j)

theorem rel_add_eq_of_stable {k : Nat} (h : Stable A B cs k) :
    ∀ j, rel A B cs (k + j) = rel A B cs k
  | 0 => rfl
  | j + 1 => (rel_succ_eq_of_stable (stable_add h j)).trans (rel_add_eq_of_stable h j)

/-- Once stable, the round-`k` relation decides all words over `cs`. -/
theorem rel_true_iff_of_stable {k : Nat} (h : Stable A B cs k) (x : Fin n) (y : Fin m) :
    rel A B cs k x y = true ↔
      ∀ word, WordOver cs word →
        emit A.toPresentation x word = emit B.toPresentation y word := by
  constructor
  · intro hr word hover
    have hr' : rel A B cs (k + word.length) x y = true := by
      rw [rel_add_eq_of_stable h]
      exact hr
    exact (rel_true_iff A B cs _ x y).mp hr' word hover (Nat.le_add_left _ _)
  · intro hall
    exact (rel_true_iff A B cs k x y).mpr (fun word hover _ => hall word hover)

variable (A B cs)

/-! ### Stabilisation within `n * m` rounds -/

/-- Number of false entries of the round-`k` relation. -/
def falseCount (k : Nat) : Nat :=
  countTrue (fun pr : Fin n × Fin m => !rel A B cs k pr.1 pr.2) (allPairs n m)

theorem falseCount_le (k : Nat) : falseCount A B cs k ≤ n * m := by
  have h := countTrue_le_length (fun pr : Fin n × Fin m => !rel A B cs k pr.1 pr.2) (allPairs n m)
  rw [allPairs_length] at h
  exact h

theorem rel_succ_imp (k : Nat) (x : Fin n) (y : Fin m) (h : rel A B cs (k + 1) x y = true) :
    rel A B cs k x y = true := by
  have h' : (rel A B cs k x y &&
      cs.all (fun c => rel A B cs k (A.act c x) (B.act c y))) = true := h
  rw [Bool.and_eq_true] at h'
  exact h'.1

theorem falseCount_step_imp (k : Nat) (pr : Fin n × Fin m)
    (h : (!rel A B cs k pr.1 pr.2) = true) : (!rel A B cs (k + 1) pr.1 pr.2) = true := by
  cases h1 : rel A B cs (k + 1) pr.1 pr.2 with
  | false => rfl
  | true =>
    rw [rel_succ_imp A B cs k pr.1 pr.2 h1] at h
    exact absurd h (by decide)

theorem falseCount_mono (k : Nat) : falseCount A B cs k ≤ falseCount A B cs (k + 1) :=
  countTrue_mono _ _ (falseCount_step_imp A B cs k) (allPairs n m)

variable {A B cs}

theorem stable_of_falseCount_eq {k : Nat}
    (h : falseCount A B cs k = falseCount A B cs (k + 1)) : Stable A B cs k := by
  intro x y
  have hp := eq_of_countTrue_eq _ _ (falseCount_step_imp A B cs k) (allPairs n m) h (x, y)
    (mem_allPairs x y)
  exact (bool_not_inj hp).symm

theorem stable_zero_of_falseCount_zero (h : falseCount A B cs 0 = 0) : Stable A B cs 0 := by
  have hall : ∀ (x : Fin n) (y : Fin m), rel A B cs 0 x y = true := by
    intro x y
    have hf := all_false_of_countTrue_zero _ (allPairs n m) h (x, y) (mem_allPairs x y)
    have hf' : (!rel A B cs 0 x y) = false := hf
    cases hr : rel A B cs 0 x y with
    | true => rfl
    | false => rw [hr] at hf'; exact absurd hf' (by decide)
  intro x y
  show (rel A B cs 0 x y && cs.all (fun c => rel A B cs 0 (A.act c x) (B.act c y))) =
    rel A B cs 0 x y
  rw [hall x y, Bool.true_and, List.all_eq_true]
  intro c _
  exact hall _ _

variable (A B cs)

/-- Either some round up to `k` is stable, or at least `k + 1` entries are
already false at round `k`. Decidable case split on a `Nat` equality; no
choice principle. -/
theorem stable_or_count : ∀ k : Nat,
    (∃ j, j ≤ k ∧ Stable A B cs j) ∨ k + 1 ≤ falseCount A B cs k
  | 0 => by
    cases h : falseCount A B cs 0 with
    | zero => exact Or.inl ⟨0, Nat.le_refl 0, stable_zero_of_falseCount_zero h⟩
    | succ d => exact Or.inr (by omega)
  | k + 1 => by
    cases stable_or_count k with
    | inl h =>
      obtain ⟨j, hj, hs⟩ := h
      exact Or.inl ⟨j, Nat.le_succ_of_le hj, hs⟩
    | inr h =>
      cases Nat.eq_or_lt_of_le (falseCount_mono A B cs k) with
      | inl heq => exact Or.inl ⟨k, Nat.le_succ k, stable_of_falseCount_eq heq⟩
      | inr hlt => exact Or.inr (by omega)

/-- Number of refinement rounds the procedure runs. -/
def rounds (n m : Nat) : Nat := n * m - 1

/-- Price, rounds: the refinement is stable after `n * m - 1` rounds. -/
theorem price_rounds : Stable A B cs (rounds n m) := by
  intro x y
  have hpos : 0 < n * m := Nat.mul_pos x.pos y.pos
  have key : Stable A B cs (n * m - 1) := by
    cases stable_or_count A B cs (n * m - 1) with
    | inl h =>
      obtain ⟨j, hj, hs⟩ := h
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      rw [hd]
      exact stable_add hs d
    | inr h =>
      have hmono := falseCount_mono A B cs (n * m - 1)
      cases Nat.eq_or_lt_of_le hmono with
      | inl heq => exact stable_of_falseCount_eq heq
      | inr hlt =>
        exfalso
        have e : n * m - 1 + 1 = n * m := by omega
        rw [e] at hlt
        have hle := falseCount_le A B cs (n * m)
        omega
  exact key x y

/-- The number of rounds is below `n * m` whenever both carriers are inhabited. -/
theorem rounds_lt (x : Fin n) (y : Fin m) : rounds n m < n * m := by
  have hpos : 0 < n * m := Nat.mul_pos x.pos y.pos
  unfold rounds
  omega

/-- Reuse of DER-34's pigeonhole bound: a run of `N` strictly refining rounds
has `N ≤ n * m - falseCount 0`. -/
theorem strict_run_length_le (N : Nat)
    (hstrict : ∀ k, k < N → falseCount A B cs k + 1 ≤ falseCount A B cs (k + 1)) :
    N ≤ n * m - falseCount A B cs 0 :=
  Wd2.stabilization_horizon_le_card_sub_b0 (fun k => falseCount A B cs k) (n * m) N hstrict
    (falseCount_le A B cs N)

/-! ### The procedure (tabulated) -/

/-- Tabulate a relation as a list of rows. Each entry is computed once. -/
def tabulate (f : Fin n → Fin m → Bool) : List (List Bool) :=
  (List.finRange n).map fun x => (List.finRange m).map fun y => f x y

/-- Read a table entry. -/
def lookup (t : List (List Bool)) (x : Fin n) (y : Fin m) : Bool :=
  (t.getD x.val []).getD y.val false

theorem lookup_tabulate (f : Fin n → Fin m → Bool) (x : Fin n) (y : Fin m) :
    lookup (tabulate f) x y = f x y := by
  simp [lookup, tabulate, List.getD_eq_getElem?_getD]

/-- Number of entries of a table. -/
def entries (t : List (List Bool)) : Nat := (t.map List.length).foldr (· + ·) 0

theorem entries_map_const {α : Type} (g : α → List Bool) (k : Nat)
    (hg : ∀ a, (g a).length = k) : ∀ l : List α, entries (l.map g) = l.length * k
  | [] => by simp [entries]
  | a :: l => by
    have ih := entries_map_const g k hg l
    unfold entries at ih ⊢
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    rw [ih, hg, Nat.succ_mul, Nat.add_comm]

theorem entries_tabulate (f : Fin n → Fin m → Bool) : entries (tabulate f) = n * m := by
  unfold tabulate
  rw [entries_map_const _ m (fun a => by simp), List.length_finRange]

/-- The table after `k` rounds. Round 0 compares readouts; each later round is
built from the previous table and the two actions only. -/
def tables : Nat → List (List Bool)
  | 0 => tabulate (agree0 A B)
  | k + 1 => tabulate (refineRel A.act B.act cs (lookup (tables k)))

theorem lookup_tables (k : Nat) (x : Fin n) (y : Fin m) :
    lookup (tables A B cs k) x y = rel A B cs k x y := by
  induction k generalizing x y with
  | zero => exact lookup_tabulate _ x y
  | succ k ih =>
    have hfun : (lookup (tables A B cs k) : Fin n → Fin m → Bool) = rel A B cs k :=
      funext fun a => funext fun b => ih a b
    show lookup (tabulate (refineRel A.act B.act cs (lookup (tables A B cs k)))) x y = _
    rw [lookup_tabulate, hfun]
    rfl

/-- The decision procedure: build the round-0 table, refine `n * m - 1` times,
read the entry at the two start states. -/
def decideSame (x : Fin n) (y : Fin m) : Bool :=
  lookup (tables A B cs (rounds n m)) x y

theorem decideSame_eq_rel (x : Fin n) (y : Fin m) :
    decideSame A B cs x y = rel A B cs (rounds n m) x y :=
  lookup_tables A B cs _ x y

/-- Exit test, decided. The procedure returns `true` exactly when the two
pointed presentations emit the same readout on every word over `cs`. -/
theorem decideSame_correct (x : Fin n) (y : Fin m) :
    decideSame A B cs x y = true ↔
      SameOn cs ⟨A.toPresentation, x⟩ ⟨B.toPresentation, y⟩ := by
  rw [decideSame_eq_rel]
  exact rel_true_iff_of_stable (price_rounds A B cs) x y

/-- If `cs` lists every context, the procedure decides `Same`. -/
theorem decideSame_iff_same (hcs : ∀ c, c ∈ cs) (x : Fin n) (y : Fin m) :
    decideSame A B cs x y = true ↔
      Same (⟨A.toPresentation, x⟩ : Pointed Context Readout) ⟨B.toPresentation, y⟩ :=
  (decideSame_correct A B cs x y).trans (sameOn_iff_same cs hcs _ _)

/-- Sameness on words over `cs` is decidable for finite presentations. -/
instance decidableSameOn (x : Fin n) (y : Fin m) :
    Decidable (SameOn cs ⟨A.toPresentation, x⟩ ⟨B.toPresentation, y⟩) :=
  decidable_of_iff _ (decideSame_correct A B cs x y)

/-- Price, obstruction form: if the procedure answers `false`, some word over
`cs` of length `< n * m` distinguishes the two start states. -/
theorem distinguishing_word_lt (x : Fin n) (y : Fin m)
    (h : decideSame A B cs x y = false) :
    ∃ word, WordOver cs word ∧ word.length < n * m ∧
      emit A.toPresentation x word ≠ emit B.toPresentation y word := by
  rw [decideSame_eq_rel] at h
  obtain ⟨word, hover, hlen, hne⟩ := exists_word_of_rel_false A B cs _ x y h
  exact ⟨word, hover, Nat.lt_of_le_of_lt hlen (rounds_lt x y), hne⟩

/-- Two pointed finite presentations differ on words over `cs` exactly when a
word over `cs` of length `< n * m` distinguishes them. -/
theorem not_sameOn_iff_short_word (x : Fin n) (y : Fin m) :
    ¬ SameOn cs ⟨A.toPresentation, x⟩ ⟨B.toPresentation, y⟩ ↔
      ∃ word, WordOver cs word ∧ word.length < n * m ∧
        emit A.toPresentation x word ≠ emit B.toPresentation y word := by
  constructor
  · intro hns
    cases hd : decideSame A B cs x y with
    | true => exact absurd ((decideSame_correct A B cs x y).mp hd) hns
    | false => exact distinguishing_word_lt A B cs x y hd
  · intro hex hs
    obtain ⟨word, hover, _, hne⟩ := hex
    exact hne (hs word hover)

/-! ### The price -/

/-- Readout comparisons performed: the entries of the round-0 table, one
`decide (A.observe x = B.observe y)` each. Later rounds compare no readouts. -/
def readoutComparisons : Nat := entries (tables A B cs 0)

/-- Price, readout comparisons: exactly `n * m`. -/
theorem readoutComparisons_eq : readoutComparisons A B cs = n * m :=
  entries_tabulate _

/-- Every table the procedure builds has `n * m` entries. -/
theorem entries_tables (k : Nat) : entries (tables A B cs k) = n * m := by
  cases k with
  | zero => exact entries_tabulate _
  | succ k => exact entries_tabulate _

/-- Stated budget of table lookups: `n * m - 1` rounds, `n * m` entries per
round, at most `1 + c` lookups per entry, where `c` is the number of contexts. -/
def lookupBudget (n m c : Nat) : Nat := rounds n m * (n * m * (1 + c))

theorem price_arith (a c : Nat) : a + (a - 1) * (a * (1 + c)) ≤ a * (a * (1 + c)) := by
  cases a with
  | zero => simp
  | succ a' =>
    have hb : a' + 1 ≤ (a' + 1) * (1 + c) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_sub_cancel, Nat.succ_mul a' ((a' + 1) * (1 + c))]
    omega

/-- Price, total: readout comparisons plus the lookup budget are at most
`(n * m) * (n * m * (1 + cs.length))`. -/
theorem price_total :
    readoutComparisons A B cs + lookupBudget n m cs.length ≤
      n * m * (n * m * (1 + cs.length)) := by
  rw [readoutComparisons_eq]
  exact price_arith (n * m) cs.length

end Finite

/-! ## 4. Two concrete checks -/

section Examples

/-- Parity of a tick count on two states. -/
def parity2 : FinPresentation Unit Bool 2 where
  act := fun _ x => ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  observe := fun x => x.val == 1

/-- Parity of a tick count on four states. -/
def parity4 : FinPresentation Unit Bool 4 where
  act := fun _ x => ⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  observe := fun x => x.val % 2 == 1

/-- "The tick count is 3 mod 4" on four states. -/
def isThree4 : FinPresentation Unit Bool 4 where
  act := fun _ x => ⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  observe := fun x => x.val == 3

theorem unit_mem_singleton : ∀ c : Unit, c ∈ [()] := fun _ => List.mem_cons.mpr (Or.inl rfl)

/-- The procedure answers `true` on the 2-state and 4-state parity presentations. -/
theorem parity2_parity4_decided :
    decideSame parity2 parity4 [()] (0 : Fin 2) (0 : Fin 4) = true := by
  decide

/-- A 2-state and a 4-state presentation of the same parity readout are the
same thing, by the procedure. -/
theorem parity2_same_parity4 :
    Same (⟨parity2.toPresentation, (0 : Fin 2)⟩ : Pointed Unit Bool)
      (⟨parity4.toPresentation, (0 : Fin 4)⟩ : Pointed Unit Bool) :=
  (decideSame_iff_same parity2 parity4 [()] unit_mem_singleton 0 0).mp parity2_parity4_decided

/-- The procedure answers `false` on parity against "is 3 mod 4". -/
theorem parity2_isThree4_decided :
    decideSame parity2 isThree4 [()] (0 : Fin 2) (0 : Fin 4) = false := by
  decide

/-- The one-tick word distinguishes them: parity reads `true`, the other `false`. -/
theorem parity2_isThree4_word :
    emit parity2.toPresentation (0 : Fin 2) [()] = true ∧
      emit isThree4.toPresentation (0 : Fin 4) [()] = false := by
  decide

/-- Parity and "is 3 mod 4" are not the same thing. -/
theorem parity2_not_same_isThree4 :
    ¬ Same (⟨parity2.toPresentation, (0 : Fin 2)⟩ : Pointed Unit Bool)
      (⟨isThree4.toPresentation, (0 : Fin 4)⟩ : Pointed Unit Bool) := by
  intro h
  have hw := congrFun h [()]
  have h1 : emit parity2.toPresentation (0 : Fin 2) [()] = true := parity2_isThree4_word.1
  have h2 : emit isThree4.toPresentation (0 : Fin 4) [()] = false := parity2_isThree4_word.2
  have hw' : emit parity2.toPresentation (0 : Fin 2) [()] =
      emit isThree4.toPresentation (0 : Fin 4) [()] := hw
  rw [h1, h2] at hw'
  exact absurd hw' (by decide)

end Examples

end OmegaCodex.Presentation
