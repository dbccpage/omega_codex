import Aleph.«0.0.2.1.0.PrimitiveDifference»
import Aleph.«1.2.0.0.47.TorsorAndOperations»

/-!
# Occurrence ladder: possible, occurred, witnessed, retained

A bounded reconciliation of exploratory readout results with read-only legacy
sources from 19L57G1 at commit `45bb09864f9b52ed5ecf66e977ca81f0ed623de7`
(`lean4/Derivation`). Each ported item names its source in its docstring or
in `docs/occurrence_ladder.md`; nothing is copied in bulk.

Ladder, with each arrow an obligation rather than a derivation:

  asserted difference -> irreflexive difference -> readout separation
  -> recorded occurrence -> retained observable consequence

* asserted -> irreflexive: ADMITTED (Omega countermodel
  `local_pair_does_not_force_irrefl`; here the readout conjunct pays for it).
* irreflexive -> readout separation: FORCED for possible witnessing, through
  the identity readout; ADMITTED for a bounded or cotransitive readout
  (per-pair weak decidability suffices; on `Prop` it is exactly weak excluded
  middle).
* readout separation -> recorded occurrence: UNDERIVABLE. Occurrence is a
  supplied `Occurred` predicate or a `record` step; readout-only runs record
  nothing.
* recorded -> retained observable consequence: the record persists by the
  event grammar; CURRENT separation (`ObservableNow`) persists only under an
  admitted guard, and the single-step guard is exactly
  separation-monotonicity. `ObservableNow` is present-day decodability of an
  old log, not event-time witnessing: a later reread can make an old event
  separable retroactively (`reread_makes_observable_retroactively`). The
  event-time notion is `WitnessedAt`, which reads the receipt stored when the
  event was recorded and is invariant under every later step.

Scope: this is a SUFFICIENT, EXPLICITLY ADMITTED witness schema. `EvModel`
supplies `Event`, `src`, `dst`, `Occurred` and `Q`, and `W` contains the
readout conjunct by definition, so `W_irrefl` is definitional. The negative
fixtures show that no field can be dropped *within this schema*; no lower
bound against an independent comparison class or cost measure is proved here.

The carrier "two" enters only as admitted `Event := Bool` or `P := Bool`.
The cost-two minima of the legacy `Minimality` files are a different notion
and are not used. Representing an occurrence as data does not establish that
any event happened; it marks where such evidence enters the formal system.
Core Lean only.
-/
set_option autoImplicit false

namespace OmegaCodex.OccurrenceLadder

open OmegaCodex.PrimitiveDifference
open OmegaCodex.TorsorAndOperations

universe u v w

/-! ## Section 1: Readout witnessing -/

def WitnessedBy {α : Type u} {O : Type v} (W : α → α → Prop) (Q : α → O) : Prop :=
  ∀ a b, W a b → Q a ≠ Q b

theorem irrefl_iff_witnessed_by_id {α : Type u} (W : α → α → Prop) :
    Irrefl W ↔ WitnessedBy W (id : α → α) :=
  irrefl_iff_soundness W

theorem witnessed_implies_irrefl {α : Type u} {O : Type v}
    {W : α → α → Prop} {Q : α → O} (h : WitnessedBy W Q) : Irrefl W :=
  fun x hx => h x x hx rfl

theorem constant_readout_witnesses_nothing {α : Type u} {O : Type v}
    (W : α → α → Prop) (o : O) (h : ∃ a b, W a b) :
    ¬ WitnessedBy W (fun _ => o) :=
  fun hw => let ⟨a, b, hab⟩ := h; hw a b hab rfl

/-- The observer-free criterion for POSSIBLE witnessing: the identity readout
supplies the constructive direction. It does not show that any readout operated. -/
theorem irrefl_iff_possibly_witnessed {α : Type u} (W : α → α → Prop) :
    Irrefl W ↔ ∃ (O : Type u) (Q : α → O), WitnessedBy W Q := by
  constructor
  · intro h
    exact ⟨α, id, (irrefl_iff_witnessed_by_id W).mp h⟩
  · intro ⟨_, _, h⟩
    exact witnessed_implies_irrefl h

/-- Renamed from `no_observer_free_criterion`: no predicate of `W` alone decides
witnessing uniformly in the readout. -/
theorem no_readout_uniform_criterion {α : Type u} (W : α → α → Prop)
    (hi : Irrefl W) (a b : α) (hab : W a b) :
    ¬ ∃ P : (α → α → Prop) → Prop,
      ∀ (O : Type u) (Q : α → O), P W ↔ WitnessedBy W Q := by
  intro ⟨P, hP⟩
  have h1 := (hP α id).mpr ((irrefl_iff_witnessed_by_id W).mp hi)
  have h2 := (hP PUnit (fun _ => PUnit.unit)).mp h1
  exact h2 a b hab rfl

theorem registerable_iff_ne {α : Type u} (a b : α) :
    (∃ (O : Type u) (Q : α → O), Q a ≠ Q b) ↔ a ≠ b := by
  constructor
  · intro ⟨_, Q, h⟩ he
    exact h (congrArg Q he)
  · intro h
    exact ⟨α, id, h⟩

/-- Every separated pair has a separating Boolean COARSENING `g ∘ Q`, given
decidable register equality. This is a postcomposition that loses information;
it does not say that `Q` factors through `Bool` (false whenever `Q` takes more
than two values on the pairs of interest). The coarsening is not canonical
(`bit_cuts_incomparable`). -/
theorem pair_has_separating_boolean_coarsening {α : Type u} {O : Type v}
    [DecidableEq O] (Q : α → O) {a b : α} (h : Q a ≠ Q b) :
    ∃ g : O → Bool, g (Q a) = true ∧ g (Q b) = false :=
  ⟨fun o => decide (o = Q a), by simp, by simp [Ne.symm h]⟩

def Tri (x y : Fin 3) : Prop := x ≠ y

instance (x y : Fin 3) : Decidable (Tri x y) := by unfold Tri; infer_instance

theorem triangle_needs_three : ¬ ∃ Q : Fin 3 → Bool, WitnessedBy Tri Q := by
  intro ⟨Q, h⟩
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  cases h0 : Q 0 <;> cases h1 : Q 1 <;> cases h2 : Q 2 <;> simp_all

def mergeA (x : Fin 3) : Bool := decide (x = 1)
def mergeB (x : Fin 3) : Bool := decide (x = 0)

/-- Two one-bit readouts separate the same pair `(0,1)` and neither factors
through the other: no canonical bit. (PrimitiveCats `no_phom_mergeA_mergeB`.) -/
theorem bit_cuts_incomparable :
    mergeA 0 ≠ mergeA 1 ∧ mergeB 0 ≠ mergeB 1 ∧
    (¬ ∃ g : Bool → Bool, ∀ x, g (mergeA x) = mergeB x) ∧
    (¬ ∃ g : Bool → Bool, ∀ x, g (mergeB x) = mergeA x) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro ⟨g, hg⟩
    have h0 := hg 0
    have h2 := hg 2
    simp [mergeA, mergeB] at h0 h2
    exact Bool.noConfusion (h0.symm.trans h2)
  · intro ⟨g, hg⟩
    have h1 := hg 1
    have h2 := hg 2
    simp [mergeA, mergeB] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)

theorem bit_register_on_prop_gives_wem
    (h : ∃ Q : Prop → Bool, Q True ≠ Q False) : ∀ p : Prop, ¬ p ∨ ¬ ¬ p := by
  intro p
  obtain ⟨Q, hQ⟩ := h
  match decEq (Q p) (Q True) with
  | isTrue he =>
    right
    intro np
    have hp : p = False := propext ⟨np, False.elim⟩
    rw [hp] at he
    exact hQ he.symm
  | isFalse hne =>
    left
    intro hp
    have : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
    exact hne (this ▸ rfl)

/-! ## Section 2: Readout apartness — symmetry, orientation loss, constructive cotransitivity -/

def Apart {α : Type u} {O : Type v} (Q : α → O) (a b : α) : Prop := Q a ≠ Q b

theorem apart_irrefl {α : Type u} {O : Type v} (Q : α → O) : Irrefl (Apart Q) :=
  fun _ h => h rfl

theorem apart_symm {α : Type u} {O : Type v} (Q : α → O) {a b : α} :
    Apart Q a b → Apart Q b a :=
  fun h he => h he.symm

def Oriented (x y : Bool) : Prop := x = false ∧ y = true

theorem oriented_not_a_readout :
    ¬ ∃ (O : Type) (Q : Bool → O), ∀ x y, Oriented x y ↔ Apart Q x y := by
  intro ⟨O, Q, hQ⟩
  have hft : Apart Q false true := (hQ false true).mp ⟨rfl, rfl⟩
  have htf : Oriented true false := (hQ true false).mpr (apart_symm Q hft)
  exact Bool.noConfusion htf.1

def Gap (x y : Fin 3) : Prop :=
  (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)

theorem gap_not_a_readout :
    ¬ ∃ (O : Type) (Q : Fin 3 → O), ∀ x y, Gap x y ↔ Apart Q x y := by
  intro ⟨O, Q, hQ⟩
  have n01 : ¬ Apart Q 0 1 := fun h => by
    rcases (hQ 0 1).mpr h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
  have n12 : ¬ Apart Q 1 2 := fun h => by
    rcases (hQ 1 2).mpr h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at *
  have a02 : Apart Q 0 2 := (hQ 0 2).mp (Or.inl ⟨rfl, rfl⟩)
  exact n01 fun e01 => n12 fun e12 => a02 (e01.trans e12)

/-- Weakest sufficient hypothesis: per-pair decidability of the APARTNESS
(weak excluded middle on `Q x = Q z`), not decidable equality on `O`. -/
theorem apart_isApart_of_ne_dec {α : Type u} {O : Type v} (Q : α → O)
    (hdec : ∀ x z : α, Apart Q x z ∨ ¬ Apart Q x z) : IsApart (Apart Q) where
  irrefl := apart_irrefl Q
  symm _ _ h := apart_symm Q h
  cotrans x y z hxy := by
    rcases hdec x z with h | h
    · exact Or.inl h
    · exact Or.inr fun hyz => h fun hxz => hxy (hxz.trans hyz.symm)

theorem apart_isApart_of_decEq {α : Type u} {O : Type v} [DecidableEq O]
    (Q : α → O) : IsApart (Apart Q) :=
  apart_isApart_of_ne_dec Q fun x z =>
    if h : Q x = Q z then Or.inr (fun hn => hn h) else Or.inl h

/-- PrimitiveCore `Located`, universe-polymorphic. -/
def Located {α : Type u} (r : α → α → Prop) : Prop :=
  ∃ f : α → α → Bool, ∀ x y, r x y ↔ f x y = true

theorem located_dec {α : Type u} {r : α → α → Prop} (h : Located r) (x y : α) :
    r x y ∨ ¬ r x y := by
  obtain ⟨f, hf⟩ := h
  cases e : f x y
  · exact Or.inr fun hr => by rw [(hf x y).mp hr] at e; cases e
  · exact Or.inl ((hf x y).mpr e)

theorem apart_isApart_of_located {α : Type u} {O : Type v} (Q : α → O)
    (h : Located (Apart Q)) : IsApart (Apart Q) :=
  apart_isApart_of_ne_dec Q (located_dec h)

theorem prop_ne_cotrans_iff_wem :
    (∀ x y z : Prop, x ≠ y → x ≠ z ∨ y ≠ z) ↔ ∀ p : Prop, ¬ p ∨ ¬ ¬ p := by
  constructor
  · intro h p
    have hTF : True ≠ False := fun e => e ▸ trivial
    rcases h True False p hTF with h1 | h2
    · exact Or.inl fun hp => h1 (propext ⟨fun _ => hp, fun _ => trivial⟩)
    · exact Or.inr fun np => h2 (propext ⟨False.elim, np⟩)
  · intro wem x y z hxy
    rcases wem (x = z) with h | h
    · exact Or.inl h
    · exact Or.inr fun hyz => h fun hxz => hxy (hxz.trans hyz.symm)

/-- The identity readout on `Prop` is a positive apartness exactly under WEM. -/
theorem id_readout_on_prop_isApart_iff_wem :
    IsApart (Apart (id : Prop → Prop)) ↔ ∀ p : Prop, ¬ p ∨ ¬ ¬ p :=
  ⟨fun h => prop_ne_cotrans_iff_wem.mp h.cotrans,
   fun w => ⟨apart_irrefl id, fun _ _ h => apart_symm id h, prop_ne_cotrans_iff_wem.mpr w⟩⟩

theorem bit_register_on_prop_gives_isApart
    (h : ∃ Q : Prop → Bool, Q True ≠ Q False) : IsApart (Apart (id : Prop → Prop)) :=
  id_readout_on_prop_isApart_iff_wem.mpr (bit_register_on_prop_gives_wem h)

/-! ## Section 3: The event model — possible / occurred / witnessed -/

structure EvModel (P : Type u) (R : Type v) where
  Event : Type w
  src : Event → P
  dst : Event → P
  Occurred : Event → Prop
  Q : P → R

/-- Witnessed difference: an occurred event from `a` to `b` whose endpoints the
readout separates. -/
def EvModel.W {P : Type u} {R : Type v} (M : EvModel.{u, v, w} P R) (a b : P) : Prop :=
  ∃ e, M.Occurred e ∧ M.src e = a ∧ M.dst e = b ∧ M.Q a ≠ M.Q b

theorem W_irrefl {P : Type u} {R : Type v} (M : EvModel.{u, v, w} P R) : Irrefl M.W :=
  fun _ ⟨_, _, _, _, h⟩ => h rfl

theorem W_witnessed_by_Q {P : Type u} {R : Type v} (M : EvModel.{u, v, w} P R) :
    WitnessedBy M.W M.Q :=
  fun _ _ ⟨_, _, _, _, h⟩ => h

/-- Occurrence identities live in `Event`; `W` is their propositional truncation.
No occurrence count is supplied by the relation. -/
theorem W_is_truncation {P : Type u} {R : Type v} (M : EvModel.{u, v, w} P R) (a b : P) :
    M.W a b ↔ Nonempty {e : M.Event // M.Occurred e ∧ M.src e = a ∧ M.dst e = b ∧ M.Q a ≠ M.Q b} :=
  ⟨fun ⟨e, h⟩ => ⟨⟨e, h⟩⟩, fun ⟨⟨e, h⟩⟩ => ⟨e, h⟩⟩

def noEvents : EvModel Bool Bool := ⟨Empty, Empty.elim, Empty.elim, Empty.elim, id⟩

/-- `a ≠ b` is statable while nothing is witnessed: stating inequality supplies
no event and no witnessing. -/
theorem ne_statable_without_events : (false ≠ true) ∧ ∀ a b, ¬ noEvents.W a b :=
  ⟨by decide, fun _ _ ⟨e, _⟩ => e.elim⟩

def possible : EvModel Bool Bool := ⟨Unit, fun _ => false, fun _ => true, fun _ => False, id⟩

/-- Readout separation without occurrence. -/
theorem possible_not_witnessed :
    (∃ e : possible.Event, possible.Q (possible.src e) ≠ possible.Q (possible.dst e)) ∧
    ¬ possible.W false true :=
  ⟨⟨(), by decide⟩, fun ⟨_, h, _⟩ => h⟩

def blind : EvModel Bool Unit := ⟨Unit, fun _ => false, fun _ => true, fun _ => True, fun _ => ()⟩

/-- Occurrence without readout separation. -/
theorem occurred_not_witnessed :
    (∃ e, blind.Occurred e ∧ blind.src e ≠ blind.dst e) ∧ ∀ a b, ¬ blind.W a b :=
  ⟨⟨(), trivial, by decide⟩, fun _ _ ⟨_, _, _, _, h⟩ => h rfl⟩

def oneEvent : EvModel Bool Bool := ⟨Unit, fun _ => false, fun _ => true, fun _ => True, id⟩

theorem occurred_witnessed : oneEvent.W false true :=
  ⟨(), trivial, rfl, rfl, by decide⟩

def selfEvent : EvModel Bool Bool := ⟨Unit, fun _ => false, fun _ => false, fun _ => True, id⟩

/-- Asserted and occurred, but not a difference: irreflexivity of `W` is bought
by the readout conjunct, not by the assertion. -/
theorem self_event_not_a_difference : selfEvent.Occurred () ∧ ¬ selfEvent.W false false :=
  ⟨trivial, W_irrefl selfEvent false⟩

def twoEvents : EvModel Bool Bool := ⟨Bool, fun _ => false, fun _ => true, fun _ => True, id⟩

theorem multiplicity_invisible_event :
    (∀ a b, oneEvent.W a b ↔ twoEvents.W a b) ∧
    ∃ e e' : twoEvents.Event, e ≠ e' ∧ twoEvents.Occurred e ∧ twoEvents.Occurred e' :=
  ⟨fun _ _ => ⟨fun ⟨_, h⟩ => ⟨false, h⟩, fun ⟨_, h⟩ => ⟨(), h⟩⟩,
   false, true, Bool.noConfusion, trivial, trivial⟩

/-- Orientation lives in the event (`src`/`dst`); the readout apartness is symmetric. -/
theorem orientation_lost_in_readout :
    oneEvent.W false true ∧ ¬ oneEvent.W true false ∧
    (Apart oneEvent.Q false true ↔ Apart oneEvent.Q true false) :=
  ⟨occurred_witnessed, fun ⟨_, _, h, _⟩ => Bool.noConfusion h,
   ⟨apart_symm _, apart_symm _⟩⟩

theorem forgotten_not_decodable {S : Type u} {D : Type v} {X : Type w}
    (describe : S → D) (datum : S → X) (s t : S)
    (hd : describe s = describe t) (hx : datum s ≠ datum t) :
    ¬ ∃ f : D → X, ∀ r, f (describe r) = datum r :=
  fun ⟨f, hf⟩ => hx ((hf s).symm.trans ((congrArg f hd).trans (hf t)))

def blindAt (o : Prop) : EvModel Bool Unit :=
  ⟨Unit, fun _ => false, fun _ => true, fun _ => o, fun _ => ()⟩

/-- Occurrence is not a function of `(W, Q)`: two models with the same `W` and
`Q` differ in whether the event occurred. -/
theorem occurrence_not_decodable_from_W_Q :
    ¬ ∃ f : (Bool → Bool → Prop) × (Bool → Unit) → Prop,
      ∀ o : Prop, f ((blindAt o).W, (blindAt o).Q) = o := by
  have hW : ∀ o a b, ¬ (blindAt o).W a b := fun _ _ _ ⟨_, _, _, _, h⟩ => h rfl
  refine forgotten_not_decodable (fun o : Prop => ((blindAt o).W, (blindAt o).Q)) (fun o => o)
    True False ?_ (fun e => e ▸ trivial)
  show ((blindAt True).W, (blindAt True).Q) = ((blindAt False).W, (blindAt False).Q)
  have : (blindAt True).W = (blindAt False).W :=
    funext fun a => funext fun b => propext ⟨fun h => (hW _ _ _ h).elim, fun h => (hW _ _ _ h).elim⟩
  rw [this]
  rfl

/-- Event `false` occurs; event `true` occurs iff `extra`. Both events run
from `false` to `true`, and the readout is `id`. -/
def occModel (extra : Prop) : EvModel Bool Bool :=
  ⟨Bool, fun _ => false, fun _ => true, fun e => e = false ∨ extra, id⟩

theorem occModel_W (extra : Prop) (a b : Bool) :
    (occModel extra).W a b ↔ a = false ∧ b = true :=
  ⟨fun ⟨_, _, hs, hd, _⟩ => ⟨hs.symm, hd.symm⟩,
   fun ⟨ha, hb⟩ => ⟨false, Or.inl rfl, ha.symm, hb.symm, by subst ha; subst hb; exact Bool.noConfusion⟩⟩

/-- Control for a SEPARATING readout: the same nonempty `W` and the same `Q`,
yet whether the second event occurred differs. Occurrence (and multiplicity) is
not a function of `(W, Q)` even when `W` is inhabited
(PrimDiff `multiplicity_invisible_to_presence`). -/
theorem second_occurrence_not_decodable_from_W_Q :
    (occModel False).W false true ∧
    (occModel False).W = (occModel True).W ∧
    (occModel False).Q = (occModel True).Q ∧
    ¬ (occModel False).Occurred true ∧ (occModel True).Occurred true ∧
    ¬ ∃ f : (Bool → Bool → Prop) × (Bool → Bool) → Prop,
      ∀ x : Prop, f ((occModel x).W, (occModel x).Q) = (occModel x).Occurred true := by
  have hW : (occModel False).W = (occModel True).W :=
    funext fun a => funext fun b => propext ((occModel_W _ a b).trans (occModel_W _ a b).symm)
  refine ⟨(occModel_W _ _ _).mpr ⟨rfl, rfl⟩, hW, rfl,
    fun h => h.elim Bool.noConfusion id, Or.inr trivial, ?_⟩
  refine forgotten_not_decodable (fun x : Prop => ((occModel x).W, (occModel x).Q))
    (fun x => (occModel x).Occurred true) True False ?_ ?_
  · show ((occModel True).W, (occModel True).Q) = ((occModel False).W, (occModel False).Q)
    rw [hW]; rfl
  · intro h
    have : (occModel False).Occurred true := h ▸ (Or.inr trivial : (occModel True).Occurred true)
    exact this.elim Bool.noConfusion id

/-! ## Section 4: Runs; occurrence as a recorded step; readout-only runs record nothing -/

def run {S : Type u} {E : Type v} (step : S → E → S) : S → List E → S
  | s, [] => s
  | s, e :: l => run step (step s e) l

theorem invariant_run_of_allowed {S : Type u} {E : Type v} (step : S → E → S)
    (Inv : S → Prop) (allowed : E → Prop)
    (h : ∀ s e, allowed e → Inv s → Inv (step s e)) :
    ∀ (l : List E) (s : S), (∀ e ∈ l, allowed e) → Inv s → Inv (run step s l)
  | [], _, _, hs => hs
  | e :: l, s, hl, hs =>
    invariant_run_of_allowed step Inv allowed h l (step s e)
      (fun e' he' => hl e' (List.Mem.tail _ he')) (h s e (hl e (List.Mem.head _)) hs)

theorem invariant_run {S : Type u} {E : Type v} (step : S → E → S) (Inv : S → Prop)
    (h : ∀ s e, Inv s → Inv (step s e)) :
    ∀ (l : List E) (s : S), Inv s → Inv (run step s l) :=
  fun l s hs =>
    invariant_run_of_allowed step Inv (fun _ => True) (fun s e _ => h s e) l s (fun _ _ => trivial) hs

/-- Frame lemma (GraphGenesis `replay_fixes_graph_of_all`, abstracted). -/
theorem proj_preserved_run {S : Type u} {E : Type v} {X : Type w} (step : S → E → S)
    (proj : S → X) (allowed : E → Prop)
    (h : ∀ s e, allowed e → proj (step s e) = proj s) :
    ∀ (l : List E) (s : S), (∀ e ∈ l, allowed e) → proj (run step s l) = proj s :=
  fun l s hl =>
    invariant_run_of_allowed step (fun t => proj t = proj s) allowed
      (fun t e he ht => (h t e he).trans ht) l s hl rfl

/-- Attempted vs accepted (TransitionAlphabet `Accepted`): the step changed the state. -/
def Accepted {S : Type u} {E : Type v} (step : S → E → S) (s : S) (e : E) : Prop :=
  step s e ≠ s

structure LogState (Ev : Type u) (P : Type v) (R : Type w) where
  log : List Ev
  Q : P → R

inductive LogEvent (Ev : Type u) (P : Type v) (R : Type w) where
  | record (e : Ev)
  | reread (Q' : P → R)

def logStep {Ev : Type u} {P : Type v} {R : Type w} (s : LogState Ev P R) :
    LogEvent Ev P R → LogState Ev P R
  | .record e => ⟨s.log ++ [e], s.Q⟩
  | .reread Q' => ⟨s.log, Q'⟩

def LogEvent.isReadout {Ev : Type u} {P : Type v} {R : Type w} : LogEvent Ev P R → Prop
  | .record _ => False
  | .reread _ => True

/-- Present-day decodability: some logged event's endpoints are separated by
the CURRENT readout `s.Q`. This is not event-time witnessing; see
`reread_makes_observable_retroactively` and `WitnessedAt`. -/
def ObservableNow {Ev : Type u} {P : Type v} {R : Type w} (src dst : Ev → P)
    (s : LogState Ev P R) (a b : P) : Prop :=
  ∃ e, e ∈ s.log ∧ src e = a ∧ dst e = b ∧ s.Q a ≠ s.Q b

def toEvModel {Ev : Type u} {P : Type v} {R : Type w} (src dst : Ev → P)
    (s : LogState Ev P R) : EvModel P R :=
  ⟨Ev, src, dst, (· ∈ s.log), s.Q⟩

theorem observableNow_iff_W {Ev : Type u} {P : Type v} {R : Type w} (src dst : Ev → P)
    (s : LogState Ev P R) (a b : P) :
    ObservableNow src dst s a b ↔ (toEvModel src dst s).W a b :=
  Iff.rfl

/-- Readout-only runs cannot make anything occur. -/
theorem readout_only_run_records_nothing {Ev : Type u} {P : Type v} {R : Type w}
    (l : List (LogEvent Ev P R)) (hl : ∀ e ∈ l, e.isReadout) (s : LogState Ev P R) :
    (run logStep s l).log = s.log :=
  proj_preserved_run logStep LogState.log LogEvent.isReadout
    (fun _ e he => by cases e with
      | record _ => exact nomatch he
      | reread _ => rfl) l s hl

theorem record_accepted {Ev : Type u} {P : Type v} {R : Type w} (s : LogState Ev P R) (e : Ev) :
    Accepted logStep s (.record e) := by
  intro h
  have := congrArg (fun t => t.log.length) h
  simp only [logStep, List.length_append, List.length_singleton] at this
  exact Nat.succ_ne_self _ this

/-- An event in the history that changed nothing: rereading with the same readout. -/
theorem reread_same_inert {Ev : Type u} {P : Type v} {R : Type w} (s : LogState Ev P R) :
    ¬ Accepted logStep s (.reread s.Q) :=
  fun h => h rfl

/-- The record persists by grammar: no constructor deletes from the log. -/
theorem log_mem_persists {Ev : Type u} {P : Type v} {R : Type w} (s : LogState Ev P R) (e : Ev)
    (he : e ∈ s.log) (l : List (LogEvent Ev P R)) : e ∈ (run logStep s l).log :=
  invariant_run logStep (fun t => e ∈ t.log)
    (fun t ev h => by cases ev with
      | record _ => exact List.mem_append_left _ h
      | reread _ => exact h) l s he

/-- Repetition: a new record (log grows), no new content (same `ObservableNow`). -/
theorem repetition_new_record_same_observable {Ev : Type u} {P : Type v} {R : Type w}
    (src dst : Ev → P) (s : LogState Ev P R) (e : Ev) :
    (∀ a b, ObservableNow src dst (run logStep s [.record e, .record e]) a b ↔
      ObservableNow src dst (run logStep s [.record e]) a b) ∧
    run logStep s [.record e, .record e] ≠ run logStep s [.record e] := by
  constructor
  · intro a b
    constructor
    · intro ⟨e', he', hs, hd, hQ⟩
      refine ⟨e', ?_, hs, hd, hQ⟩
      simp only [run, logStep, List.mem_append, List.mem_singleton] at he' ⊢
      rcases he' with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · intro ⟨e', he', hs, hd, hQ⟩
      refine ⟨e', ?_, hs, hd, hQ⟩
      simp only [run, logStep, List.mem_append, List.mem_singleton] at he' ⊢
      rcases he' with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
  · intro h
    have := congrArg (fun t => t.log.length) h
    simp [run, logStep] at this

/-! ## Section 5: Retention after a subsequent transition -/

/-- Exact single-step condition: every currently observable pair stays observable
after a readout update iff the update is separation-monotone on the logged
pairs. This is persistence of current separation, not of a past observation. -/
theorem observable_retained_under_reread_iff {Ev : Type u} {P : Type v} {R : Type w}
    (src dst : Ev → P) (s : LogState Ev P R) (Q' : P → R) :
    (∀ a b, ObservableNow src dst s a b → ObservableNow src dst (logStep s (.reread Q')) a b) ↔
    (∀ e ∈ s.log, s.Q (src e) ≠ s.Q (dst e) → Q' (src e) ≠ Q' (dst e)) := by
  constructor
  · intro h e he hsep
    obtain ⟨_, _, _, _, hQ'⟩ := h (src e) (dst e) ⟨e, he, rfl, rfl, hsep⟩
    exact hQ'
  · intro h a b ⟨e, he, hs, hd, hab⟩
    subst hs; subst hd
    exact ⟨e, he, rfl, rfl, h e he hab⟩

def srcU : Unit → Bool := fun _ => false
def dstU : Unit → Bool := fun _ => true
def separatedState : LogState Unit Bool Bool := ⟨[()], id⟩

/-- Record persists, current separation lost: an accepted later readout update keeps the
event in the log and erases `Q a ≠ Q b`. -/
theorem record_persists_observable_lost :
    ObservableNow srcU dstU separatedState false true ∧
    Accepted logStep separatedState (.reread fun _ => false) ∧
    () ∈ (logStep separatedState (.reread fun _ => false)).log ∧
    ¬ ObservableNow srcU dstU (logStep separatedState (.reread fun _ => false)) false true := by
  refine ⟨⟨(), List.Mem.head _, rfl, rfl, by decide⟩, ?_, List.Mem.head _, fun ⟨_, _, _, _, h⟩ => h rfl⟩
  intro h
  have := congrArg (fun t => t.Q true) h
  simp [logStep, separatedState] at this

/-- Guard: the new readout keeps every logged pair that the old one separated. -/
def sepMono {Ev : Type u} {P : Type v} {R : Type w} [DecidableEq R] (src dst : Ev → P)
    (s : LogState Ev P R) (Q' : P → R) : Bool :=
  s.log.all fun e => decide (s.Q (src e) = s.Q (dst e)) || !decide (Q' (src e) = Q' (dst e))

def guardedStep {Ev : Type u} {P : Type v} {R : Type w} [DecidableEq R] (src dst : Ev → P)
    (s : LogState Ev P R) : LogEvent Ev P R → LogState Ev P R
  | .record e => logStep s (.record e)
  | .reread Q' => if sepMono src dst s Q' then logStep s (.reread Q') else s

/-- Retention of current separation after every subsequent transition is bought
by the guard. -/
theorem guarded_run_retains_observable {Ev : Type u} {P : Type v} {R : Type w} [DecidableEq R]
    (src dst : Ev → P) (s : LogState Ev P R) (a b : P) (h : ObservableNow src dst s a b)
    (l : List (LogEvent Ev P R)) : ObservableNow src dst (run (guardedStep src dst) s l) a b := by
  refine invariant_run (guardedStep src dst) (fun t => ObservableNow src dst t a b) ?_ l s h
  intro t ev ⟨e, he, hs, hd, hab⟩
  cases ev with
  | record e' => exact ⟨e, List.mem_append_left _ he, hs, hd, hab⟩
  | reread Q' =>
    simp only [guardedStep]
    split
    · rename_i hg
      have hall := List.all_eq_true.mp hg e he
      subst hs; subst hd
      refine ⟨e, he, rfl, rfl, ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hall
      rcases hall with h1 | h1
      · exact (hab h1).elim
      · exact h1
    · exact ⟨e, he, hs, hd, hab⟩

/-- Stability by absorption is not retention: the constant step makes every
property trace-stable, and nothing is witnessed. -/
theorem absorbing_stable_retains_nothing :
    (∀ l : List (LogEvent Unit Bool Bool),
      run (fun t _ => t) (⟨[], id⟩ : LogState Unit Bool Bool) l = ⟨[], id⟩) ∧
    ∀ a b, ¬ ObservableNow srcU dstU (⟨[], id⟩ : LogState Unit Bool Bool) a b := by
  refine ⟨?_, fun _ _ ⟨_, h, _⟩ => nomatch h⟩
  intro l
  induction l with
  | nil => rfl
  | cons e l ih => exact ih

/-! ## Section 6: Present-day decodability versus event-time receipts -/

/-- Countermodel (review of PR #20): an old event that was not separable when
recorded becomes `ObservableNow` after a later reread, with no new occurrence. -/
theorem reread_makes_observable_retroactively :
    ¬ ObservableNow srcU dstU (⟨[()], fun _ => false⟩ : LogState Unit Bool Bool) false true ∧
    ObservableNow srcU dstU
      (logStep (⟨[()], fun _ => false⟩ : LogState Unit Bool Bool) (.reread id)) false true ∧
    (logStep (⟨[()], fun _ => false⟩ : LogState Unit Bool Bool) (.reread id)).log = [()] :=
  ⟨fun ⟨_, _, _, _, h⟩ => h rfl, ⟨(), List.Mem.head _, rfl, rfl, by decide⟩, rfl⟩

/-- An event-time receipt: the event together with the readout in force when it
was recorded. Still a formal record; it does not show that anything physical
was performed. -/
structure Receipt (Ev : Type u) (P : Type v) (R : Type w) where
  ev : Ev
  q : P → R

structure ReceiptState (Ev : Type u) (P : Type v) (R : Type w) where
  receipts : List (Receipt Ev P R)
  Q : P → R

def receiptStep {Ev : Type u} {P : Type v} {R : Type w} (s : ReceiptState Ev P R) :
    LogEvent Ev P R → ReceiptState Ev P R
  | .record e => ⟨s.receipts ++ [⟨e, s.Q⟩], s.Q⟩
  | .reread Q' => ⟨s.receipts, Q'⟩

/-- Forget the stored readouts: the plain log of the same history. -/
def ReceiptState.toLog {Ev : Type u} {P : Type v} {R : Type w} (s : ReceiptState Ev P R) :
    LogState Ev P R :=
  ⟨s.receipts.map Receipt.ev, s.Q⟩

theorem toLog_step {Ev : Type u} {P : Type v} {R : Type w} (s : ReceiptState Ev P R)
    (ev : LogEvent Ev P R) : (receiptStep s ev).toLog = logStep s.toLog ev := by
  cases ev <;> simp [receiptStep, logStep, ReceiptState.toLog]

/-- Event-time witnessing: some recorded event's endpoints were separated by the
readout in force at its recording. -/
def WitnessedAt {Ev : Type u} {P : Type v} {R : Type w} (src dst : Ev → P)
    (s : ReceiptState Ev P R) (a b : P) : Prop :=
  ∃ r, r ∈ s.receipts ∧ src r.ev = a ∧ dst r.ev = b ∧ r.q a ≠ r.q b

/-- Event-time witnessing is retained after EVERY later transition, by grammar:
receipts are only appended and never re-evaluated. No guard is needed, which is
exactly why it says nothing about what is separable now. -/
theorem witnessedAt_persists {Ev : Type u} {P : Type v} {R : Type w} (src dst : Ev → P)
    (s : ReceiptState Ev P R) (a b : P) (h : WitnessedAt src dst s a b)
    (l : List (LogEvent Ev P R)) : WitnessedAt src dst (run receiptStep s l) a b := by
  refine invariant_run receiptStep (fun t => WitnessedAt src dst t a b) ?_ l s h
  intro t ev ⟨r, hr, hs, hd, hq⟩
  cases ev with
  | record _ => exact ⟨r, List.mem_append_left _ hr, hs, hd, hq⟩
  | reread _ => exact ⟨r, hr, hs, hd, hq⟩

/-- Recording under the current readout: the new receipt witnesses its pair iff
the readout in force separates it at that moment. -/
theorem record_witnessedAt_iff {Ev : Type u} {P : Type v} {R : Type w} (src dst : Ev → P)
    (s : ReceiptState Ev P R) (e : Ev) (hfresh : ∀ a b, ¬ WitnessedAt src dst s a b) :
    WitnessedAt src dst (receiptStep s (.record e)) (src e) (dst e) ↔
      s.Q (src e) ≠ s.Q (dst e) := by
  constructor
  · intro ⟨r, hr, hs, hd, hq⟩
    simp only [receiptStep, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr
    · exact (hfresh _ _ ⟨r, hr, hs, hd, hq⟩).elim
    · subst hr; exact hq
  · intro h
    exact ⟨⟨e, s.Q⟩, List.mem_append_right _ (List.Mem.head _), rfl, rfl, h⟩

/-- The two notions come apart in both directions on one history:
record under a blind readout, then reread with `id`. Observable now, never
witnessed at its time; and (`record_persists_observable_lost` lifted) witnessed
at its time, no longer observable. -/
theorem observableNow_ne_witnessedAt :
    let s₀ : ReceiptState Unit Bool Bool := ⟨[], fun _ => false⟩
    let s₁ := run receiptStep s₀ [.record (), .reread id]
    ObservableNow srcU dstU s₁.toLog false true ∧ ¬ WitnessedAt srcU dstU s₁ false true := by
  refine ⟨⟨(), List.Mem.head _, rfl, rfl, by decide⟩, ?_⟩
  intro ⟨r, hr, _, _, hq⟩
  simp [run, receiptStep] at hr
  subst hr
  exact hq rfl

theorem witnessedAt_ne_observableNow :
    let s₀ : ReceiptState Unit Bool Bool := ⟨[], id⟩
    let s₁ := run receiptStep s₀ [.record (), .reread fun _ => false]
    WitnessedAt srcU dstU s₁ false true ∧ ¬ ObservableNow srcU dstU s₁.toLog false true :=
  ⟨⟨⟨(), id⟩, List.Mem.head _, rfl, rfl, by decide⟩, fun ⟨_, _, _, _, h⟩ => h rfl⟩

end OmegaCodex.OccurrenceLadder
