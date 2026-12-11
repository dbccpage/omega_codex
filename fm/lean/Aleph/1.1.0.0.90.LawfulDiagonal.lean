import InternalMetatheory

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LawfulDiagonal.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Support-lawful diagonal over the InternalMetatheory World

Core-only reconstruction of the second half of the legacy file
`research/two_theorems/lean/ResearchTwoTheorems/Diagonal.lean` of repository `19L57G1`, revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b` (a prior copy is kept in this repository at
`research/recovered_sources/external_sources/19L57G1/research/two_theorems/lean/ResearchTwoTheorems/Diagonal.lean`).
The declarations are rebuilt on the root-library carriers `OmegaCodex.InternalMetatheory.World`,
`Event`, `step`, `supp`, `genesis`.

Layer: structural obstruction. It states which world functions can differ in represented support
from a list of coded evaluators, and that this is possible exactly when the catalogue contains no
function that agrees with the declared `step` in support. It makes no claim about computability,
about the open denotational bridge, or about physics.

Carried: `Lawful` (support agreement with `step`), `indexWorld`, `opDiag`,
`tower_persists_operational`, `opDiag_not_lawful`, `lawful_escape_iff`, `lawful_no_escape`, and the
requested lemma `diagEvent_supp_agrees_with_step` (the diagonal event of
`InternalMetatheory.tower_persists` agrees in `supp` with `step` at `(genesis, note 0)`).

Support-visible strengthening: the witness `diagEvent` of `InternalMetatheory.tower_persists` is
built by changing only the inert `notes` field of the world; the lemma
`diagEvent_supp_agrees_with_step` states only that its `supp` at `(genesis, note 0)` equals that
of `step` there, and says nothing about the codes of the list (for a code whose result differs in
support from `step`, `diagEvent` differs from it in support too). `tower_persists_operational` is
the statement whose witness `opDiag` differs in `supp` from every coded evaluator. The
corresponding text of DER-17 was corrected for this in wave 1.

Admissions, named where used: `Lawful` is defined with the chosen readout `supp` (support
agreement with the declared transition `step` is a definition, not derived); `indexWorld i` is the
chosen carrier `data = List.range i` on `genesis`; the code type `C` and the evaluators
`ev : C -> World -> Event -> World` are supplied; the datum `0` appended by `opDiag` is a chosen
value. Layer admission key: `S0_lean_core_host`.

Differences from the legacy statement: `opDiag_not_lawful` is strengthened, it holds for every code
list including the empty one (the legacy needs a code at index 0; for the empty list `opDiag` is the
identity on worlds, which is not lawful because `step` admits a token). `indexWorld` is built on
`genesis` instead of a legacy record. `lawful_no_escape` keeps the hypothesis `hcode` and `hlaw`, both
used. The legacy `step_note_data` is kept as a helper only.

Negative fixtures: `lawful_escape_needs_unlawful_catalogue` (a catalogue with a lawful code is not
escaped by any lawful function, and a catalogue without one is: the iff is not vacuous),
`unlawful_code_can_be_escaped` (dropping the hypothesis `hcode` of `lawful_no_escape` makes its
conclusion false), `opDiag_escapes_step_catalogue` (dropping `hlaw` makes it false: the unlawful
`opDiag` escapes the catalogue `[step]`).

Not carried: `no_closed_self_interpreter`, `no_closed_self_interpreter_fin`, `diag_not_member`,
`diag_known_witness`, `diag_unknown_witness`, `membership_vs_knowledge` (DUPLICATE_CITED:
`InternalMetatheory.diagonal_non_exhaustion`, DER-17; they also need the legacy `Institution`
carriers which Omega does not have). `WitnessedDifference.DiagonalFlip` is not imported: the
support difference of `opDiag` is a difference at one world index, a pointwise equality of lengths
closed by `Nat.succ_ne_self`, whereas `diagFlip_ne_row` and `no_onto_family` concern equality of
whole rows; no step of this module has that shape. The open denotational bridge stays OPEN.
-/

namespace WitnessedDifference.LawfulDiagonal

open OmegaCodex.InternalMetatheory

/-- Lawful on the represented support: agreement of `supp` with the declared `step` everywhere. -/
def Lawful (f : World -> Event -> World) : Prop :=
  ∀ w e, supp (f w e) = supp (step w e)

/-- The world with datum list `List.range i` and everything else as in `genesis`. -/
def indexWorld (i : Nat) : World := { genesis with data := List.range i }

/-- A diagonal over unrestricted world functions: at a world whose data length indexes a code, it
runs that code and appends the datum `0` under the event. -/
def opDiag {C : Type} (cs : List C) (ev : C -> World -> Event -> World)
    (w : World) (e : Event) : World :=
  match cs[w.data.length]? with
  | none => w
  | some c => { ev c w e with data := (ev c w e).data ++ [0] }

/-- Helper: the data length of `indexWorld i`. -/
theorem indexWorld_len (i : Nat) : (indexWorld i).data.length = i :=
  List.length_range

/-- Helper: `step` keeps the data under a note. -/
theorem step_note_data (w : World) (n : Nat) : (step w (.note n)).data = w.data := rfl

/-- Helper: `step` itself is lawful. -/
theorem step_lawful : Lawful step := fun _ _ => rfl

/-- Where a code sits at the world's index, `opDiag` has one more datum than that code's result. -/
theorem opDiag_data_length {C : Type} (cs : List C) (ev : C -> World -> Event -> World)
    (w : World) (e : Event) (c : C) (h : cs[w.data.length]? = some c) :
    (opDiag cs ev w e).data.length = (ev c w e).data.length + 1 := by
  simp only [opDiag, h, List.length_append, List.length_cons, List.length_nil]

/-- The diagonal event of `InternalMetatheory.tower_persists` agrees in `supp` with `step` at
`(genesis, note 0)`. The lemma compares `diagEvent` with `step` only; it states nothing about
the codes of the list. -/
theorem diagEvent_supp_agrees_with_step {C : Type} (cs : List C)
    (ev : C -> World -> Event -> World) :
    supp (diagEvent cs ev genesis (.note 0)) = supp (step genesis (.note 0)) := rfl

/-- `opDiag` differs in `supp` from every coded evaluator at some world and event. -/
theorem opDiag_escapes {C : Type} (cs : List C) (ev : C -> World -> Event -> World) :
    ∀ c ∈ cs, ∃ w e, supp (opDiag cs ev w e) ≠ supp (ev c w e) := by
  intro c hc
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  have hix : cs[(indexWorld i).data.length]? = some c := by
    rw [indexWorld_len]; exact hi
  refine ⟨indexWorld i, .note 0, fun h => ?_⟩
  have hlen := congrArg (fun s : Supp => s.data.length) h
  have hsucc := opDiag_data_length cs ev (indexWorld i) (.note 0) c hix
  simp only [supp] at hlen
  omega

/-- Support-visible strengthening of `tower_persists`: for every list of coded evaluators there
is a world function differing in `supp` from each coded one at some world and event. -/
theorem tower_persists_operational {C : Type} (cs : List C)
    (ev : C -> World -> Event -> World) :
    ∃ f : World -> Event -> World, ∀ c ∈ cs, ∃ w e, supp (f w e) ≠ supp (ev c w e) :=
  ⟨opDiag cs ev, opDiag_escapes cs ev⟩

/-- The diagonal `opDiag` is not lawful, for every code list and evaluator. -/
theorem opDiag_not_lawful {C : Type} (cs : List C) (ev : C -> World -> Event -> World) :
    ¬ Lawful (opDiag cs ev) := by
  intro h
  cases cs with
  | nil =>
    have h1 := h genesis (.admitTok 0)
    simp only [opDiag, supp, step, genesis] at h1
    cases h1
  | cons c rest =>
    have hix : (c :: rest)[(indexWorld 0).data.length]? = some c := by
      rw [indexWorld_len]; rfl
    have hlen := congrArg (fun s : Supp => s.data.length) (h (indexWorld 0) (.note 0))
    have hsucc := opDiag_data_length (c :: rest) ev (indexWorld 0) (.note 0) c hix
    simp only [supp] at hlen
    rw [step_note_data, indexWorld_len] at hlen
    omega

/-- A support-lawful function escapes a catalogue exactly when no code in it is lawful at
every world and event (right to left the witness is `step`). -/
theorem lawful_escape_iff {C : Type} (cs : List C) (ev : C -> World -> Event -> World) :
    (∃ f, Lawful f ∧ ∀ c ∈ cs, ∃ w e, supp (f w e) ≠ supp (ev c w e)) ↔
      (∀ c ∈ cs, ∃ w e, supp (ev c w e) ≠ supp (step w e)) := by
  constructor
  · intro ⟨f, hlaw, h⟩ c hc
    obtain ⟨w, e, hdf⟩ := h c hc
    exact ⟨w, e, fun hsame => hdf (Eq.trans (hlaw w e) hsame.symm)⟩
  · intro h
    refine ⟨step, step_lawful, fun c hc => ?_⟩
    obtain ⟨w, e, hdf⟩ := h c hc
    exact ⟨w, e, fun hsame => hdf hsame.symm⟩

/-- One lawful code in the catalogue closes escape for every lawful function. -/
theorem lawful_no_escape {C : Type} (cs : List C) (ev : C -> World -> Event -> World)
    {c0 : C} (hc : c0 ∈ cs) (hcode : Lawful (ev c0)) (f : World -> Event -> World)
    (hlaw : Lawful f) :
    ¬ ∀ c ∈ cs, ∃ w e, supp (f w e) ≠ supp (ev c w e) := by
  intro h
  obtain ⟨w, e, hdf⟩ := h c0 hc
  exact hdf (Eq.trans (hlaw w e) (hcode w e).symm)

/-- Fixture: the catalogue `[()]` with code `step` is not escaped by a lawful function, while the
catalogue whose code is the constant function at `genesis` is. -/
theorem lawful_escape_needs_unlawful_catalogue :
    (¬ ∃ f, Lawful f ∧ ∀ c ∈ [()], ∃ w e,
        supp (f w e) ≠ supp ((fun (_ : Unit) => step) c w e)) ∧
    (∃ f, Lawful f ∧ ∀ c ∈ [()], ∃ w e,
        supp (f w e) ≠ supp ((fun (_ : Unit) (_ : World) (_ : Event) => genesis) c w e)) := by
  refine ⟨fun ⟨f, hlaw, h⟩ => ?_, ?_⟩
  · exact lawful_no_escape [()] (fun _ => step) (List.mem_singleton_self ()) step_lawful f hlaw h
  · refine (lawful_escape_iff [()] (fun _ _ _ => genesis)).mpr ?_
    intro c _
    exact ⟨genesis, .admitTok 0, by decide⟩

/-- Fixture: without `hcode`, escape can hold: the code is not lawful. -/
theorem unlawful_code_can_be_escaped :
    ∃ f, Lawful f ∧ ∀ c ∈ [()], ∃ w e,
      supp (f w e) ≠ supp ((fun (_ : Unit) (_ : World) (_ : Event) => genesis) c w e) :=
  lawful_escape_needs_unlawful_catalogue.2

/-- Fixture: without `hlaw`, escape from the catalogue `[step]` holds: `opDiag` is not lawful. -/
theorem opDiag_escapes_step_catalogue :
    (∀ c ∈ [()], ∃ w e,
      supp (opDiag [()] (fun _ => step) w e) ≠ supp ((fun (_ : Unit) => step) c w e)) ∧
    ¬ Lawful (opDiag [()] (fun _ => step)) :=
  ⟨opDiag_escapes _ _, opDiag_not_lawful _ _⟩

end WitnessedDifference.LawfulDiagonal
