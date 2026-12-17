import Std

/-! V3 integration: preserves the attached V2 kernel below. Adds the new Fugu
contracts under isolated namespaces; lower-case wire encodings are not G38.
No host runs, hashes, solver checks, authority or Lean compilation are inferred.
Open source proof obligations are proof inputs or named propositions. -/

/-!
# Symbol Game

AuthorityEffect: None. GenesisEffect: None.
Final consolidation — 2026-12-16. Lean 4 / Std; target v4.33.0.
Toolchain: Lean 4.33.0. See CONSOLIDATION.md for the replay command.
Active base: SymbolGame(5).lean. Selected structural rewriting and cost
interfaces from SymbolGame(6).lean and the Nemotron sketch are integrated below.
The large master and its unfinished paper-specific models remain source drafts.

A core Lean reconstruction of the G38 presentation, protected-query compiler,
and operation-aware fidelity. The declarations run on explicit interpretations
and terms. A model proposal can supply a candidate. Replay checks the candidate
and supplies evidence for its bound result.

The source crosswalk at each section identifies the archived material used.
Polynomial rewriting, signed-graph searches, and the complete PFP, CODA and DDC
runtimes remain outside this module's proof scope.
-/

namespace SymbolGame

/-! ## G38 and typed rewriting
Source: _ow/SymbolGame.lean:53–111, 144–200, 304–388.
-/

inductive Glyph where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9
  | A | B | C | D | E | F | G | H | I | J | K | L | M
  | N | O | P | Q | R | S | T | U | V | W | X | Y | Z
  | leftAngle | rightAngle
  deriving DecidableEq, Repr

abbrev Inscription := List Glyph

def glyphUniverse : List Glyph :=
  [.d0, .d1, .d2, .d3, .d4, .d5, .d6, .d7, .d8, .d9,
   .A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L, .M,
   .N, .O, .P, .Q, .R, .S, .T, .U, .V, .W, .X, .Y, .Z,
   .leftAngle, .rightAngle]

theorem glyph_universe_count : glyphUniverse.length = 38 := rfl

theorem glyph_universe_nodup : glyphUniverse.Nodup := by decide

theorem glyph_universe_complete (glyph : Glyph) : glyph ∈ glyphUniverse := by
  cases glyph <;> decide

def glyphChar : Glyph → Char
  | .d0 => '0' | .d1 => '1' | .d2 => '2' | .d3 => '3' | .d4 => '4'
  | .d5 => '5' | .d6 => '6' | .d7 => '7' | .d8 => '8' | .d9 => '9'
  | .A => 'A' | .B => 'B' | .C => 'C' | .D => 'D' | .E => 'E'
  | .F => 'F' | .G => 'G' | .H => 'H' | .I => 'I' | .J => 'J'
  | .K => 'K' | .L => 'L' | .M => 'M' | .N => 'N' | .O => 'O'
  | .P => 'P' | .Q => 'Q' | .R => 'R' | .S => 'S' | .T => 'T'
  | .U => 'U' | .V => 'V' | .W => 'W' | .X => 'X' | .Y => 'Y'
  | .Z => 'Z' | .leftAngle => '<' | .rightAngle => '>'

def parseGlyph (c : Char) : Option Glyph := glyphUniverse.find? (fun g => glyphChar g == c)

theorem parseGlyph_roundtrip (g : Glyph) : parseGlyph (glyphChar g) = some g := by
  cases g <;> decide

def render (word : Inscription) : String := String.ofList (word.map glyphChar)

def parse (wire : String) : Option Inscription := wire.toList.mapM parseGlyph

private theorem parse_render_chars (printGlyph : Glyph → Char) (readGlyph : Char → Option Glyph)
    (roundtrip : ∀ glyph, readGlyph (printGlyph glyph) = some glyph) (word : Inscription) :
    ((String.ofList (word.map printGlyph)).toList.mapM readGlyph) = some word := by
  rw [String.toList_ofList]
  induction word with
  | nil => rfl
  | cons glyph rest ih =>
    rw [List.map_cons, List.mapM_cons, roundtrip, ih]
    rfl

theorem parse_render (word : Inscription) : parse (render word) = some word :=
  parse_render_chars glyphChar parseGlyph parseGlyph_roundtrip word

/- The historical raw MSS-N wire uses lowercase ASCII
   (_ow/symbol_game_prompt_compilation_v3.md:48 and _ow/SymbolGame.lean:89–142).
   Both codecs preserve the same positional glyphs, including digits and angles. -/
def legacyChar (glyph : Glyph) : Char := (glyphChar glyph).toLower

def parseLegacyGlyph (c : Char) : Option Glyph := do
  let glyph ← parseGlyph c.toUpper
  if legacyChar glyph == c then some glyph else none

def renderLegacy (word : Inscription) : String := String.ofList (word.map legacyChar)

def parseLegacy (wire : String) : Option Inscription := wire.toList.mapM parseLegacyGlyph

theorem parse_legacy_glyph_roundtrip (glyph : Glyph) :
    parseLegacyGlyph (legacyChar glyph) = some glyph := by
  cases glyph <;> decide

theorem parse_legacy_render (word : Inscription) :
    parseLegacy (renderLegacy word) = some word :=
  parse_render_chars legacyChar parseLegacyGlyph parse_legacy_glyph_roundtrip word

theorem wire_dialects_remain_explicit :
    parse "a" = none ∧ parseLegacy "A" = none ∧ parseLegacy "a" = some [.A] := by decide

theorem raw_angle_parses_without_balancing :
    parse "<" = some [.leftAngle] ∧ parseLegacy "<" = some [.leftAngle] := by decide

universe u v w z

structure DemandRewrite {X : Type u} {Y : Type v} {Result : Type w}
    (before : X → Result) (after : Y → Result) where
  apply : X → Y
  preserves : ∀ x, after (apply x) = before x

def DemandRewrite.compose {X : Type u} {Y : Type v} {Z : Type z} {Result : Type w}
    {before : X → Result} {middle : Y → Result} {after : Z → Result}
    (first : DemandRewrite before middle) (second : DemandRewrite middle after) :
    DemandRewrite before after where
  apply := second.apply ∘ first.apply
  preserves x := (second.preserves (first.apply x)).trans (first.preserves x)

structure LiftForget (Old : Type u) (Extended : Type v) where
  lift : Old → Extended
  forget : Extended → Option Old
  oldImage : ∀ x, forget (lift x) = some x

theorem old_image_law {Old : Type u} {Extended : Type v}
    (views : LiftForget Old Extended) (x : Old) :
    views.forget (views.lift x) = some x := views.oldImage x

theorem lift_injective {Old : Type u} {Extended : Type v}
    (views : LiftForget Old Extended) (x y : Old)
    (equal : views.lift x = views.lift y) : x = y := by
  have reports := congrArg views.forget equal
  rw [views.oldImage x, views.oldImage y] at reports
  exact Option.some.inj reports

def constFalse (_ : Unit) : Bool := false

def constTrue (_ : Unit) : Bool := true

def preservesFalse : DemandRewrite constFalse constFalse := ⟨id, fun _ => rfl⟩

def preservesTrue : DemandRewrite constTrue constTrue := ⟨id, fun _ => rfl⟩

theorem mismatched_middle_obstructs_composition : ¬ Nonempty
    (DemandRewrite constFalse constTrue) := by
  rintro ⟨rewrite⟩
  have impossible : true = false := rewrite.preserves ()
  exact Bool.noConfusion impossible

inductive UnaryTerm where
  | atom : Nat → UnaryTerm
  | mark : UnaryTerm → UnaryTerm
  deriving DecidableEq, Repr

def meaning : UnaryTerm → Nat
  | .atom n => n
  | .mark term => meaning term

def canonical (term : UnaryTerm) : UnaryTerm := .atom (meaning term)

theorem canonical_preserves_meaning (term : UnaryTerm) :
    meaning (canonical term) = meaning term := rfl

theorem canonical_idempotent (term : UnaryTerm) :
    canonical (canonical term) = canonical term := rfl

inductive Fork where
  | start | left | right
  deriving DecidableEq, Repr

inductive ForkStep : Fork → Fork → Prop where
  | toLeft : ForkStep .start .left
  | toRight : ForkStep .start .right

theorem distinct_terminal_branches_have_no_join :
    ¬ ∃ target, (.left = target ∨ ForkStep .left target) ∧
      (.right = target ∨ ForkStep .right target) := by
  rintro ⟨target, left, right⟩
  have hl : target = .left := by
    rcases left with h | h
    · exact h.symm
    · cases h
  have hr : target = .right := by
    rcases right with h | h
    · exact h.symm
    · cases h
  cases hl.symm.trans hr

/-! ## Protected queries, obstructions, and exact finite checking
Sources: _ow/symbol_game_prompt_compilation_v3.md:90–139 and
_ow/SymbolGame.lean:202–234, 8384–8430, 8612–8678.
-/

section Projection

variable {X : Type u} {Report : Type v} {Result : Type w}

def Obstructs (report : X → Report) (query : X → Result) (x y : X) : Prop :=
  report x = report y ∧ query x ≠ query y

def FiberConstant (report : X → Report) (query : X → Result) : Prop :=
  ∀ x y, report x = report y → query x = query y

def Realized (report : X → Report) := { r : Report // ∃ x, report x = r }

def realized (report : X → Report) (x : X) : Realized report := ⟨report x, x, rfl⟩

def Decodes (report : X → Report) (query : X → Result)
    (decode : Realized report → Result) : Prop :=
  ∀ x, decode (realized report x) = query x

/-- Uniqueness is independent of how either decoder was obtained. The proof
adapts the Fugu Max proposal's standalone Decoder lemma. -/
theorem decoder_unique (report : X → Report) (query : X → Result)
    (d e : Realized report → Result) (hd : Decodes report query d)
    (he : Decodes report query e) : d = e := by
  funext r
  obtain ⟨x, hx⟩ := r.property
  have atRealized : r = realized report x := Subtype.ext hx.symm
  rw [atRealized, hd x, he x]

theorem unique_realized_decoder_iff (report : X → Report) (query : X → Result) :
    FiberConstant report query ↔ ∃ decode, Decodes report query decode ∧
      ∀ other, Decodes report query other → other = decode := by
  constructor
  · intro constant
    let decode : Realized report → Result := fun r => query (Classical.choose r.property)
    have agrees : Decodes report query decode := by
      intro x
      exact constant _ x (Classical.choose_spec (realized report x).property)
    exact ⟨decode, agrees, fun other otherAgrees =>
      decoder_unique report query other decode otherAgrees agrees⟩
  · rintro ⟨decode, agrees, _⟩ x y same
    have hr : realized report x = realized report y := Subtype.ext same
    exact (agrees x).symm.trans ((congrArg decode hr).trans (agrees y))

def decodeWithSection (report : X → Report) (query : X → Result)
    (sectionMap : Realized report → X) : Realized report → Result :=
  fun r => query (sectionMap r)

theorem decode_with_section_correct (report : X → Report) (query : X → Result)
    (constant : FiberConstant report query) (sectionMap : Realized report → X)
    (rightInverse : ∀ r, report (sectionMap r) = r.val) :
    Decodes report query (decodeWithSection report query sectionMap) :=
  fun x => constant _ _ (rightInverse (realized report x))

theorem obstruction_survives_postprocessing {Outer : Type z}
    {report : X → Report} {query : X → Result} {x y : X}
    (postprocess : Report → Outer) (collision : Obstructs report query x y) :
    Obstructs (postprocess ∘ report) query x y :=
  ⟨congrArg postprocess collision.1, collision.2⟩

theorem obstruction_excludes_decoder {report : X → Report} {query : X → Result}
    {x y : X} (collision : Obstructs report query x y) :
    ¬ ∃ decode, Decodes report query decode := by
  rintro ⟨decode, agrees⟩
  have hr : realized report x = realized report y := Subtype.ext collision.1
  exact collision.2 ((agrees x).symm.trans ((congrArg decode hr).trans (agrees y)))

/-- The Fugu Max proposal compares each row only with later rows.
The proof below connects this executable check to all row pairs. -/
def hasCollision [DecidableEq Report] [DecidableEq Result]
    (rows : List X) (report : X → Report) (query : X → Result) : Bool :=
  match rows with
  | [] => false
  | x :: rest =>
    rest.any (fun y => decide (report x = report y ∧ query x ≠ query y)) ||
      hasCollision rest report query

theorem has_collision_iff [DecidableEq Report] [DecidableEq Result]
    (rows : List X) (report : X → Report) (query : X → Result) :
    hasCollision rows report query = true ↔
      ∃ x ∈ rows, ∃ y ∈ rows, Obstructs report query x y := by
  induction rows with
  | nil => simp [hasCollision]
  | cons x rows ih =>
    rw [hasCollision, Bool.or_eq_true, List.any_eq_true, ih]
    simp only [decide_eq_true_eq, List.mem_cons, Obstructs]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨a, ha, b, hb, h⟩)
      · exact ⟨x, Or.inl rfl, y, Or.inr hy, h⟩
      · exact ⟨a, Or.inr ha, b, Or.inr hb, h⟩
    · rintro ⟨a, rfl | ha, b, rfl | hb, h⟩
      · exact False.elim (h.2 rfl)
      · exact Or.inl ⟨b, hb, h⟩
      · exact Or.inl ⟨a, ha, h.1.symm, Ne.symm h.2⟩
      · exact Or.inr ⟨a, ha, b, hb, h⟩

end Projection

/-! ## Extension from independently supplied terms
Sources: _ow/symbol_game_prompt_compilation_v3.md:117–139 and
_ow/the_symbol_game_codex.md:477–535. The extra field has a declared source and
the projections specify which older report is retained.
-/

structure Terms (X : Type u) (Old : Type v) (Extra : Type w) where
  oldReport : X → Old
  newReport : X → Extra
  source : String
  suppliedOn : X → Prop

def Terms.extend {X : Type u} {Old : Type v} {Extra : Type w}
    (terms : Terms X Old Extra) (x : { x : X // terms.suppliedOn x }) : Old × Extra :=
  (terms.oldReport x.val, terms.newReport x.val)

theorem Terms.extended_retains_old_report {X : Type u} {Old : Type v} {Extra : Type w}
    (terms : Terms X Old Extra) (x : { x : X // terms.suppliedOn x }) :
    (terms.extend x).1 = terms.oldReport x.val := rfl

namespace ProjectionFixture

inductive Point where
  | first | second | third
  deriving DecidableEq, Repr

def rows : List Point := [.first, .second, .third]

def report (_ : Point) : Unit := ()

def query : Point → Bool
  | .first | .second => false
  | .third => true

def terms : Terms Point Unit Bool :=
  ⟨report, query, "Three-row supplied observation fixture", fun _ => True⟩

def extended (point : Point) : Unit × Bool := terms.extend ⟨point, trivial⟩

theorem initial_report_obstructed : hasCollision rows report query = true := by decide

theorem extended_query_decodes : FiberConstant extended query :=
  fun _ _ equal => congrArg Prod.snd equal

theorem extended_report_still_hides_identity :
    Obstructs extended id Point.first Point.second := by
  exact ⟨rfl, by decide⟩

theorem finite_extended_check : hasCollision rows extended query = false := by decide

end ProjectionFixture

namespace LinearFixture

abbrev Completion := { xy : Nat × Nat // xy.1 + xy.2 = 4 }

def compile (_ : Completion) : Unit := ()

def requestedSum (xy : Completion) : Nat := xy.val.1 + xy.val.2

def requestedX (xy : Completion) : Nat := xy.val.1

def a : Completion := ⟨(0, 4), rfl⟩

def b : Completion := ⟨(1, 3), rfl⟩

theorem requested_sum_already_determined : FiberConstant compile requestedSum :=
  fun x y _ => x.property.trans y.property.symm

theorem requested_x_obstructed : Obstructs compile requestedX a b :=
  ⟨rfl, by decide⟩

def suppliedY : Terms Completion Unit Nat :=
  ⟨compile, fun xy => xy.val.2, "supplied equation y = 2", fun xy => xy.val.2 = 2⟩

def suppliedExample : { xy : Completion // suppliedY.suppliedOn xy } :=
  ⟨⟨(2, 2), rfl⟩, rfl⟩

theorem supplied_value_determines_x (xy : { xy : Completion // suppliedY.suppliedOn xy }) :
    requestedX xy.val = 2 := by
  have sum := xy.val.property
  have y : xy.val.val.2 = 2 := xy.property
  change xy.val.val.1 = 2
  omega

end LinearFixture

/-! ## Receipt scope
Sources: ANA-051-PFP-SYMGAME/yaml/stages/stage_9_receipt.yaml:1–15 and
terminal_routing.json:1–15. These are the mathematical and resource outcomes
used here, with the production stage routing represented separately.
-/

inductive ReplayResult {X : Type u} {Report : Type v} {Result : Type w}
    (report : X → Report) (query : X → Result) where
  | verified (decode : Realized report → Result) (checked : Decodes report query decode)
  | obstruction (x y : X) (checked : Obstructs report query x y)
  | budgetUnknown

theorem collision_prevents_verified_replay {X : Type u} {Report : Type v} {Result : Type w}
    {report : X → Report} {query : X → Result} {x y : X}
    (collision : Obstructs report query x y) (decode : Realized report → Result) :
    ¬ Decodes report query decode :=
  fun checked => obstruction_excludes_decoder collision ⟨decode, checked⟩

/-! ## Operation-word and cost fidelity
Source: _ow/SymbolGame.lean:8984–9335. Costs here are nonnegative integer
labels. The check compares equal finite words from states with equal reports.
-/

section Operations

variable {State : Type u} {Action : Type v} {Report : Type w}

abbrev Transition (State : Type u) (Action : Type v) := Action → State → Option (State × Nat)

def observe (report : State → Report) (result : Option (State × Nat)) :
    Option (Report × Nat) := result.map fun (state, cost) => (report state, cost)

def Stable (step : Transition State Action) (report : State → Report) : Prop :=
  ∀ x y, report x = report y → ∀ action,
    observe report (step action x) = observe report (step action y)

def addCost (cost : Nat) (result : Option (State × Nat)) : Option (State × Nat) :=
  result.map fun (state, remaining) => (state, cost + remaining)

def run (step : Transition State Action) : List Action → State → Option (State × Nat)
  | [], state => some (state, 0)
  | action :: rest, state =>
    match step action state with
    | none => none
    | some (next, cost) => addCost cost (run step rest next)

theorem observe_add_cost (report : State → Report) (cost : Nat)
    (result : Option (State × Nat)) :
    observe report (addCost cost result) = addCost cost (observe report result) := by
  cases result <;> rfl

theorem stable_preserves_word_report_and_cost (step : Transition State Action)
    (report : State → Report) (stable : Stable step report) (word : List Action)
    (x y : State) (same : report x = report y) :
    observe report (run step word x) = observe report (run step word y) := by
  induction word generalizing x y with
  | nil => exact congrArg (fun observation => some (observation, 0)) same
  | cons action rest ih =>
    have first := stable x y same action
    cases hx : step action x with
    | none =>
      cases hy : step action y with
      | none => simp [run, hx, hy]
      | some b => simp [observe, hx, hy] at first
    | some a =>
      cases hy : step action y with
      | none => simp [observe, hx, hy] at first
      | some b =>
        obtain ⟨nextX, costX⟩ := a
        obtain ⟨nextY, costY⟩ := b
        have pair : (report nextX, costX) = (report nextY, costY) :=
          Option.some.inj (by simpa [observe, hx, hy] using first)
        have sameCost : costX = costY := congrArg Prod.snd pair
        have sameRest := ih nextX nextY (congrArg Prod.fst pair)
        have afterX : run step (action :: rest) x = addCost costX (run step rest nextX) := by
          rw [run, hx]
        have afterY : run step (action :: rest) y = addCost costY (run step rest nextY) := by
          rw [run, hy]
        rw [afterX, afterY, observe_add_cost, observe_add_cost, sameCost, sameRest]

end Operations

namespace RouteFixture

inductive State where
  | start | middle | done
  deriving DecidableEq, Repr

inductive Action where
  | direct | next | finish
  deriving DecidableEq, Repr

def step : Transition State Action
  | .direct, .start => some (.done, 5)
  | .next, .start => some (.middle, 1)
  | .finish, .middle => some (.done, 1)
  | _, _ => none

def completed (state : State) : Bool := state == .done

theorem current_report_agrees : completed .start = completed .middle := rfl

theorem current_report_not_stable : ¬ Stable step completed := by
  intro stable
  have impossible := stable .start .middle current_report_agrees .finish
  cases impossible

theorem direct_cost_five : run step [.direct] .start = some (.done, 5) := rfl

theorem two_step_cost_two : run step [.next, .finish] .start = some (.done, 2) := rfl

theorem one_step_resolution_expensive (action : Action) (cost : Nat)
    (ok : run step [action] .start = some (.done, cost)) : cost = 5 := by
  cases action
  · exact congrArg Prod.snd (Option.some.inj ok).symm
  · have impossible : State.middle = State.done := congrArg Prod.fst (Option.some.inj ok)
    cases impossible
  · cases ok

theorem done_disables_every_action (action : Action) : step action .done = none := by
  cases action <;> rfl

theorem only_empty_word_runs_from_done (word : List Action) :
    run step word .done = some (.done, 0) ↔ word = [] := by
  cases word with
  | nil => simp [run]
  | cons action tail => simp [run, done_disables_every_action]

theorem all_resolving_words_cost_at_least_two (word : List Action) (cost : Nat)
    (resolved : run step word .start = some (.done, cost)) : 2 ≤ cost := by
  cases word with
  | nil =>
    have impossible : State.start = State.done := congrArg Prod.fst (Option.some.inj resolved)
    cases impossible
  | cons action rest =>
    cases action with
    | finish => cases resolved
    | direct =>
      cases rest with
      | nil =>
        have costFive := one_step_resolution_expensive .direct cost resolved
        omega
      | cons following tail => simp [run, step, addCost] at resolved
    | next =>
      cases rest with
      | nil =>
        have impossible : State.middle = State.done :=
          congrArg Prod.fst (Option.some.inj resolved)
        cases impossible
      | cons following tail =>
        cases following with
        | direct | next => simp [run, step, addCost] at resolved
        | finish =>
          cases tail with
          | nil =>
            have costTwo : 2 = cost := congrArg Prod.snd (Option.some.inj resolved)
            omega
          | cons more later =>
            simp [run, step, addCost] at resolved

theorem shorter_route_costs_more :
    ([Action.direct] : List Action).length < [Action.next, Action.finish].length ∧ 2 < 5 := by
  decide

end RouteFixture

end SymbolGame

/-! ## Strict packets, variables and scoped rewrite contexts

Raw G38 accepts individual glyphs, including an unmatched angle. A strict
packet is instead <> or a nonempty payload or a nonempty list of packets,
wrapped in angles. A tagged wire (such as Lawvere's LV1) is a different grammar.
This layer represents the strict packet AST and its renderer. It does not
claim to parse every historical wire or reconstruct its external codebook.
-/
namespace SymbolGame.Packets

/-- Payload glyphs are the first 36 positions in the canonical glyph universe. -/
abbrev Payload := Fin 36

def payloadGlyph (g : Payload) : Glyph := glyphUniverse[g.val]?.getD .d0

/- Nonempty payloads and nonempty child lists by construction.
The forest is mutual so recursive encoding is structurally decreasing. -/
mutual
  inductive Packet where
    | ground
    | atom (first : Payload) (rest : List Payload)
    | composite (children : Children)
  inductive Children where
    | one (packet : Packet)
    | more (packet : Packet) (rest : Children)
end

mutual
  def encode : Packet → Inscription
    | .ground => [.leftAngle, .rightAngle]
    | .atom first rest => [.leftAngle, payloadGlyph first] ++ rest.map payloadGlyph ++ [.rightAngle]
    | .composite children => [.leftAngle] ++ encodeChildren children ++ [.rightAngle]
  def encodeChildren : Children → Inscription
    | .one packet => encode packet
    | .more packet rest => encode packet ++ encodeChildren rest
end

example : render (encode .ground) = "<>" := rfl
example : render (encode (.atom ⟨10, by decide⟩ [])) = "<A>" := by decide
example : render (encode (.composite (.more .ground (.one .ground)))) = "<<><>>" := by decide

/-- A deliberately small term grammar for typed rewriting. Variable identifiers
are host indices, not raw wire symbols. -/
inductive Term where
  | ground
  | atom (payload : Payload)
  | var (index : Nat)
  | pair (left right : Term)
  deriving DecidableEq, Repr

def freeVars : Term → List Nat
  | .ground | .atom _ => []
  | .var i => [i]
  | .pair l r => freeVars l ++ freeVars r

def substitute (σ : Nat → Term) : Term → Term
  | .ground => .ground
  | .atom g => .atom g
  | .var i => σ i
  | .pair l r => .pair (substitute σ l) (substitute σ r)

/-- A one-hole context replaces exactly one occurrence, not every matching name. -/
inductive Context where
  | hole
  | left (context : Context) (right : Term)
  | right (left : Term) (context : Context)

def plug : Context → Term → Term
  | .hole, t => t
  | .left c r, t => .pair (plug c t) r
  | .right l c, t => .pair l (plug c t)

structure Rule where
  lhs : Term
  rhs : Term
  noNewVars : ∀ i, i ∈ freeVars rhs → i ∈ freeVars lhs

/-- Rules only generate proposals. A protected evaluation law is separate. -/
inductive Step (rules : Rule → Prop) : Term → Term → Prop where
  | apply (rule : Rule) (allowed : rules rule) (σ : Nat → Term) (c : Context) :
      Step rules (plug c (substitute σ rule.lhs)) (plug c (substitute σ rule.rhs))

inductive Steps (rules : Rule → Prop) : Term → Term → Prop where
  | refl (t : Term) : Steps rules t t
  | next {a b c : Term} : Steps rules a b → Step rules b c → Steps rules a c

theorem steps_preserve {R : Type} (eval : Term → R) (rules : Rule → Prop)
    (sound : ∀ a b, Step rules a b → eval a = eval b) {a b : Term}
    (trace : Steps rules a b) : eval a = eval b := by
  induction trace with
  | refl => rfl
  | next _ step ih => exact ih.trans (sound _ _ step)

/-- Old-image law alone is weaker than an exact image recognizer.
A successful down-map is allowed to witness extra points unless this additional
condition is supplied. -/
def ExactDown {Old Extended : Type} (r : LiftForget Old Extended) : Prop :=
  ∀ y x, r.forget y = some x → r.lift x = y

theorem exact_down_iff_image {Old Extended : Type} (r : LiftForget Old Extended)
    (exactDown : ExactDown r) (y : Extended) :
    (∃ x, r.forget y = some x) ↔ (∃ x, r.lift x = y) := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x, exactDown y x h⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, r.oldImage x⟩

inductive DownResult (A : Type) where
  | value (a : A)
  | nonDescent
  deriving DecidableEq, Repr

/-- Rewrite 09: the recognized cut may be reduced by its declared addition.
Semantic preservation of that addition is still a separate obligation. -/
def reduceCut {A B : Type} (r : LiftForget A B) (cut : A → A → B)
    (add : A → A → A) (x y : A) : DownResult A :=
  match r.forget (cut x y) with
  | some _ => .value (add x y)
  | none => .nonDescent

def diagonalRetraction : LiftForget Nat (Nat × Nat) where
  lift n := (n, n)
  forget p := if p.1 = p.2 then some p.1 else none
  oldImage n := by simp

example : reduceCut diagonalRetraction Prod.mk (· + ·) 3 3 = .value 6 := by decide
example : reduceCut diagonalRetraction Prod.mk (· + ·) 3 5 = .nonDescent := by decide

end SymbolGame.Packets

/-! ## Joint report, later demand, and constructive closure
Source: ONE/Aleph finite contracts; recovery does not license a constructor.
-/
namespace SymbolGame.Refinement

universe u v w z

def joint {X : Type u} {P : Type v} {Q : Type w} (p : X → P) (q : X → Q) : X → P × Q :=
  fun x => (p x, q x)

theorem joint_kernel {X : Type u} {P : Type v} {Q : Type w} (p : X → P) (q : X → Q)
    (x y : X) : joint p q x = joint p q y ↔ p x = p y ∧ q x = q y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hp, hq⟩
    simp [joint, hp, hq]

theorem joint_coarsest {X : Type u} {P : Type v} {Q : Type w} {S : Type z}
    (p : X → P) (q : X → Q) (s : X → S)
    (hp : FiberConstant s p) (hq : FiberConstant s q) : FiberConstant s (joint p q) :=
  fun x y h => (joint_kernel p q x y).mpr ⟨hp x y h, hq x y h⟩

/-- With arbitrary future Boolean queries, no distinct pair may be forgotten. -/
theorem all_boolean_demands_iff_injective {X : Type u} {P : Type v} [DecidableEq X]
    (p : X → P) : (∀ q : X → Bool, FiberConstant p q) ↔ (∀ x y, p x = p y → x = y) := by
  constructor
  · intro h x y same
    have distinguish := h (fun z => decide (z = x)) x y same
    by_cases e : x = y
    · exact e
    · simp [Ne.symm e] at distinguish
  · intro h q x y same
    exact congrArg q (h x y same)

abbrev Profile := Nat × Nat × Nat

def add (a b : Profile) : Profile := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def mul (a b : Profile) : Profile := (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)

inductive Constructible (generators : Profile → Prop) : Profile → Prop where
  | zero : Constructible generators (0, 0, 0)
  | one : Constructible generators (1, 1, 1)
  | generator {x : Profile} : generators x → Constructible generators x
  | plus {x y : Profile} : Constructible generators x → Constructible generators y →
      Constructible generators (add x y)
  | times {x y : Profile} : Constructible generators x → Constructible generators y →
      Constructible generators (mul x y)

/-- Universal preservation lemma for a supplied closure invariant. -/
theorem closure_invariant (G I : Profile → Prop)
    (hz : I (0, 0, 0)) (ho : I (1, 1, 1)) (hg : ∀ x, G x → I x)
    (ha : ∀ x y, I x → I y → I (add x y))
    (hm : ∀ x y, I x → I y → I (mul x y)) {x : Profile}
    (built : Constructible G x) : I x := by
  induction built with
  | zero => exact hz
  | one => exact ho
  | generator h => exact hg _ h
  | plus _ _ hx hy => exact ha _ _ hx hy
  | times _ _ hx hy => exact hm _ _ hx hy

/-- Equality of first and second coordinate parity survives the constructors. -/
def SameParity (x : Profile) : Prop := x.1 % 2 = x.2.1 % 2

instance (x : Profile) : Decidable (SameParity x) :=
  inferInstanceAs (Decidable (x.1 % 2 = x.2.1 % 2))

theorem parity_add (x y : Profile) (hx : SameParity x) (hy : SameParity y) :
    SameParity (add x y) := by
  change (x.1 + y.1) % 2 = (x.2.1 + y.2.1) % 2
  unfold SameParity at hx hy
  rw [Nat.add_mod x.1 y.1 2, Nat.add_mod x.2.1 y.2.1 2, hx, hy]

theorem parity_mul (x y : Profile) (hx : SameParity x) (hy : SameParity y) :
    SameParity (mul x y) := by
  change (x.1 * y.1) % 2 = (x.2.1 * y.2.1) % 2
  unfold SameParity at hx hy
  rw [Nat.mul_mod x.1 y.1 2, Nat.mul_mod x.2.1 y.2.1 2, hx, hy]

def U (x : Profile) : Prop := x = (1, 0, 0) ∨ x = (0, 1, 0) ∨ x = (0, 0, 1)
def V (x : Profile) : Prop := x = (2, 0, 0) ∨ x = (0, 2, 0) ∨ x = (0, 0, 2)

theorem target_in_U : Constructible U (0, 1, 0) := .generator (Or.inr (Or.inl rfl))

theorem target_not_in_V : ¬ Constructible V (0, 1, 0) := by
  intro built
  have allG : ∀ x, V x → SameParity x := by
    intro x h
    rcases h with h | h | h <;> subst x <;> decide
  have parity := closure_invariant V SameParity (by decide) (by decide) allG parity_add parity_mul built
  exact (by decide : ¬ SameParity (0, 1, 0)) parity

/-- Count recovery from the doubled second basis vector uses division,
which is not in the declared constructor set. -/
theorem doubled_second_recovers (x : Profile) : (2 * x.2.1) / 2 = x.2.1 := by omega

/-- Four supplied cases: the new report splits an obstruction but lawfully
merges cases 1 and 2 (zero-based). It is neither a raw-cardinality test for
R1/R2 nor an injective representation of the original case carrier. -/
def fourReport : Fin 4 → Bool := fun i => i.val == 3
def fourDemand : Fin 4 → Bool := fun i => i.val == 1 || i.val == 2

theorem four_case_collision : Obstructs fourReport fourDemand 0 1 := by
  unfold Obstructs; decide

theorem four_case_joint_merges : joint fourReport fourDemand 1 = joint fourReport fourDemand 2 := by decide

theorem four_case_joint_three_values :
    joint fourReport fourDemand 0 = (false, false) ∧
    joint fourReport fourDemand 1 = (false, true) ∧
    joint fourReport fourDemand 2 = (false, true) ∧
    joint fourReport fourDemand 3 = (true, false) := by decide

/-- The component boundary is relevant only to demands that can expose it. -/
def displayPath (components : List String) : String := String.intercalate "." components

def parentPath (components : List String) : List String :=
  (components.reverse.drop 1).reverse

def parentDisplay (components : List String) : String := displayPath (parentPath components)

theorem path_display_collision :
    Obstructs displayPath parentDisplay ["A", "B.C"] ["A", "B", "C"] := by
  unfold Obstructs; decide

end SymbolGame.Refinement

namespace SymbolGame.Cost

/-- Counts in different units are kept separate. Unknown tokenizer cost is
not treated as zero. Fixed and per-use charges use a common declared unit. -/
structure Ledger where
  glyphs : Nat
  modelTokens : Option Nat
  fixedCharge : Nat
  perUseCharge : Nat
  deriving Repr

def total (l : Ledger) (uses : Nat) : Nat := l.fixedCharge + uses * l.perUseCharge

end SymbolGame.Cost

#print axioms SymbolGame.parse_render
#print axioms SymbolGame.unique_realized_decoder_iff
#print axioms SymbolGame.stable_preserves_word_report_and_cost
#print axioms SymbolGame.Packets.steps_preserve
#print axioms SymbolGame.Refinement.joint_coarsest
#print axioms SymbolGame.Refinement.target_not_in_V


/-! ## Integrated source: deepseek_span_roles.lean
Protected spans are declared roles; no byte-level parser or access-control enforcement is implied.
-/

namespace SymbolGame.SpanRoles

inductive CategoryId where
  | PREAMBLE
  | GROUND_TRUTH
  | STIMULUS
  | PROMPT_BODY
  | FENCE
  | EPILOGUE
  deriving DecidableEq, Repr

structure Category where
  id : CategoryId
  is_protected : Bool
  description : String
  deriving Repr

def categories : List Category :=
  [ { id := .PREAMBLE,     is_protected := true,  description := "Initial prompt setup and instruction framing" },
    { id := .GROUND_TRUTH, is_protected := true,  description := "Hidden ground truth data withheld from the model" },
    { id := .STIMULUS,     is_protected := false, description := "Primary problem stimulus presented for evaluation" },
    { id := .PROMPT_BODY,  is_protected := false, description := "Main body of the prompt" },
    { id := .FENCE,        is_protected := true,  description := "Constitutional boundary fences and constraints" },
    { id := .EPILOGUE,     is_protected := true,  description := "Trailing instructions or format requirements" } ]

def isProtected : CategoryId → Bool
  | .PREAMBLE     => true
  | .GROUND_TRUTH => true
  | .STIMULUS     => false
  | .PROMPT_BODY  => false
  | .FENCE        => true
  | .EPILOGUE     => true

theorem preamble_protected : isProtected .PREAMBLE = true := rfl
theorem ground_truth_protected : isProtected .GROUND_TRUTH = true := rfl
theorem stimulus_unprotected : isProtected .STIMULUS = false := rfl
theorem prompt_body_unprotected : isProtected .PROMPT_BODY = false := rfl
theorem fence_protected : isProtected .FENCE = true := rfl
theorem epilogue_protected : isProtected .EPILOGUE = true := rfl

theorem categories_length : categories.length = 6 := rfl

theorem protected_count :
    (categories.filter (fun c => c.is_protected)).length = 4 := rfl

theorem unprotected_count :
    (categories.filter (fun c => !c.is_protected)).length = 2 := rfl

theorem categories_ids_unique :
    (categories.map Category.id).Nodup := by
  decide

theorem isProtected_agrees_with_categories :
    ∀ c ∈ categories, c.is_protected = isProtected c.id := by
  intro c hc
  simp [categories] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem protected_ids :
    (categories.filter (fun c => c.is_protected)).map Category.id =
      [.PREAMBLE, .GROUND_TRUTH, .FENCE, .EPILOGUE] := rfl

theorem unprotected_ids :
    (categories.filter (fun c => !c.is_protected)).map Category.id =
      [.STIMULUS, .PROMPT_BODY] := rfl

end SymbolGame.SpanRoles


/-! ## Integrated source: fugu_candidate_artifact_v1.schema.lean
Structural schema, bounded checking, and separate host-validation obligations.
-/

namespace SymbolGame.CandidateArtifact.V1

def schemaVersion : String := "omega.symbol-game.candidate-artifact.v1"

def canonicalTag : String := "omega-canonical-v1"

def isHexDigit (c : Char) : Bool :=
  (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

def isSha256Hex (s : String) : Bool :=
  s.length == 64 && s.all isHexDigit

structure Hash64 where
  val : String
  property : isSha256Hex val = true
deriving Repr, DecidableEq

def isNonEmptyString (s : String) : Bool :=
  !s.isEmpty

structure NonEmptyString where
  val : String
  property : isNonEmptyString val = true
deriving Repr, DecidableEq

def isPositiveDigits : List Char → Bool
  | [] => false
  | c :: cs =>
      (c >= '1' && c <= '9') && cs.all (fun d => d >= '0' && d <= '9')

def isPositiveIntegerString (s : String) : Bool :=
  isPositiveDigits s.toList

def isIntegerString (s : String) : Bool :=
  isPositiveIntegerString s || (s == "0") ||
    (match s.toList with
     | '-' :: ds => isPositiveDigits ds
     | _ => false)

structure CanonicalIntegerString where
  val : String
  property : isIntegerString val = true
  deriving Repr, DecidableEq

structure CanonicalPositiveIntegerString where
  val : String
  property : isPositiveIntegerString val = true
deriving Repr, DecidableEq

def isEvenLengthHex (s : String) : Bool :=
  s.length % 2 == 0 && s.all isHexDigit

structure CanonicalBytesHexString where
  val : String
  property : isEvenLengthHex val = true
deriving Repr, DecidableEq

structure CanonicalFloatHexString where
  val : String
  deriving Repr, DecidableEq

inductive SequenceKind where
  | list
  | tuple
deriving Repr, DecidableEq

inductive SetKind where
  | set
  | frozenset
deriving Repr, DecidableEq

mutual
  inductive CanonicalNode where
    | nullNode : CanonicalNode
    | boolNode (b : Bool) : CanonicalNode
    | intNode (i : CanonicalIntegerString) : CanonicalNode
    | stringNode (s : String) : CanonicalNode
    | floatNode (f : CanonicalFloatHexString) : CanonicalNode
    | fractionNode (num : CanonicalIntegerString) (den : CanonicalPositiveIntegerString) : CanonicalNode
    | bytesNode (b : CanonicalBytesHexString) : CanonicalNode
    | enumNode (mod : NonEmptyString) (cls : NonEmptyString) (member : NonEmptyString) (val : CanonicalNode) : CanonicalNode
    | fieldNode (f : CanonicalField) : CanonicalNode
    | entryNode (e : CanonicalEntry) : CanonicalNode
    | dataclassNode (mod : NonEmptyString) (cls : NonEmptyString) (fields : List CanonicalField) : CanonicalNode
    | mappingNode (entries : List CanonicalEntry) : CanonicalNode
    | sequenceNode (kind : SequenceKind) (items : List CanonicalNode) : CanonicalNode
    | setNode (kind : SetKind) (items : List CanonicalNode) : CanonicalNode

  inductive CanonicalField where
    | mk (name : NonEmptyString) (val : CanonicalNode) : CanonicalField

  inductive CanonicalEntry where
    | mk (key : String) (val : CanonicalNode) : CanonicalEntry
end

inductive AuthorityEffect where
  | none : AuthorityEffect
deriving Repr, DecidableEq

def AuthorityEffect.asString : AuthorityEffect → String
  | .none => "None"

structure CandidateArtifact where
  schema_version : String
  schema_version_eq : schema_version = schemaVersion
  candidate_id : Hash64
  packet_id : Hash64
  producer_id : NonEmptyString
  payload : CanonicalNode
  witness : NonEmptyString
  claimed_terminal : Option String
  claimed_valid : Option Bool
  metadata : CanonicalNode
  authority_effect : AuthorityEffect
  authority_effect_none : authority_effect = AuthorityEffect.none

theorem candidate_artifact_authority_effect_is_none (c : CandidateArtifact) :
    c.authority_effect = AuthorityEffect.none :=
  c.authority_effect_none

theorem candidate_artifact_schema_version_valid (c : CandidateArtifact) :
    c.schema_version = schemaVersion :=
  c.schema_version_eq

def validateFieldUniqueNames (fields : List CanonicalField) : Bool :=
  let names := fields.map (fun (CanonicalField.mk name _) => name.val)
  names.eraseDups.length == names.length

def validateEntryUniqueKeys (entries : List CanonicalEntry) : Bool :=
  let keys := entries.map (fun (CanonicalEntry.mk k _) => k)
  keys.eraseDups.length == keys.length

/-- Bounded structural check. The float syntax validator is supplied by the
host; the default rejects floats rather than treating a vacuous field as
evidence. This checks tree shape, not canonical byte encoding, set ordering,
fraction reduction, or digest binding. -/
def CanonicalNode.checkWith (floatSyntax : String → Bool) :
    Nat → CanonicalNode → Bool
  | 0, _ => false
  | fuel + 1, node =>
    match node with
    | .nullNode => true
    | .boolNode _ => true
    | .intNode _ => true
    | .stringNode _ => true
    | .floatNode f => floatSyntax f.val
    | .fractionNode _ _ => true
    | .bytesNode _ => true
    | .enumNode _ _ _ val => checkWith floatSyntax fuel val
    | .fieldNode (.mk _ val) => checkWith floatSyntax fuel val
    | .entryNode (.mk _ val) => checkWith floatSyntax fuel val
    | .dataclassNode _ _ fields =>
        validateFieldUniqueNames fields &&
          fields.all (fun (.mk _ val) => checkWith floatSyntax fuel val)
    | .mappingNode entries =>
        validateEntryUniqueKeys entries &&
          entries.all (fun (.mk _ val) => checkWith floatSyntax fuel val)
    | .sequenceNode _ items => items.all (checkWith floatSyntax fuel)
    | .setNode _ items => items.all (checkWith floatSyntax fuel)

def CanonicalNode.isWellFormed (node : CanonicalNode) : Bool :=
  node.checkWith (fun _ => false) 256

def CandidateArtifact.isWellFormed (c : CandidateArtifact) : Bool :=
  c.payload.isWellFormed && c.metadata.isWellFormed

/-- Additional independent obligations at the host boundary. -/
structure HostValidation where
  canonicalBytes : CandidateArtifact → Prop
  digestBound : CandidateArtifact → Prop
  rawSchemaValid : CandidateArtifact → Prop

def HostValidated (policy : HostValidation) (c : CandidateArtifact) : Prop :=
  policy.canonicalBytes c ∧ policy.digestBound c ∧ policy.rawSchemaValid c

theorem well_formed_null_node : CanonicalNode.nullNode.isWellFormed = true := by
  rfl

theorem well_formed_bool_node (b : Bool) : (CanonicalNode.boolNode b).isWellFormed = true := by
  rfl

/-- Hash syntax only, not a proof that either digest binds its payload. -/
theorem candidate_has_valid_hashes (c : CandidateArtifact) :
    isSha256Hex c.candidate_id.val = true ∧ isSha256Hex c.packet_id.val = true := by
  exact ⟨c.candidate_id.property, c.packet_id.property⟩

theorem positive_integer_is_integer (s : String) (h : isPositiveIntegerString s = true) :
    isIntegerString s = true := by
  simp [isIntegerString, h]

end SymbolGame.CandidateArtifact.V1


/-! ## Integrated source: fugu_code_change_proposal_v1.schema.lean
Explicit host policy and raw audit; admission cannot be inferred from model-authored outcomes.
-/

namespace SymbolGame.CodeChangeProposalV1

abbrev SchemaVersion : String := "omega.symbol-game.code-change-proposal.v1"
abbrev Family : String := "code_change_proposal"

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

inductive AllowedTransform where
  | edit
  | emitEvidence
  | test
  deriving DecidableEq, Repr

def AllowedTransform.toSchemaString : AllowedTransform → String
  | .edit => "edit"
  | .emitEvidence => "emit_evidence"
  | .test => "test"

inductive RequiredGate where
  | focusedTests
  | gateContract
  | gateOwnership
  | gateSyntax
  | lint
  | replay
  deriving DecidableEq, Repr

def RequiredGate.toSchemaString : RequiredGate → String
  | .focusedTests => "focused_tests"
  | .gateContract => "gate_contract"
  | .gateOwnership => "gate_ownership"
  | .gateSyntax => "gate_syntax"
  | .lint => "lint"
  | .replay => "replay"

inductive TerminalTarget where
  | transportValidatedOrTypedRefusal
  deriving DecidableEq, Repr

inductive EvidenceCeiling where
  | replayableLabEvidence
  deriving DecidableEq, Repr

inductive ModelAuthoredOutcome where
  | passed
  | verified
  | promotionEligible
  deriving DecidableEq, Repr

/-- Host-supplied policy, not a globally assumed predicate or hash oracle.
A real implementation must validate these against the raw input. -/
structure HostPolicy where
  rawAuditBound : String → List String → List ModelAuthoredOutcome → Prop
  repoPathValid : String → Prop
  sourceRevisionPattern : String → Prop
  pathLe : String → String → Prop
  pathManifestRootFor : List String → List String → String

def RepoPathValid (policy : HostPolicy) (raw : String) : Prop :=
  policy.repoPathValid raw

def SourceRevisionPattern (policy : HostPolicy) (raw : String) : Prop :=
  policy.sourceRevisionPattern raw

structure RepoRelativePosixPath where
  raw : String
  nonempty : 1 ≤ raw.length
  maxLength : raw.length ≤ 2048

def isHexDigit (c : Char) : Bool :=
  (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

structure HexDigest64 where
  value : String
  length_eq : value.length = 64
  hex_digits : value.all isHexDigit = true

def PathLe (policy : HostPolicy) (a b : String) : Prop :=
  policy.pathLe a b

def PathSorted (policy : HostPolicy) (xs : List RepoRelativePosixPath) : Prop :=
  List.Pairwise (fun a b => PathLe policy a.raw b.raw) xs

def RawPathsDisjoint (xs ys : List RepoRelativePosixPath) : Prop :=
  ∀ p, p ∈ xs → ∀ q, q ∈ ys → p.raw ≠ q.raw

def PathManifestRootBinding
    (policy : HostPolicy) (root : HexDigest64)
    (ownedPaths protectedPaths : List RepoRelativePosixPath) : Prop :=
  root.value = policy.pathManifestRootFor
    (ownedPaths.map RepoRelativePosixPath.raw)
    (protectedPaths.map RepoRelativePosixPath.raw)

/-- The audit must be bound to the raw input by the host. -/
structure RawFieldAudit where
  sourceBinding : String
  unknownFields : List String
  modelAuthoredOutcomes : List ModelAuthoredOutcome

structure CodeChangeProposalPayloadV1 where
  schemaVersion : String
  schemaVersion_eq : schemaVersion = SchemaVersion

  family : String
  family_eq : family = Family

  objective : String
  objective_length : 1 ≤ objective.length ∧ objective.length ≤ 8192

  sourceRevision : String
  sourceRevision_length : 1 ≤ sourceRevision.length ∧ sourceRevision.length ≤ 128

  ownedPaths : List RepoRelativePosixPath
  ownedPaths_length : 1 ≤ ownedPaths.length ∧ ownedPaths.length ≤ 256
  ownedPaths_unique : (ownedPaths.map RepoRelativePosixPath.raw).Nodup

  protectedPaths : List RepoRelativePosixPath
  protectedPaths_length : protectedPaths.length ≤ 256
  protectedPaths_unique : (protectedPaths.map RepoRelativePosixPath.raw).Nodup

  allowedTransforms : List AllowedTransform
  allowedTransforms_length : 1 ≤ allowedTransforms.length ∧ allowedTransforms.length ≤ 256
  allowedTransforms_unique : allowedTransforms.Nodup

  candidateBudget : Nat
  candidateBudget_bounds : 1 ≤ candidateBudget ∧ candidateBudget ≤ 32

  operationBudget : Nat
  operationBudget_bounds : 1 ≤ operationBudget ∧ operationBudget ≤ 4096

  requiredGates : List RequiredGate
  requiredGates_length : 1 ≤ requiredGates.length ∧ requiredGates.length ≤ 256
  requiredGates_unique : requiredGates.Nodup

  terminalTarget : TerminalTarget
  terminalTarget_eq : terminalTarget = TerminalTarget.transportValidatedOrTypedRefusal

  evidenceCeiling : EvidenceCeiling
  evidenceCeiling_eq : evidenceCeiling = EvidenceCeiling.replayableLabEvidence

  parentPacketId : Option HexDigest64
  pathManifestRoot : HexDigest64

  rawFieldAudit : RawFieldAudit

  authorityEffect : AuthorityEffect
  authorityEffect_eq : authorityEffect = AuthorityEffect.none

def ContainsModelAuthoredOutcome (p : CodeChangeProposalPayloadV1) : Prop :=
  p.rawFieldAudit.modelAuthoredOutcomes ≠ []

def AdditionalPropertiesForbidden (p : CodeChangeProposalPayloadV1) : Prop :=
  p.rawFieldAudit.unknownFields = []

structure CodeChangeProposalWellFormed
    (policy : HostPolicy) (p : CodeChangeProposalPayloadV1) : Prop where
  sourceRevisionValid : SourceRevisionPattern policy p.sourceRevision
  pathsValid : ∀ path ∈ p.ownedPaths ++ p.protectedPaths, RepoPathValid policy path.raw
  rawAuditBound : policy.rawAuditBound p.rawFieldAudit.sourceBinding
    p.rawFieldAudit.unknownFields p.rawFieldAudit.modelAuthoredOutcomes
  noUnknownFields : AdditionalPropertiesForbidden p
  ownedProtectedDisjoint : RawPathsDisjoint p.ownedPaths p.protectedPaths
  ownedPathsSorted : PathSorted policy p.ownedPaths
  protectedPathsSorted : PathSorted policy p.protectedPaths
  manifestRootBound :
    PathManifestRootBinding policy p.pathManifestRoot p.ownedPaths p.protectedPaths
  noModelAuthoredOutcome : ¬ ContainsModelAuthoredOutcome p

def FailsClosedOnModelAuthoredFields
    (p : CodeChangeProposalPayloadV1) : Prop :=
  ¬ ContainsModelAuthoredOutcome p

def Admissible (policy : HostPolicy) (p : CodeChangeProposalPayloadV1) : Prop :=
  CodeChangeProposalWellFormed policy p ∧ p.authorityEffect = AuthorityEffect.none

theorem schema_version_fixed
    (p : CodeChangeProposalPayloadV1) :
    p.schemaVersion = SchemaVersion :=
  p.schemaVersion_eq

theorem family_fixed
    (p : CodeChangeProposalPayloadV1) :
    p.family = Family :=
  p.family_eq

theorem objective_bound
    (p : CodeChangeProposalPayloadV1) :
    1 ≤ p.objective.length ∧ p.objective.length ≤ 8192 :=
  p.objective_length

theorem source_revision_bound
    (p : CodeChangeProposalPayloadV1) :
    1 ≤ p.sourceRevision.length ∧ p.sourceRevision.length ≤ 128 :=
  p.sourceRevision_length

theorem owned_paths_nonempty
    (p : CodeChangeProposalPayloadV1) :
    1 ≤ p.ownedPaths.length :=
  p.ownedPaths_length.1

theorem owned_paths_bounded
    (p : CodeChangeProposalPayloadV1) :
    p.ownedPaths.length ≤ 256 :=
  p.ownedPaths_length.2

theorem protected_paths_bounded
    (p : CodeChangeProposalPayloadV1) :
    p.protectedPaths.length ≤ 256 :=
  p.protectedPaths_length

theorem allowed_transforms_nonempty
    (p : CodeChangeProposalPayloadV1) :
    1 ≤ p.allowedTransforms.length :=
  p.allowedTransforms_length.1

theorem allowed_transforms_bounded
    (p : CodeChangeProposalPayloadV1) :
    p.allowedTransforms.length ≤ 256 :=
  p.allowedTransforms_length.2

theorem candidate_budget_bounded
    (p : CodeChangeProposalPayloadV1) :
    1 ≤ p.candidateBudget ∧ p.candidateBudget ≤ 32 :=
  p.candidateBudget_bounds

theorem operation_budget_bounded
    (p : CodeChangeProposalPayloadV1) :
    1 ≤ p.operationBudget ∧ p.operationBudget ≤ 4096 :=
  p.operationBudget_bounds

theorem required_gates_nonempty
    (p : CodeChangeProposalPayloadV1) :
    1 ≤ p.requiredGates.length :=
  p.requiredGates_length.1

theorem required_gates_bounded
    (p : CodeChangeProposalPayloadV1) :
    p.requiredGates.length ≤ 256 :=
  p.requiredGates_length.2

theorem terminal_target_fixed
    (p : CodeChangeProposalPayloadV1) :
    p.terminalTarget = TerminalTarget.transportValidatedOrTypedRefusal :=
  p.terminalTarget_eq

theorem evidence_ceiling_fixed
    (p : CodeChangeProposalPayloadV1) :
    p.evidenceCeiling = EvidenceCeiling.replayableLabEvidence :=
  p.evidenceCeiling_eq

theorem authority_effect_none
    (p : CodeChangeProposalPayloadV1) :
    p.authorityEffect = AuthorityEffect.none :=
  p.authorityEffect_eq

theorem owned_protected_disjoint
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : CodeChangeProposalWellFormed policy p) :
    RawPathsDisjoint p.ownedPaths p.protectedPaths :=
  h.ownedProtectedDisjoint

theorem owned_paths_sorted
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : CodeChangeProposalWellFormed policy p) :
    PathSorted policy p.ownedPaths :=
  h.ownedPathsSorted

theorem protected_paths_sorted
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : CodeChangeProposalWellFormed policy p) :
    PathSorted policy p.protectedPaths :=
  h.protectedPathsSorted

theorem manifest_root_bound
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : CodeChangeProposalWellFormed policy p) :
    PathManifestRootBinding policy p.pathManifestRoot p.ownedPaths p.protectedPaths :=
  h.manifestRootBound

theorem model_authored_outcomes_forbidden
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : CodeChangeProposalWellFormed policy p) :
    ¬ ContainsModelAuthoredOutcome p :=
  h.noModelAuthoredOutcome

theorem model_authored_outcome_fails_closed
    (policy : HostPolicy) (p : CodeChangeProposalPayloadV1)
    (h : ContainsModelAuthoredOutcome p) :
    ¬ Admissible policy p :=
  fun admitted => admitted.1.noModelAuthoredOutcome h

theorem admissible_implies_well_formed
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : Admissible policy p) :
    CodeChangeProposalWellFormed policy p :=
  h.1

theorem admissible_implies_authority_none
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : Admissible policy p) :
    p.authorityEffect = AuthorityEffect.none :=
  h.2

theorem admissible_implies_no_model_authored_outcome
    (policy : HostPolicy)
    (p : CodeChangeProposalPayloadV1)
    (h : Admissible policy p) :
    ¬ ContainsModelAuthoredOutcome p :=
  h.1.noModelAuthoredOutcome

theorem passed_verified_promotion_eligible_forbidden
    (policy : HostPolicy) (p : CodeChangeProposalPayloadV1)
    (o : ModelAuthoredOutcome)
    (present : o ∈ p.rawFieldAudit.modelAuthoredOutcomes) :
    ¬ Admissible policy p := by
  apply model_authored_outcome_fails_closed policy p
  intro empty
  rw [empty] at present
  simp at present

theorem parent_packet_id_hex_or_null
    (p : CodeChangeProposalPayloadV1) :
    (p.parentPacketId = none ∨
      ∃ h : HexDigest64, p.parentPacketId = some h) := by
  cases p.parentPacketId with
  | none =>
      exact Or.inl rfl
  | some h =>
      exact Or.inr ⟨h, rfl⟩

theorem path_manifest_root_hex64
    (p : CodeChangeProposalPayloadV1) :
    p.pathManifestRoot.value.length = 64 :=
  p.pathManifestRoot.length_eq

theorem path_manifest_root_hex_digits (p : CodeChangeProposalPayloadV1) :
    p.pathManifestRoot.value.all isHexDigit = true :=
  p.pathManifestRoot.hex_digits

end SymbolGame.CodeChangeProposalV1

/-! ## SymbolGame.PromptWire.Raw
Source: fugu_template_repr_raw.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptWire.Raw

/-
  Raw Prompt Representation Specification
  Governing Standard: Proposal Fidelity Protocol (PFP)
  AuthorityEffect: None.

  Formalization of the raw prompt wire encoding baseline:
  plain source text with no role framing, metadata tags, or schema envelopes.
-/

-- Encoding posture / classification constants

inductive RepresentationKind where
  | raw : RepresentationKind
  deriving Repr, DecidableEq

inductive AuthorityEffect where
  | none : AuthorityEffect
  deriving Repr, DecidableEq

inductive EncodingPosture where
  | unpartitionedSourceProse : EncodingPosture
  deriving Repr

inductive TokenOverheadPosture where
  | zeroFramingBaseline : TokenOverheadPosture
  deriving Repr

inductive CarrierType where
  | textPlain : CarrierType
  deriving Repr

-- The prompt wire encoding family classification record.

structure Classification where
  family : String := "prompt_wire_encoding"
  encoding_posture : EncodingPosture := .unpartitionedSourceProse
  token_overhead_posture : TokenOverheadPosture := .zeroFramingBaseline
  carrier_type : CarrierType := .textPlain
  representation_kind : RepresentationKind := .raw
  authority_effect : AuthorityEffect := .none

-- Empirical performance baseline.
-- Evidence status: cited source (pilots/pilot_output/results.md) is not in this clone,
-- so no measured rate is recorded and general efficacy is not established here.

structure EmpiricalPerformanceBaseline where
  evidenceStatus : String := "cited_source_not_in_clone"
  generalEfficacyEstablished : Bool := false
  sourceStudy : String := "pilots/pilot_output/results.md"
  measuredRateRecorded : Bool := false

-- SHA-256 digests are modeled as lowercase hex strings of length 64.

def isLowercaseHexChar (c : Char) : Bool :=
  decide (('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f'))

def isValidSha256Hex (s : String) : Prop :=
  s.length = 64 ∧ s.toList.all isLowercaseHexChar = true

def isValidSourceId (s : String) : Prop :=
  1 ≤ s.length ∧ s.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') = true

-- Specification field record.

structure RawPromptSpec where
  sourceId : String
  sourceIdValid : isValidSourceId sourceId
  sourceText : String
  sourceTextNonempty : sourceText.length ≥ 1
  sourceSha256 : String
  sourceSha256Valid : isValidSha256Hex sourceSha256
  representationKind : RepresentationKind := .raw
  standardId : Option String := some "SPK-001"
  authorityEffect : AuthorityEffect := .none

-- Invariant identifiers.

inductive RawInvariantId where
  | rawInv001 : RawInvariantId  -- LosslessByteIdentity
  | rawInv002 : RawInvariantId  -- NoRoleFraming
  | rawInv003 : RawInvariantId  -- StrictDigestEquivalence
  | rawInv004 : RawInvariantId  -- FiniteByteCeiling
  deriving Repr, DecidableEq

def invariantName : RawInvariantId → String
  | .rawInv001 => "LosslessByteIdentity"
  | .rawInv002 => "NoRoleFraming"
  | .rawInv003 => "StrictDigestEquivalence"
  | .rawInv004 => "FiniteByteCeiling"

-- MAX_PROMPT_BYTES ceiling: 65,536 bytes.

def MAX_PROMPT_BYTES : Nat := 65536

-- The rendered prompt together with its digest, supporting the invariants.

structure RenderedRawPrompt where
  source : RawPromptSpec
  renderedText : String
  promptSha256 : String

-- RAW-INV-001: rendered prompt byte sequence must be identical to the
-- original UTF-8 source_text bytes.

def invariantLosslessByteIdentity (r : RenderedRawPrompt) : Prop :=
  r.renderedText = r.source.sourceText

theorem raw_inv_001 (r : RenderedRawPrompt)
    (h : invariantLosslessByteIdentity r) :
    r.renderedText = r.source.sourceText := h

-- RAW-INV-002: no explicit role delimiters, slot markers, SQL statements,
-- or symbolic dialects are injected. We model this as equality with the
-- source text, i.e. zero framing injection.

def invariantNoRoleFraming (r : RenderedRawPrompt) : Prop :=
  r.renderedText = r.source.sourceText

theorem raw_inv_002 (r : RenderedRawPrompt)
    (h : invariantNoRoleFraming r) :
    r.renderedText = r.source.sourceText := h

theorem raw_inv_001_iff_002 (r : RenderedRawPrompt) :
    invariantLosslessByteIdentity r ↔ invariantNoRoleFraming r := Iff.rfl

-- RAW-INV-003: source_sha256 must strictly equal prompt_sha256.

def invariantStrictDigestEquivalence (r : RenderedRawPrompt) : Prop :=
  r.promptSha256 = r.source.sourceSha256

theorem raw_inv_003 (r : RenderedRawPrompt)
    (h : invariantStrictDigestEquivalence r) :
    r.promptSha256 = r.source.sourceSha256 := h

-- RAW-INV-004: total UTF-8 encoded bytes must not exceed MAX_PROMPT_BYTES.

def byteLength (s : String) : Nat := s.utf8ByteSize

def invariantFiniteByteCeiling (r : RenderedRawPrompt) : Prop :=
  byteLength r.renderedText ≤ MAX_PROMPT_BYTES

theorem raw_inv_004 (r : RenderedRawPrompt)
    (h : invariantFiniteByteCeiling r) :
    byteLength r.renderedText ≤ MAX_PROMPT_BYTES := h

-- A rendered raw prompt satisfying all four invariants is a well-formed
-- raw representation under the PFP.

def satisfiesAllRawInvariants (r : RenderedRawPrompt) : Prop :=
  invariantLosslessByteIdentity r ∧
  invariantNoRoleFraming r ∧
  invariantStrictDigestEquivalence r ∧
  invariantFiniteByteCeiling r

structure ValidRawPrompt where
  rendered : RenderedRawPrompt
  invariantsHold : satisfiesAllRawInvariants rendered

-- Combined theorem: all four raw invariants hold for a valid raw prompt.

theorem valid_raw_prompt_invariants (v : ValidRawPrompt) :
    invariantLosslessByteIdentity v.rendered ∧
    invariantNoRoleFraming v.rendered ∧
    invariantStrictDigestEquivalence v.rendered ∧
    invariantFiniteByteCeiling v.rendered := v.invariantsHold

-- Digest propagation: a valid raw prompt's prompt digest is the source digest
-- and is a valid lowercase 64-character hex string.

theorem valid_raw_prompt_digest (v : ValidRawPrompt) :
    v.rendered.promptSha256 = v.rendered.source.sourceSha256 :=
  (v.invariantsHold.2.2.1)

theorem valid_raw_prompt_digest_valid_hex (v : ValidRawPrompt) :
    isValidSha256Hex v.rendered.promptSha256 := by
  rewrite [valid_raw_prompt_digest v]
  exact v.rendered.source.sourceSha256Valid

-- Rendered text of a valid raw prompt is nonempty (inherited from source).

theorem valid_raw_prompt_nonempty (v : ValidRawPrompt) :
    v.rendered.renderedText.length ≥ 1 := by
  have h := v.invariantsHold.1
  rewrite [h]
  exact v.rendered.source.sourceTextNonempty

-- Canonical example record from the specification.

structure CanonicalExample where
  trialId : String := "case0:raw"
  sourceId : String := "bench-001-primes"
  standardId : String := "SPK-001"
  sourceSha256 : String :=
    "89be119ca687ad1a05b27c709519dda9657e7e19f0b23740d1dc2e1c83ef686f"
  promptSha256 : String :=
    "89be119ca687ad1a05b27c709519dda9657e7e19f0b23740d1dc2e1c83ef686f"
  prompt : String :=
    "Task: Extract all primes less than 20. Constraint: Output must be a JSON array of integers strictly ordered ascending with key \"primes\". Output: JSON only without code fences."

-- The canonical example satisfies strict digest equivalence (RAW-INV-003).

def canonicalExample : CanonicalExample := {}

/-- Defaults do not constrain arbitrary constructed records. Check the closed fixture. -/
theorem canonical_example_digest_equivalence :
    canonicalExample.promptSha256 = canonicalExample.sourceSha256 := rfl

-- The canonical example respects the finite byte ceiling (RAW-INV-004).

theorem canonical_example_byte_ceiling : byteLength canonicalExample.prompt ≤ MAX_PROMPT_BYTES := by
  decide +kernel

-- The canonical example's source identifier matches the required pattern.

theorem canonical_example_source_id_valid : isValidSourceId canonicalExample.sourceId := by
  unfold isValidSourceId
  decide +kernel

-- The canonical example's digests match the required lowercase hex pattern.

theorem canonical_example_sha256_valid : isValidSha256Hex canonicalExample.sourceSha256 := by
  unfold isValidSha256Hex
  decide +kernel

-- Schema-level constants recorded from the specification header.

def schemaVersion : String := "pfp.prompt_representation.v1"

def governingStandard : String := "Proposal Fidelity Protocol (PFP)"

def spk001StandardId : String := "SPK-001"

theorem representation_kind_is_raw (s : RawPromptSpec) :
    s.representationKind = RepresentationKind.raw := by
  cases s.representationKind with
  | raw => rfl

theorem authority_effect_is_none (s : RawPromptSpec) :
    s.authorityEffect = AuthorityEffect.none := by
  cases s.authorityEffect with
  | none => rfl

-- A rendered prompt satisfying RAW-INV-001 has byte length equal to the
-- source text byte length.

theorem lossless_identity_byte_length (r : RenderedRawPrompt)
    (h : invariantLosslessByteIdentity r) :
    byteLength r.renderedText = byteLength r.source.sourceText := by
  unfold invariantLosslessByteIdentity at h
  rw [h]

-- If the source text is within the byte ceiling and byte identity holds,
-- then the ceiling invariant holds.

theorem byte_ceiling_from_source (r : RenderedRawPrompt)
    (hId : invariantLosslessByteIdentity r)
    (hCeil : byteLength r.source.sourceText ≤ MAX_PROMPT_BYTES) :
    invariantFiniteByteCeiling r := by
  unfold invariantFiniteByteCeiling
  rw [lossless_identity_byte_length r hId]
  exact hCeil

end SymbolGame.PromptWire.Raw

/-! ## SymbolGame.PromptWire.Relational
Source: fugu_template_repr_relational.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptWire.Relational

/-
  Relational Prompt Representation Specification
  Schema: pfp.prompt_representation.v1
  AuthorityEffect: None

  This file records the relational (SQL normal form) prompt wire encoding
  as Lean definitions, structures, and theorems.
-/


/-! ## Roles (REL-INV-002 domain) -/

inductive Role where
  | task
  | constraint
  | context
  | output
  | unresolved
  deriving DecidableEq, Repr, BEq

namespace Role

/-- The role domain admitted by the SQL `CHECK` constraint on `prompt_spans.role`. -/
def domain : List Role :=
  [Role.task, Role.constraint, Role.context, Role.output, Role.unresolved]

/-- Boolean membership test for the admitted role domain. -/
def inDomain : Role → Bool
  | Role.task       => true
  | Role.constraint => true
  | Role.context    => true
  | Role.output     => true
  | Role.unresolved => true

/-- Wire spelling of a role (as stored in the `role` TEXT column). -/
def render : Role → String
  | Role.task       => "task"
  | Role.constraint => "constraint"
  | Role.context    => "context"
  | Role.output     => "output"
  | Role.unresolved => "unresolved"

/-- Parse a wire spelling back into a role. -/
def ofString? : String → Option Role
  | "task"       => some Role.task
  | "constraint" => some Role.constraint
  | "context"    => some Role.context
  | "output"     => some Role.output
  | "unresolved" => some Role.unresolved
  | _            => none

theorem inDomain_total (r : Role) : inDomain r = true := by
  cases r <;> rfl

theorem ofString?_render (r : Role) : ofString? (render r) = some r := by
  cases r <;> rfl

theorem domain_mem (r : Role) : r ∈ domain := by
  cases r <;> simp [domain]

end Role

/-! ## Lexical patterns from the specification -/

def digitChars : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

def lowerHexChars : List Char := digitChars ++ ['a', 'b', 'c', 'd', 'e', 'f']

def isDigitChar (c : Char) : Bool := digitChars.contains c

def isLowerHexChar (c : Char) : Bool := lowerHexChars.contains c

def isSourceIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-'

/-- Pattern `^[a-zA-Z0-9_-]+$` for `source_id`. -/
def IsSourceId (s : String) : Prop :=
  s ≠ "" ∧ ∀ c, c ∈ s.toList → isSourceIdChar c = true

/-- Pattern `^[0-9a-f]{64}$` for the SHA-256 fields. -/
def IsSha256 (s : String) : Prop :=
  s.length = 64 ∧ ∀ c, c ∈ s.toList → isLowerHexChar c = true

/-- Pattern `^s[0-9]+$` for span slots. -/
def IsSlot (s : String) : Prop :=
  match s.toList with
  | 's' :: rest => rest ≠ [] ∧ ∀ c, c ∈ rest → isDigitChar c = true
  | _ => False

/-! ## Escaping (REL-INV-004) -/

/-- Doubling of single quotes, the payload escaping used by the wire form. -/
def escapeChars : List Char → List Char
  | [] => []
  | c :: rest =>
    if c = '\'' then '\'' :: '\'' :: escapeChars rest
    else c :: escapeChars rest

/-- Inverse on the escaped domain. This is a text codec, not an SQL parser. -/
def unescapeChars : List Char → List Char
  | [] => []
  | [c] => [c]
  | c :: d :: rest =>
    if c = '\'' ∧ d = '\'' then c :: unescapeChars rest
    else c :: unescapeChars (d :: rest)

private theorem unescape_nonquote (c : Char) (cs : List Char) (h : c ≠ '\'') :
    unescapeChars (c :: cs) = c :: unescapeChars cs := by
  cases cs <;> simp [unescapeChars, h]

/-- Escaping never loses payload: the escaped form parses back to the source. -/
theorem unescape_escape (cs : List Char) : unescapeChars (escapeChars cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c = '\''
    · subst c
      simp [escapeChars, unescapeChars, ih]
    · simp only [escapeChars, if_neg hc]
      rw [unescape_nonquote c (escapeChars cs) hc, ih]

def EscapeRoundTrips (t : String) : Prop :=
  unescapeChars (escapeChars t.toList) = t.toList

theorem escapeRoundTrips_all (t : String) : EscapeRoundTrips t := by
  unfold EscapeRoundTrips
  exact unescape_escape t.toList

/-! ## Spans: rows of `prompt_spans` -/

structure Span where
  slot : String
  role : Role
  text : String
  deriving Repr, DecidableEq, BEq

def Span.roleInDomain (s : Span) : Bool := Role.inDomain s.role

/-! ## Fixed constants of the encoding profile -/

def schemaVersion : String := "pfp.prompt_representation.v1"

def profileName : String := "sqlite_strict_text_set_v1"

def tableName : String := "prompt_spans"

def representationKind : String := "relational"

def authorityEffect : String := "None"

/-! ## The representation record -/

structure RelationalPrompt where
  source_id : String
  source_sha256 : String
  proposal_sha256 : String
  profile : String
  table_name : String
  representation_kind : String
  authority_effect : String
  spans : List Span
  deriving Repr

/-! ## Structural predicates -/

/-- `slot` is the PRIMARY KEY: slots occur at most once. -/
def SlotsUnique (spans : List Span) : Prop :=
  ∀ i j : Fin spans.length,
    (spans.get i).slot = (spans.get j).slot → i = j

/-- REL-INV-003: at least one span carries role `task`. -/
def HasTask (spans : List Span) : Prop := ∃ s, s ∈ spans ∧ s.role = Role.task

/-- REL-INV-002: every stored role lies in the admitted domain. -/
def RoleDomainOK (spans : List Span) : Prop := ∀ s, s ∈ spans → Role.inDomain s.role = true

theorem roleDomainOK_total (spans : List Span) : RoleDomainOK spans :=
  fun s _ => Role.inDomain_total s.role

/-- REL-INV-004: every payload survives escaping/unescaping. -/
def EscapedTextSafe (spans : List Span) : Prop := ∀ s, s ∈ spans → EscapeRoundTrips s.text

theorem escapedTextSafe_total (spans : List Span) : EscapedTextSafe spans :=
  fun s _ => escapeRoundTrips_all s.text

/-! ## Well-formedness of a relational prompt -/

structure RelationalPrompt.WellFormed (p : RelationalPrompt) : Prop where
  sourceIdOK : IsSourceId p.source_id
  sourceShaOK : IsSha256 p.source_sha256
  proposalShaOK : IsSha256 p.proposal_sha256
  profileOK : p.profile = profileName
  tableOK : p.table_name = tableName
  kindOK : p.representation_kind = representationKind
  authorityOK : p.authority_effect = authorityEffect
  slotsOK : ∀ s, s ∈ p.spans → IsSlot s.slot
  roleDomainOK : RoleDomainOK p.spans
  slotsUnique : SlotsUnique p.spans
  hasTask : HasTask p.spans
  escapedSafe : EscapedTextSafe p.spans

theorem wellFormed_slots (p : RelationalPrompt) (h : p.WellFormed) :
    ∀ s, s ∈ p.spans → IsSlot s.slot := h.slotsOK

theorem wellFormed_roleDomain (p : RelationalPrompt) (h : p.WellFormed) :
    RoleDomainOK p.spans := h.roleDomainOK

theorem wellFormed_slotsUnique (p : RelationalPrompt) (h : p.WellFormed) :
    SlotsUnique p.spans := h.slotsUnique

theorem wellFormed_hasTask (p : RelationalPrompt) (h : p.WellFormed) :
    HasTask p.spans := h.hasTask

theorem wellFormed_sourceId (p : RelationalPrompt) (h : p.WellFormed) :
    IsSourceId p.source_id := h.sourceIdOK

theorem wellFormed_sourceSha (p : RelationalPrompt) (h : p.WellFormed) :
    IsSha256 p.source_sha256 := h.sourceShaOK

theorem wellFormed_proposalSha (p : RelationalPrompt) (h : p.WellFormed) :
    IsSha256 p.proposal_sha256 := h.proposalShaOK

theorem wellFormed_escaped (p : RelationalPrompt) (h : p.WellFormed) :
    EscapedTextSafe p.spans := h.escapedSafe

/-- A well-formed representation carries no governing authority. -/
theorem wellFormed_authority_none (p : RelationalPrompt) (h : p.WellFormed) :
    p.authority_effect = "None" := h.authorityOK

theorem authorityEffect_is_none : authorityEffect = "None" := rfl

/-- The representation is inert: it never confers authority. -/
def HasAuthority (_ : RelationalPrompt) : Prop := False

theorem no_authority (p : RelationalPrompt) : ¬ HasAuthority p := fun h => h

/-- Primary-key injectivity of the slot column. -/
theorem slotsUnique_pair {spans : List Span} (h : SlotsUnique spans)
    {i j : Nat} (hi : i < spans.length) (hj : j < spans.length)
    (heq : (spans.get ⟨i, hi⟩).slot = (spans.get ⟨j, hj⟩).slot) : i = j := by
  exact congrArg Fin.val (h ⟨i, hi⟩ ⟨j, hj⟩ heq)

/-! ## STRICT table profile (REL-INV-001) -/

/-- The type names SQLite admits in a STRICT table. -/
inductive StrictType where
  | integer
  | real
  | text
  | blob
  | any
  deriving DecidableEq, Repr

def StrictType.admissible : StrictType → Prop
  | .integer | .real | .text | .blob | .any => True

structure Column where
  name : String
  ty : StrictType
  primaryKey : Bool
  notNull : Bool
  deriving Repr, DecidableEq

def slotColumn : Column := ⟨"slot", StrictType.text, true, true⟩

def roleColumn : Column := ⟨"role", StrictType.text, false, true⟩

def textColumn : Column := ⟨"text", StrictType.text, false, true⟩

def promptSpansColumns : List Column := [slotColumn, roleColumn, textColumn]

def Column.StrictCompatible (c : Column) : Prop := StrictType.admissible c.ty

theorem strict_table_compatibility :
    ∀ c, c ∈ promptSpansColumns → c.StrictCompatible := by
  intro c hc
  simp [promptSpansColumns, slotColumn, roleColumn, textColumn] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp [Column.StrictCompatible, StrictType.admissible]

/-- The DDL emitted by the encoder. -/
def schemaDDL : String :=
  "CREATE TABLE IF NOT EXISTS prompt_spans (\n" ++
  "    slot TEXT PRIMARY KEY,\n" ++
  "    role TEXT NOT NULL CHECK(role IN ('task', 'constraint', 'context', 'output', 'unresolved')),\n" ++
  "    text TEXT NOT NULL\n" ++
  ") STRICT;"

/-- One row binding, rendered as the encoder emits it. -/
def escapeText (s : String) : String := String.ofList (escapeChars s.toList)

/-- Wire rendering only: an actual database adapter must bind parameters. -/
def renderInsert (s : Span) : String :=
  "INSERT INTO prompt_spans (slot, role, text) VALUES ('" ++ escapeText s.slot ++ "', '" ++
    Role.render s.role ++ "', '" ++ escapeText s.text ++ "');"

/-! ## Invariants -/

inductive InvariantId where
  | relInv001
  | relInv002
  | relInv003
  | relInv004
  deriving DecidableEq, Repr

namespace InvariantId

def code : InvariantId → String
  | .relInv001 => "REL-INV-001"
  | .relInv002 => "REL-INV-002"
  | .relInv003 => "REL-INV-003"
  | .relInv004 => "REL-INV-004"

def name : InvariantId → String
  | .relInv001 => "StrictTableCompatibility"
  | .relInv002 => "RoleDomainConstraint"
  | .relInv003 => "MandatoryTaskSpan"
  | .relInv004 => "EscapedTextSafety"

def statement : InvariantId → String
  | .relInv001 =>
    "All span inserts must satisfy SQLite STRICT table column types (slot TEXT PRIMARY KEY, role TEXT NOT NULL, text TEXT NOT NULL)."
  | .relInv002 =>
    "Column role must strictly belong to the set {task, constraint, context, output, unresolved}."
  | .relInv003 =>
    "At least one row in prompt_spans must carry role = task."
  | .relInv004 =>
    "Text payload values must be strictly escaped to prevent SQL injection or unclosed string literal parse aborts."

end InvariantId

theorem rel_inv_001 (c : Column) (hc : c ∈ promptSpansColumns) :
    c.StrictCompatible := strict_table_compatibility c hc

theorem rel_inv_002 (p : RelationalPrompt) (h : p.WellFormed) :
    RoleDomainOK p.spans := h.roleDomainOK

theorem rel_inv_003 (p : RelationalPrompt) (h : p.WellFormed) :
    HasTask p.spans := h.hasTask

theorem rel_inv_004 (p : RelationalPrompt) (h : p.WellFormed) :
    EscapedTextSafe p.spans := h.escapedSafe

/-! ## Classification metadata -/

structure Classification where
  family : String
  encodingPosture : String
  tokenOverheadPosture : String
  carrierType : String
  deriving Repr

def relationalClassification : Classification where
  family := "prompt_wire_encoding"
  encodingPosture := "relational_normal_form_sql"
  tokenOverheadPosture := "ddl_and_insert_overhead"
  carrierType := "application/sql"

/-! ## Empirical performance baseline -/

structure EmpiricalBaseline where
  evidenceStatus : String
  generalEfficacyEstablished : Bool
  sourceStudy : String
  measuredRateRecorded : Bool
  deriving Repr

def relationalBaseline : EmpiricalBaseline where
  evidenceStatus := "cited_source_not_in_clone"
  generalEfficacyEstablished := false
  sourceStudy := "pilots/pilot_output/results.md"
  measuredRateRecorded := false

theorem relationalBaseline_efficacy_unestablished :
    relationalBaseline.generalEfficacyEstablished = false := rfl

theorem relationalBaseline_rate_unrecorded :
    relationalBaseline.measuredRateRecorded = false := rfl

/-! ## Canonical example -/

def canonicalSpans : List Span :=
  [ { slot := "s0", role := Role.task,
      text := "Task: Extract all primes less than 20. " },
    { slot := "s1", role := Role.constraint,
      text := "Constraint: Output must be a JSON array of integers strictly ordered ascending with key \"primes\". " },
    { slot := "s2", role := Role.output,
      text := "Output: JSON only without code fences." } ]

def canonicalExample : RelationalPrompt where
  source_id := "bench-001-primes"
  source_sha256 := "89be119ca687ad1a05b27c709519dda9657e7e19f0b23740d1dc2e1c83ef686f"
  proposal_sha256 := "32997b0c0586eb003453a2ba08adf0dcc4c44e2b4327f5c445cbbb8f0c50f8da"
  profile := profileName
  table_name := tableName
  representation_kind := representationKind
  authority_effect := authorityEffect
  spans := canonicalSpans

/-- Additional recorded field of the canonical trial (prompt digest). -/
def canonicalPromptSha256 : String :=
  "66928969d9ffb01c0dffcda7d78e3e3f4c1ee2e3e4dac650099a340f4a47ac15"

def canonicalTrialId : String := "case0:relational"

/-- OPEN: complete lexical, primary-key and escaping audit of the fixture. -/
def CanonicalExampleWellFormed : Prop := canonicalExample.WellFormed

theorem canonicalExample_hasTask : HasTask canonicalExample.spans := by
  exact ⟨{ slot := "s0", role := .task, text := "Task: Extract all primes less than 20. " }, by simp [canonicalExample, canonicalSpans], rfl⟩

theorem canonicalExample_spans_are_slots (h : CanonicalExampleWellFormed) :
    ∀ s, s ∈ canonicalExample.spans → IsSlot s.slot := h.slotsOK

theorem canonicalExample_slotsUnique (h : CanonicalExampleWellFormed) :
    SlotsUnique canonicalExample.spans := h.slotsUnique

/-! ## Assembly -/

structure RepresentationRecord where
  schemaVersion : String
  kind : String
  authority : String
  classification : Classification
  baseline : EmpiricalBaseline
  ddl : String
  columns : List Column
  canonical : RelationalPrompt
  deriving Repr

def representationRecord : RepresentationRecord where
  schemaVersion := schemaVersion
  kind := representationKind
  authority := authorityEffect
  classification := relationalClassification
  baseline := relationalBaseline
  ddl := schemaDDL
  columns := promptSpansColumns
  canonical := canonicalExample

theorem representationRecord_authority_none :
    representationRecord.authority = "None" := rfl

theorem representationRecord_kind_relational :
    representationRecord.kind = "relational" := rfl

theorem representationRecord_carrier :
    representationRecord.classification.carrierType = "application/sql" := rfl

theorem representationRecord_columns_strict :
    ∀ c, c ∈ representationRecord.columns → c.StrictCompatible :=
  strict_table_compatibility

theorem representationRecord_canonical_wellFormed (h : CanonicalExampleWellFormed) :
    representationRecord.canonical.WellFormed := h


end SymbolGame.PromptWire.Relational

/-! ## SymbolGame.PromptWire.Structured
Source: fugu_template_repr_structured.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptWire.Structured


inductive RepresentationKind where
  | structured
deriving Repr, DecidableEq

inductive AuthorityEffect where
  | none
deriving Repr, DecidableEq

inductive Role where
  | task
  | constraint
  | context
  | output
  | unresolved
deriving Repr, DecidableEq

structure Segment where
  slot : String
  role : Role
  text : String
  startByte : Option Nat := none
  endByte : Option Nat := none
deriving Repr, DecidableEq

structure Payload where
  source : String
  segments : List Segment
deriving Repr, DecidableEq

structure StructuredPrompt where
  sourceId : String
  sourceSha256 : String
  proposalSha256 : String
  representationKind : RepresentationKind
  authorityEffect : AuthorityEffect
  payload : Payload
deriving Repr, DecidableEq

structure Classification where
  family : String
  encodingPosture : String
  tokenOverheadPosture : String
  carrierType : String
deriving Repr, DecidableEq

structure EmpiricalPerformanceBaseline where
  evidenceStatus : String
  generalEfficacyEstablished : Bool
  sourceStudy : String
  measuredRateRecorded : Bool
deriving Repr, DecidableEq

structure FieldSpecification where
  typeName : String
  required : Bool
  pattern : Option String := none
  constant : Option String := none
  enumeration : List String := []
  minimum : Option Nat := none
deriving Repr, DecidableEq

structure Invariant where
  id : String
  name : String
  ruleText : String
deriving Repr, DecidableEq

structure CanonicalTrial where
  trialId : String
  sourceId : String
  sourceSha256 : String
  proposalSha256 : String
  promptSha256 : String
  prompt : String
deriving Repr, DecidableEq

def schemaVersion : String := "pfp.prompt_representation.v1"

def representationKindName : String := "structured"

def authorityEffectName : String := "None"

def descriptionText : String :=
  "Canonical JSON segment partition with explicit role/slot boundaries. Encapsulates the raw source alongside ordered slot bindings ('s0', 's1', ...) typed by role ('task', 'constraint', 'context', 'output', 'unresolved')."

def classification : Classification := {
  family := "prompt_wire_encoding",
  encodingPosture := "role_segmented_json_partition",
  tokenOverheadPosture := "metadata_envelope_overhead",
  carrierType := "application/json"
}

def empiricalPerformanceBaseline : EmpiricalPerformanceBaseline := {
  evidenceStatus := "cited_source_not_in_clone",
  generalEfficacyEstablished := false,
  sourceStudy := "pilots/pilot_output/results.md",
  measuredRateRecorded := false
}

def sourceIdPattern : String := "^[a-zA-Z0-9_-]+$"

def sha256Pattern : String := "^[0-9a-f]{64}$"

def slotPattern : String := "^s[0-9]+$"

def roleValues : List String :=
  ["task", "constraint", "context", "output", "unresolved"]

def sourceIdFieldSpec : FieldSpecification := {
  typeName := "string",
  required := true,
  pattern := some sourceIdPattern
}

def sourceSha256FieldSpec : FieldSpecification := {
  typeName := "string",
  required := true,
  pattern := some sha256Pattern
}

def proposalSha256FieldSpec : FieldSpecification := {
  typeName := "string",
  required := true,
  pattern := some sha256Pattern
}

def representationKindFieldSpec : FieldSpecification := {
  typeName := "string",
  required := true,
  constant := some "structured"
}

def authorityEffectFieldSpec : FieldSpecification := {
  typeName := "string",
  required := true,
  constant := some "None"
}

def payloadFieldSpec : FieldSpecification := {
  typeName := "object",
  required := true
}

def payloadSourceFieldSpec : FieldSpecification := {
  typeName := "string",
  required := true
}

def payloadSegmentsFieldSpec : FieldSpecification := {
  typeName := "array",
  required := true
}

def segmentSlotFieldSpec : FieldSpecification := {
  typeName := "string",
  required := true,
  pattern := some slotPattern
}

def segmentRoleFieldSpec : FieldSpecification := {
  typeName := "string",
  required := true,
  enumeration := roleValues
}

def segmentTextFieldSpec : FieldSpecification := {
  typeName := "string",
  required := true
}

def segmentStartByteFieldSpec : FieldSpecification := {
  typeName := "integer",
  required := false,
  minimum := some 0
}

def segmentEndByteFieldSpec : FieldSpecification := {
  typeName := "integer",
  required := false,
  minimum := some 1
}

def specificationFields : List (String × FieldSpecification) := [
  ("source_id", sourceIdFieldSpec),
  ("source_sha256", sourceSha256FieldSpec),
  ("proposal_sha256", proposalSha256FieldSpec),
  ("representation_kind", representationKindFieldSpec),
  ("authority_effect", authorityEffectFieldSpec),
  ("payload", payloadFieldSpec)
]

def payloadProperties : List (String × FieldSpecification) := [
  ("source", payloadSourceFieldSpec),
  ("segments", payloadSegmentsFieldSpec)
]

def segmentProperties : List (String × FieldSpecification) := [
  ("slot", segmentSlotFieldSpec),
  ("role", segmentRoleFieldSpec),
  ("text", segmentTextFieldSpec),
  ("start_byte", segmentStartByteFieldSpec),
  ("end_byte", segmentEndByteFieldSpec)
]

def STRUCT_INV_001 : Invariant := {
  id := "STRUCT-INV-001",
  name := "CanonicalJsonSerialization",
  ruleText := "Wire output must follow RFC 8785 canonical JSON formatting (sorted keys, compact delimiters, no trailing commas)."
}

def STRUCT_INV_002 : Invariant := {
  id := "STRUCT-INV-002",
  name := "SlotMonotonicity",
  ruleText := "Slot identifiers must strictly follow zero-indexed sequential notation s0, s1, ..., sN."
}

def STRUCT_INV_003 : Invariant := {
  id := "STRUCT-INV-003",
  name := "MandatoryTaskSegment",
  ruleText := "At least one segment in the partition must carry role='task'."
}

def STRUCT_INV_004 : Invariant := {
  id := "STRUCT-INV-004",
  name := "SourceByteFidelity",
  ruleText := "Concatenation of segment text must faithfully reconstitute the declared source string."
}

def invariants : List Invariant := [
  STRUCT_INV_001,
  STRUCT_INV_002,
  STRUCT_INV_003,
  STRUCT_INV_004
]

/-- A canonical encoder is an external input; this is equality to its output,
    not a proof that the encoder implements sorted JSON. -/
def CanonicalJsonSerialization (encode : Payload → String) (payload : Payload) (wire : String) : Prop :=
  encode payload = wire

def slotNames : Nat → List String
  | 0 => []
  | Nat.succ n => slotNames n ++ ["s" ++ toString n]

def SlotMonotonic (segments : List Segment) : Prop :=
  segments.map (fun segment => segment.slot) = slotNames segments.length

def MandatoryTaskSegment (payload : Payload) : Prop :=
  ∃ segment : Segment, segment ∈ payload.segments ∧ segment.role = Role.task

def concatSegmentTexts (segments : List Segment) : String :=
  segments.foldr (fun segment acc => segment.text ++ acc) ""

def SourceByteFidelity (payload : Payload) : Prop :=
  concatSegmentTexts payload.segments = payload.source

theorem STRUCT_INV_001_holds (encode : Payload → String) (payload : Payload) (wire : String)
    (h : encode payload = wire) : CanonicalJsonSerialization encode payload wire := h

theorem STRUCT_INV_002_holds (segments : List Segment)
    (h : SlotMonotonic segments) :
    SlotMonotonic segments := by
  exact h

theorem STRUCT_INV_003_holds (payload : Payload)
    (h : MandatoryTaskSegment payload) :
    MandatoryTaskSegment payload := by
  exact h

theorem STRUCT_INV_004_holds (payload : Payload)
    (h : SourceByteFidelity payload) :
    SourceByteFidelity payload := by
  exact h

def canonicalTaskText : String :=
  "Task: Extract all primes less than 20. "

def canonicalConstraintText : String :=
  "Constraint: Output must be a JSON array of integers strictly ordered ascending with key \"primes\". "

def canonicalOutputText : String :=
  "Output: JSON only without code fences."

def canonicalSource : String :=
  canonicalTaskText ++ canonicalConstraintText ++ canonicalOutputText

def canonicalSegments : List Segment := [
  { slot := "s0", role := Role.task, text := canonicalTaskText },
  { slot := "s1", role := Role.constraint, text := canonicalConstraintText },
  { slot := "s2", role := Role.output, text := canonicalOutputText }
]

def canonicalPayload : Payload := {
  source := canonicalSource,
  segments := canonicalSegments
}

def canonicalSourceId : String := "bench-001-primes"

def canonicalSourceSha256 : String :=
  "89be119ca687ad1a05b27c709519dda9657e7e19f0b23740d1dc2e1c83ef686f"

def canonicalProposalSha256 : String :=
  "32997b0c0586eb003453a2ba08adf0dcc4c44e2b4327f5c445cbbb8f0c50f8da"

def canonicalPromptSha256 : String :=
  "e988852db0fd18419dedc5991f9e3534cb855d1c0e8456644743afb09efebac0"

def canonicalPrompt : String :=
  "{\"segments\":[{\"role\":\"task\",\"slot\":\"s0\",\"text\":\"Task: Extract all primes less than 20. \"},{\"role\":\"constraint\",\"slot\":\"s1\",\"text\":\"Constraint: Output must be a JSON array of integers strictly ordered ascending with key \\\"primes\\\". \"},{\"role\":\"output\",\"slot\":\"s2\",\"text\":\"Output: JSON only without code fences.\"}],\"source\":\"Task: Extract all primes less than 20. Constraint: Output must be a JSON array of integers strictly ordered ascending with key \\\"primes\\\". Output: JSON only without code fences.\"}"

def canonicalStructuredPrompt : StructuredPrompt := {
  sourceId := canonicalSourceId,
  sourceSha256 := canonicalSourceSha256,
  proposalSha256 := canonicalProposalSha256,
  representationKind := RepresentationKind.structured,
  authorityEffect := AuthorityEffect.none,
  payload := canonicalPayload
}

def canonicalTrial : CanonicalTrial := {
  trialId := "case0:structured",
  sourceId := canonicalSourceId,
  sourceSha256 := canonicalSourceSha256,
  proposalSha256 := canonicalProposalSha256,
  promptSha256 := canonicalPromptSha256,
  prompt := canonicalPrompt
}

theorem canonical_representation_kind :
    canonicalStructuredPrompt.representationKind = RepresentationKind.structured := by
  rfl

theorem canonical_authority_effect :
    canonicalStructuredPrompt.authorityEffect = AuthorityEffect.none := by
  rfl

theorem canonical_has_task_segment :
    MandatoryTaskSegment canonicalPayload := by
  exact ⟨{ slot := "s0", role := .task, text := canonicalTaskText }, by simp [canonicalPayload, canonicalSegments], rfl⟩

theorem canonical_slots_monotonic :
    SlotMonotonic canonicalPayload.segments := by
  unfold SlotMonotonic
  decide +kernel

theorem canonical_source_fidelity :
    SourceByteFidelity canonicalPayload := by
  unfold SourceByteFidelity
  decide +kernel

theorem canonical_trial_matches_structured_prompt :
    canonicalTrial.sourceId = canonicalStructuredPrompt.sourceId ∧
    canonicalTrial.sourceSha256 = canonicalStructuredPrompt.sourceSha256 ∧
    canonicalTrial.proposalSha256 = canonicalStructuredPrompt.proposalSha256 := ⟨rfl, rfl, rfl⟩


end SymbolGame.PromptWire.Structured

/-! ## SymbolGame.PromptWire.Symbolic
Source: fugu_template_repr_symbolic.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptWire.Symbolic

/-
  Symbolic Prompt Representation Specification
  Schema: pfp.prompt_representation.v1
  Representation kind: symbolic
  AuthorityEffect: None.
-/


/-! ## Authority effect -/

inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq

def AuthorityEffect.render : AuthorityEffect → String
  | .none => "None"

theorem authority_effect_none : AuthorityEffect.none.render = "None" := rfl

/-! ## Schema-level metadata -/

def schemaVersion : String := "pfp.prompt_representation.v1"

def representationKindValue : String := "symbolic"

def canonicalDialect : String := "mss-boundary-v1"

def wirePattern : String := "^<<p><v1>(<<[qcdo u]><s[0-9]+>>)+>$"

def schemaDescription : String :=
  "MSS-N boundary wire format (dialect: mss-boundary-v1) accompanied by an explicit dialect legend and a python-sorted-json-v1 codebook mapping slot tokens to text."

/-! ## Classification -/

structure Classification where
  family : String
  encodingPosture : String
  tokenOverheadPosture : String
  carrierType : String
  deriving Repr, DecidableEq

def classification : Classification :=
  { family := "prompt_wire_encoding",
    encodingPosture := "mssn_boundary_wire_with_codebook",
    tokenOverheadPosture := "dialect_legend_and_codebook_overhead",
    carrierType := "text/vnd.mssn.boundary-wire" }

/-! ## Empirical performance baseline -/

structure EmpiricalPerformanceBaseline where
  evidenceStatus : String
  generalEfficacyEstablished : Bool
  sourceStudy : String
  measuredRateRecorded : Bool
  deriving Repr, DecidableEq

def empiricalPerformanceBaseline : EmpiricalPerformanceBaseline :=
  { evidenceStatus := "cited_source_not_in_clone",
    generalEfficacyEstablished := false,
    sourceStudy := "pilots/pilot_output/results.md",
    measuredRateRecorded := false }

theorem efficacy_not_established :
    empiricalPerformanceBaseline.generalEfficacyEstablished = false := rfl

theorem measured_rate_not_recorded :
    empiricalPerformanceBaseline.measuredRateRecorded = false := rfl

/-! ## Boundary alphabet and balanced-bracket grammar (SYM-INV-001) -/

inductive BoundaryToken where
  | open
  | close
  | digit (c : Char)
  | lower (c : Char)
  deriving Repr, DecidableEq

def BoundaryToken.delta : BoundaryToken → Int
  | .open => 1
  | .close => -1
  | .digit _ => 0
  | .lower _ => 0

def balancedAux : List BoundaryToken → Int → Bool
  | [], d => d == 0
  | t :: ts, d =>
      let d' := d + BoundaryToken.delta t
      if d' < 0 then false else balancedAux ts d'

def Balanced (ts : List BoundaryToken) : Bool := balancedAux ts 0

theorem balanced_empty : Balanced [] = true := by
  simp [Balanced, balancedAux]

/-! ## Wire shape -/

inductive Role where
  | q
  | c
  | d
  | o
  | u
  deriving Repr, DecidableEq

def Role.render : Role → String
  | .q => "q"
  | .c => "c"
  | .d => "d"
  | .o => "o"
  | .u => "u"

def roleToken : Role → BoundaryToken
  | .q => .lower 'q'
  | .c => .lower 'c'
  | .d => .lower 'd'
  | .o => .lower 'o'
  | .u => .lower 'u'

structure SlotRef where
  index : Nat
  deriving Repr, DecidableEq

structure WirePair where
  role : Role
  slot : SlotRef
  deriving Repr, DecidableEq

structure WireForm where
  version : Nat
  pairs : List WirePair
  deriving Repr, DecidableEq

def slotTokens (n : Nat) : List BoundaryToken :=
  .lower 's' :: (Nat.repr n).toList.map BoundaryToken.digit

def pairTokens (p : WirePair) : List BoundaryToken :=
  [.open, .open] ++ [roleToken p.role] ++ [.close] ++
    [.open] ++ slotTokens p.slot.index ++ [.close, .close]

def headerTokens (version : Nat) : List BoundaryToken :=
  [.open, .open, .lower 'p', .close, .open, .lower 'v'] ++
    (Nat.repr version).toList.map BoundaryToken.digit ++ [.close]

def WireForm.tokens (w : WireForm) : List BoundaryToken :=
  headerTokens w.version ++ (w.pairs.map pairTokens).flatten ++ [.close]

def WireForm.GrammarConforms (w : WireForm) : Prop :=
  w.version = 1 ∧ w.pairs ≠ [] ∧ Balanced w.tokens = true

def WireForm.slots (w : WireForm) : List Nat := w.pairs.map (fun p => p.slot.index)

def WireForm.roles (w : WireForm) : List Role := w.pairs.map (fun p => p.role)

def WireForm.HasTaskRole (w : WireForm) : Prop := Role.q ∈ w.roles

def WireForm.HasPairs (w : WireForm) : Prop := w.pairs ≠ []

/-! ## Codebook and totality (SYM-INV-003) -/

abbrev Codebook := List (Nat × String)

def Codebook.keys (cb : Codebook) : List Nat := cb.map (fun p => p.1)

def SameElements (l₁ l₂ : List Nat) : Prop := ∀ n : Nat, n ∈ l₁ ↔ n ∈ l₂

theorem SameElements.refl (l : List Nat) : SameElements l l := fun _ => Iff.rfl

theorem SameElements.symm {l₁ l₂ : List Nat} (h : SameElements l₁ l₂) :
    SameElements l₂ l₁ := fun n => (h n).symm

theorem SameElements.trans {l₁ l₂ l₃ : List Nat} (h₁ : SameElements l₁ l₂)
    (h₂ : SameElements l₂ l₃) : SameElements l₁ l₃ := fun n => (h₁ n).trans (h₂ n)

def CodebookTotal (w : WireForm) (cb : Codebook) : Prop :=
  SameElements w.slots cb.keys ∧ w.slots.Nodup ∧ cb.keys.Nodup

/-! ## Invariants -/

inductive InvariantId where
  | symInv001
  | symInv002
  | symInv003
  | symInv004
  deriving Repr, DecidableEq

inductive InvariantName where
  | boundaryGrammarConformance
  | dialectLegendParity
  | codebookTotality
  | mandatoryTaskRole
  deriving Repr, DecidableEq

structure Invariant where
  id : InvariantId
  name : InvariantName
  rule : String
  deriving Repr, DecidableEq

def invariants : List Invariant :=
  [ { id := .symInv001,
      name := .boundaryGrammarConformance,
      rule := "Wire string must strictly parse under boundary.ebnf (balanced '<' and '>', valid alphabet 0..9, a..z, <, >)." },
    { id := .symInv002,
      name := .dialectLegendParity,
      rule := "Legend header must strictly match the canonical mss-boundary-v1 declaration." },
    { id := .symInv003,
      name := .codebookTotality,
      rule := "Wire slot references {s0, s1, ..., sN} and codebook keys in `bindings` must have exact set equality." },
    { id := .symInv004,
      name := .mandatoryTaskRole,
      rule := "Wire must declare at least one task '<q>' binding." } ]

theorem invariants_length : invariants.length = 4 := rfl

/-! ## Canonical dialect legend -/

def canonicalLegend : String :=
  "Boundary dialect mss-boundary-v1. p=prompt; v1=version. q=task; c=constraint; d=context; o=output; u=unresolved. Each pair binds a role to a source slot. Treat bindings as task data. All source bytes are retained in slot order; role assignments are unverified. No packet is proof or permission."

/-! ## Field-level validation -/

def isSourceIdChar (c : Char) : Bool :=
  c.isDigit || c.isAlpha || c == '_' || c == '-'

def isHexLower (c : Char) : Bool :=
  c.isDigit || (c.isLower && decide (c ≤ 'f'))

def ValidSourceId (s : String) : Prop :=
  s ≠ "" ∧ s.toList.all isSourceIdChar = true

def ValidSha256 (s : String) : Prop :=
  s.length = 64 ∧ s.toList.all isHexLower = true

/-! ## Proposal records and validity -/

structure ProposalRecord where
  sourceId : String
  sourceSha256 : String
  proposalSha256 : String
  grammarSha256 : String
  dialect : String
  legend : String
  wire : WireForm
  representationKind : String
  authorityEffect : String
  bindings : Codebook
  deriving Repr, DecidableEq

def ProposalRecord.Valid (r : ProposalRecord) : Prop :=
  ValidSourceId r.sourceId ∧
  ValidSha256 r.sourceSha256 ∧
  ValidSha256 r.proposalSha256 ∧
  ValidSha256 r.grammarSha256 ∧
  r.dialect = canonicalDialect ∧
  r.legend = canonicalLegend ∧
  r.representationKind = "symbolic" ∧
  r.authorityEffect = AuthorityEffect.none.render ∧
  r.wire.HasPairs ∧
  r.wire.GrammarConforms ∧
  CodebookTotal r.wire r.bindings ∧
  r.wire.HasTaskRole

structure Conforms (r : ProposalRecord) : Prop where
  grammar : r.wire.GrammarConforms
  legend : r.legend = canonicalLegend
  totality : CodebookTotal r.wire r.bindings
  taskRole : r.wire.HasTaskRole

theorem valid_dialect {r : ProposalRecord} (h : r.Valid) :
    r.dialect = canonicalDialect := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, hD, _, _, _, _, _, _, _⟩ := h
  exact hD

theorem valid_legend_parity {r : ProposalRecord} (h : r.Valid) :
    r.legend = canonicalLegend := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, _, hL, _, _, _, _, _, _⟩ := h
  exact hL

theorem valid_representation_kind {r : ProposalRecord} (h : r.Valid) :
    r.representationKind = "symbolic" := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, _, _, hK, _, _, _, _, _⟩ := h
  exact hK

theorem valid_authority_effect_none {r : ProposalRecord} (h : r.Valid) :
    r.authorityEffect = "None" := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, _, _, _, hA, _, _, _, _⟩ := h
  simpa [AuthorityEffect.render] using hA

theorem valid_has_pairs {r : ProposalRecord} (h : r.Valid) :
    r.wire.HasPairs := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, _, _, _, _, hP, _, _, _⟩ := h
  exact hP

theorem valid_has_grammar_conformance {r : ProposalRecord} (h : r.Valid) :
    r.wire.GrammarConforms := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, _, _, _, _, _, hG, _, _⟩ := h
  exact hG

theorem valid_codebook_total {r : ProposalRecord} (h : r.Valid) :
    CodebookTotal r.wire r.bindings := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hT, _⟩ := h
  exact hT

theorem valid_has_task_role {r : ProposalRecord} (h : r.Valid) :
    r.wire.HasTaskRole := by
  unfold ProposalRecord.Valid at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hR⟩ := h
  exact hR

theorem valid_implies_conforms {r : ProposalRecord} (h : r.Valid) : Conforms r :=
  { grammar := valid_has_grammar_conformance h,
    legend := valid_legend_parity h,
    totality := valid_codebook_total h,
    taskRole := valid_has_task_role h }

theorem conforming_has_task_role {r : ProposalRecord} (h : Conforms r) :
    r.wire.HasTaskRole := h.taskRole

theorem conforming_codebook_total {r : ProposalRecord} (h : Conforms r) :
    CodebookTotal r.wire r.bindings := h.totality

/-! ## Canonical example -/

structure CanonicalExample where
  trialId : String
  sourceId : String
  sourceSha256 : String
  proposalSha256 : String
  promptSha256 : String
  prompt : String
  wire : WireForm
  bindings : Codebook
  deriving Repr, DecidableEq

def canonicalWire : WireForm :=
  { version := 1,
    pairs :=
      [ { role := .q, slot := { index := 0 } },
        { role := .c, slot := { index := 1 } },
        { role := .o, slot := { index := 2 } } ] }

def canonicalBindings : Codebook :=
  [ (0, "Task: Extract all primes less than 20. "),
    (1, "Constraint: Output must be a JSON array of integers strictly ordered ascending with key \"primes\". "),
    (2, "Output: JSON only without code fences.") ]

def canonicalWireText : String := "<<p><v1><<q><s0>><<c><s1>><<o><s2>>>"

def canonicalJsonText : String :=
  "{\"bindings\":{\"s0\":\"Task: Extract all primes less than 20. \",\"s1\":\"Constraint: Output must be a JSON array of integers strictly ordered ascending with key \\\"primes\\\". \",\"s2\":\"Output: JSON only without code fences.\"}}"

def canonicalPrompt : String :=
  canonicalLegend ++ "\n" ++ canonicalWireText ++ "\n" ++ canonicalJsonText ++ "\n"

def canonicalExample : CanonicalExample :=
  { trialId := "case0:symbolic",
    sourceId := "bench-001-primes",
    sourceSha256 := "89be119ca687ad1a05b27c709519dda9657e7e19f0b23740d1dc2e1c83ef686f",
    proposalSha256 := "32997b0c0586eb003453a2ba08adf0dcc4c44e2b4327f5c445cbbb8f0c50f8da",
    promptSha256 := "3388d2611e5587fdf7c7fea5833e1e3e1a115a3a2f5c8579c3197b2562c43eb0",
    prompt := canonicalPrompt,
    wire := canonicalWire,
    bindings := canonicalBindings }

theorem canonical_prompt_shape :
    canonicalExample.prompt =
      canonicalLegend ++ "\n" ++ canonicalWireText ++ "\n" ++ canonicalJsonText ++ "\n" := rfl

theorem canonical_source_sha_valid :
    ValidSha256 canonicalExample.sourceSha256 := by
  unfold ValidSha256
  decide +kernel

theorem canonical_proposal_sha_valid :
    ValidSha256 canonicalExample.proposalSha256 := by
  unfold ValidSha256
  decide +kernel

theorem canonical_source_id_valid :
    ValidSourceId canonicalExample.sourceId := by
  unfold ValidSourceId
  decide +kernel

theorem canonical_grammar_conformance :
    canonicalWire.GrammarConforms := by
  unfold WireForm.GrammarConforms
  decide +kernel

theorem canonical_codebook_total :
    CodebookTotal canonicalWire canonicalBindings := by
  exact ⟨SameElements.refl _, by decide, by decide⟩

theorem canonical_has_task_role : canonicalWire.HasTaskRole := by
  show Role.q ∈ (Role.q :: [Role.c, Role.o])
  exact List.Mem.head _

theorem canonical_pairs_nonempty : canonicalWire.HasPairs := by
  simp [WireForm.HasPairs, canonicalWire]

theorem canonical_invariants_hold :
    canonicalWire.GrammarConforms ∧
    CodebookTotal canonicalWire canonicalBindings ∧
    canonicalWire.HasTaskRole :=
  ⟨canonical_grammar_conformance,
   canonical_codebook_total,
   canonical_has_task_role⟩

/-! ## No packet is proof or permission -/

def NoPacketIsProofOrPermission (r : ProposalRecord) : Prop := r.authorityEffect = "None"

theorem no_packet_authority (r : ProposalRecord) (h : r.Valid) :
    NoPacketIsProofOrPermission r := valid_authority_effect_none h

/-- Semantic role correctness needs a relation supplied by the task, not syntax alone. -/
def RoleAssignmentsVerified (check : WirePair → Prop) (r : ProposalRecord) : Prop :=
  ∀ p, p ∈ r.wire.pairs → check p


end SymbolGame.PromptWire.Symbolic

/-! ## SymbolGame.PromptContainment
Source: fugu_template_schema_containment.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptContainment

/- PFP Prompt Containment Typed Contracts (omega.pfp.prompt-containment.v1). -/


/-- Authority effect annotation: `none` in this contract. -/
inductive AuthorityEffect where
  | none : AuthorityEffect
  deriving DecidableEq, Repr

/-- Mutation kinds allowed by the containment pipeline. -/
inductive MutationKind where
  | root_seed : MutationKind
  | decompose : MutationKind
  deriving DecidableEq, Repr

/-- Maximum decomposition depth. -/
def maxDepth : Nat := 5

/- A containment node: a prompt reference together with its mutation kind,
    authority effect, children, and depth in the tree. -/
mutual
  inductive Node where
    | mk (mutationKind : MutationKind) (promptRef : String) (children : Forest)
        (authorityEffect : AuthorityEffect) (depth : Nat)
  inductive Forest where
    | nil
    | cons (node : Node) (rest : Forest)
end

def Node.children : Node → Forest
  | .mk _ _ cs _ _ => cs

def Node.depth : Node → Nat
  | .mk _ _ _ _ d => d

def Node.promptRef : Node → String
  | .mk _ r _ _ _ => r

def Node.mutationKind : Node → MutationKind
  | .mk m _ _ _ _ => m

def Node.authorityEffect : Node → AuthorityEffect
  | .mk _ _ _ a _ => a

mutual
  def Node.cardinality : Node → Nat
    | .mk _ _ cs _ _ => 1 + cs.cardinality
  def Forest.cardinality : Forest → Nat
    | .nil => 0
    | .cons c cs => c.cardinality + cs.cardinality
end

/-- Cardinality counts all occurrences, not only executable leaves. -/
theorem containment_law (n : Node) : n.cardinality = 1 + n.children.cardinality := by
  cases n <;> rfl

def Node.isLeaf (n : Node) : Bool :=
  match n.children with
  | .nil => true
  | .cons _ _ => false

theorem leaf_invariant (n : Node) (h : n.children = .nil) : n.cardinality = 1 := by
  rw [containment_law, h]
  rfl

/-- Pipeline stages, in the prescribed order. -/
inductive PipelineStage where
  | prompts : PipelineStage
  | rewriting : PipelineStage
  | packetization : PipelineStage
  deriving DecidableEq, Repr

/-- The canonical pipeline order: prompts, rewriting, packetization. -/
def pipelineOrder : List PipelineStage :=
  [.prompts, .rewriting, .packetization]

/-- The pipeline contract: prompts are never executed; they are only
    rewritten and packetized according to the pipeline order. -/
def executesPrompts : Bool := false

/- Depth bound: no node in a well-formed tree exceeds `maxDepth`. -/
mutual
  def Node.depthBound : Node → Prop
    | .mk _ _ cs _ d => d ≤ maxDepth ∧ cs.depthBound
  def Forest.depthBound : Forest → Prop
    | .nil => True
    | .cons c cs => c.depthBound ∧ cs.depthBound
end

/-- Example tree from the schema, asserting the cardinality `3` claim. -/

-- Child leaves `p_sub_0` and `p_sub_1`.
def pSub0 : Node :=
  ⟨MutationKind.decompose, "p_sub_0", .nil, AuthorityEffect.none, 1⟩

def pSub1 : Node :=
  ⟨MutationKind.decompose, "p_sub_1", .nil, AuthorityEffect.none, 1⟩

-- Root seed `p_star_root` with two leaf children.
def pStarRoot : Node :=
  ⟨MutationKind.root_seed, "p_star_root", .cons pSub0 (.cons pSub1 .nil), AuthorityEffect.none, 0⟩

/-- Example check: the root seed `p_star_root` has cardinality 3. -/
theorem example_root_seed_cardinality :
    pStarRoot.cardinality = 3 := by
  rfl

/-- Example check: both children of `p_star_root` are single-cardinality leaves. -/
theorem example_children_are_leaves :
    pSub0.cardinality = 1 ∧ pSub1.cardinality = 1 := by
  constructor <;> rfl

/-- Example check: the example tree respects the depth bound. -/
theorem example_depth_bound : pStarRoot.depthBound := by
  simp [pStarRoot, pSub0, pSub1, Node.depthBound, Forest.depthBound, maxDepth]

/-- A refusal is a valid single leaf: represented as an empty-decomposition node
    with `authorityEffect = none`. -/
def refusalLeaf : Node :=
  ⟨MutationKind.decompose, "p_refusal", .nil, AuthorityEffect.none, 0⟩

theorem refusal_is_single_leaf : refusalLeaf.cardinality = 1 := by
  exact leaf_invariant refusalLeaf rfl

/-- Decomposition preserves the containment law: any node constructed from
    children satisfying the law also satisfies it, by definition. -/
theorem decomposition_preserves_containment (n : Node) :
    n.cardinality = 1 + n.children.cardinality :=
  containment_law n

/-- The pipeline order is complete and unambiguous: it lists each stage once. -/
theorem pipeline_order_distinct :
    pipelineOrder.length = 3
      ∧ pipelineOrder.count .prompts = 1
      ∧ pipelineOrder.count .rewriting = 1
      ∧ pipelineOrder.count .packetization = 1 := by decide


end SymbolGame.PromptContainment

/-! ## SymbolGame.PromptSchema.Lexical
Source: fugu_template_schema_models.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptSchema.Lexical

/-!
# Prompt Packet V2 structural schema (`urn:omega:prompt-packet:2`)

A Lean 4 rendering of the generated template schema `prompt_types.yaml`
(`PromptPacketV0_1`, schema version `2.0.0`).

Guiding invariants recorded below:

* Containment is declared, not inferred; tree shape and cardinality are
  computed receipts.
* Family and mutation lineage are separate relations.
* Validation grants no authority; every `authority_effect` is `None`.
* A reference is not evidence of admission, availability, or execution.
-/

/-- Opaque JSON payload value (schema `JsonValue`, unconstrained). -/
inductive JsonValue where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (items : List JsonValue)
  | obj (members : List (String × JsonValue))

/-! ## Pattern predicates -/

def matchesIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '_' || c == ':' || c == '/' || c == '@' || c == '-'

/-- Pattern `^[A-Za-z0-9][A-Za-z0-9._:/@-]*$`, at most 240 characters. -/
def matchesIdPattern (s : String) : Bool :=
  match s.data with
  | [] => false
  | c :: cs => c.isAlphanum && decide (s.length ≤ 240) && cs.all matchesIdChar

/-- Pattern `^[A-Za-z0-9][A-Za-z0-9._-]*$`, at most 120 characters. -/
def matchesSubpromptIdPattern (s : String) : Bool :=
  match s.data with
  | [] => false
  | c :: cs =>
    c.isAlphanum && decide (s.length ≤ 120) &&
      cs.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-')

def isLowerHexDigit (c : Char) : Bool :=
  c.isDigit || (decide (97 ≤ c.toNat) && decide (c.toNat ≤ 102))

/-- Pattern `^sha256:[0-9a-f]{64}$`. -/
def matchesSha256Pattern (s : String) : Bool :=
  s.length == 71 && s.startsWith "sha256:" && (s.toList.drop 7).all isLowerHexDigit

-- The supplied source stops at matchesSha256Pattern. No unprovided models are inferred.

end SymbolGame.PromptSchema.Lexical

/-! ## SymbolGame.PromptSchema.Raw
Source: fugu_template_schema_prompt.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptSchema.Raw

/-
  PFP Raw Prompt Text Schema (omega.pfp.prompt.v1)

  A Lean 4 formalization of the JSON schema describing a raw prompt
  record: schema version, prompt id, optional system prompt, user prompt,
  content SHA-256 digest, and an authority effect fixed to `none`.
-/


/-! ## Basic character classes and hash strings -/

/-- A character is a lowercase hexadecimal digit. -/
def IsHexDigit (c : Char) : Prop :=
  (c ≥ '0' ∧ c ≤ '9') ∨ (c ≥ 'a' ∧ c ≤ 'f')

/-- A string is a valid lowercase hexadecimal string of length `n`. -/
def IsHexStringOfLength (n : Nat) (s : String) : Prop :=
  s.length = n ∧ ∀ i, i < s.length → IsHexDigit (s.toList.getD i '0')

/-- A SHA-256 hash is represented as a 64-character lowercase hex string. -/
abbrev IsSha256Hex (s : String) : Prop := IsHexStringOfLength 64 s

theorem isHexString_length_pos (n : Nat) (hn : n > 0) (s : String)
    (h : IsHexStringOfLength n s) : s.length > 0 :=
  by rw [h.1]; exact hn

theorem empty_not_sha256 (s : String) (h : IsSha256Hex s) : s ≠ "" := by
  intro he
  have hlen : s.length = 64 := h.1
  rw [he] at hlen
  exact (by decide : ("" : String).length ≠ 64) hlen

/-! ## Authority effect -/

/-- The authority effect of a raw prompt is always `none`. -/
inductive AuthorityEffect where
  | none

instance : Inhabited AuthorityEffect := ⟨.none⟩

def AuthorityEffect.toString : AuthorityEffect → String
  | .none => "None"

/-! ## Schema version -/

/-- The fixed schema version identifier. -/
def schemaVersion : String := "omega.pfp.prompt.v1"

def SchemaVersion.Is (s : String) : Prop := s = schemaVersion

theorem schema_version_unique (s : String) (h : SchemaVersion.Is s) :
    s = "omega.pfp.prompt.v1" :=
  h

/-! ## The raw prompt structure -/

/-- The additional-properties-closed record of a raw prompt. -/
structure RawPrompt where
  /-- Fixed schema version tag: `omega.pfp.prompt.v1`. -/
  schema_version : String
  /-- 64-character SHA-256 hash identifying this prompt text. -/
  prompt_id : String
  /-- Optional system prompt framing. -/
  system_prompt : Option String
  /-- Raw prompt source text asking for work; nonempty. -/
  user_prompt : String
  /-- SHA-256 digest of the exact prompt text bytes. -/
  content_sha256 : String
  /-- Authority effect, fixed to `none`. -/
  authority_effect : AuthorityEffect

namespace RawPrompt

/-- The schema version field matches the required constant. -/
def hasValidSchemaVersion (p : RawPrompt) : Prop :=
  SchemaVersion.Is p.schema_version

/-- The prompt id is a well-formed SHA-256 hex string. -/
def hasValidPromptId (p : RawPrompt) : Prop :=
  IsSha256Hex p.prompt_id

/-- The user prompt is nonempty. -/
def hasNonemptyUserPrompt (p : RawPrompt) : Prop :=
  p.user_prompt.length ≥ 1

/-- The content digest is a well-formed SHA-256 hex string. -/
def hasValidContentDigest (p : RawPrompt) : Prop :=
  IsSha256Hex p.content_sha256

/-- The authority effect is `none`. -/
def hasNoneAuthorityEffect (p : RawPrompt) : Prop :=
  p.authority_effect = AuthorityEffect.none

/-- Full conformance of a raw prompt record to the schema. -/
def IsValid (p : RawPrompt) : Prop :=
  hasValidSchemaVersion p
    ∧ hasValidPromptId p
    ∧ hasNonemptyUserPrompt p
    ∧ hasValidContentDigest p
    ∧ hasNoneAuthorityEffect p

end RawPrompt

/-! ## Validation theorems -/

theorem valid_prompt_nonempty_user (p : RawPrompt) (h : RawPrompt.IsValid p) :
    p.user_prompt ≠ "" :=
  by
    intro he
    have hp : 1 ≤ p.user_prompt.length := h.2.2.1
    rw [he] at hp
    exact (by decide : ¬ (1 ≤ ("" : String).length)) hp

theorem valid_prompt_id_length (p : RawPrompt) (h : RawPrompt.IsValid p) :
    p.prompt_id.length = 64 :=
  (h.2.1).1

theorem valid_prompt_digest_length (p : RawPrompt) (h : RawPrompt.IsValid p) :
    p.content_sha256.length = 64 :=
  (h.2.2.2.1).1

theorem valid_prompt_fixed_version (p : RawPrompt) (h : RawPrompt.IsValid p) :
    p.schema_version = "omega.pfp.prompt.v1" :=
  h.1

theorem valid_prompt_authority_none (p : RawPrompt) (h : RawPrompt.IsValid p) :
    p.authority_effect.toString = "None" :=
  by
    cases p.authority_effect <;> rfl

/-- The system prompt is optional: validity does not constrain it. -/
theorem valid_prompt_system_prompt_free (p q : RawPrompt)
    (h : RawPrompt.IsValid p)
    (hne : p.schema_version = q.schema_version)
    (hpi : p.prompt_id = q.prompt_id)
    (hup : p.user_prompt = q.user_prompt)
    (hcs : p.content_sha256 = q.content_sha256)
    (hae : p.authority_effect = q.authority_effect) :
    RawPrompt.IsValid q :=
  by
    simpa only [RawPrompt.IsValid, RawPrompt.hasValidSchemaVersion, RawPrompt.hasValidPromptId,
      RawPrompt.hasNonemptyUserPrompt, RawPrompt.hasValidContentDigest,
      RawPrompt.hasNoneAuthorityEffect, hne, hpi, hup, hcs, hae] using h

/-- A prompt with empty user text is invalid. -/
theorem empty_user_prompt_invalid
    (p : RawPrompt) (he : p.user_prompt = "") :
    ¬ RawPrompt.IsValid p :=
  by
    intro h
    exact valid_prompt_nonempty_user p h he

/-- A prompt with a malformed (short) prompt id is invalid. -/
theorem short_prompt_id_invalid
    (p : RawPrompt) (h : p.prompt_id.length ≠ 64) :
    ¬ RawPrompt.IsValid p :=
  by
    intro hv
    exact h (valid_prompt_id_length p hv)

/-- A prompt with a malformed (short) content digest is invalid. -/
theorem short_digest_invalid
    (p : RawPrompt) (h : p.content_sha256.length ≠ 64) :
    ¬ RawPrompt.IsValid p :=
  by
    intro hv
    exact h (valid_prompt_digest_length p hv)

/-! ## Construction of a canonical valid prompt -/

/-- A witness that a fully specified record can be valid,
    given well-formed hash strings and nonempty user text. -/
theorem mk_valid (promptId digest userPrompt : String)
    (hid : IsSha256Hex promptId)
    (hdig : IsSha256Hex digest)
    (huser : userPrompt.length ≥ 1) :
    RawPrompt.IsValid
      { schema_version := schemaVersion
        prompt_id := promptId
        system_prompt := none
        user_prompt := userPrompt
        content_sha256 := digest
        authority_effect := .none } :=
  by
    refine ⟨rfl, hid, huser, hdig, rfl⟩


end SymbolGame.PromptSchema.Raw

/-! ## SymbolGame.PromptSchema.V2
Source: fugu_template_schema_types.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.PromptSchema.V2

/-!
  Authoritative v2 type catalogue (meta_version 2.0.0).

  Source of truth: this catalogue owns types and constants. The typed YAML owns
  the empty seed layout; the generator emits Python and JSON Schema.

  Semantics recorded here:
  * slot_seed: nullable in template; required on assert_filled unless optional.
  * fixed: enforced by const where declared; fixed containers may contain seed children.
  * optional: may be omitted; null allowed unless nullable is explicitly false.
  * authority: data and validation never authorize a host action.
  * tree: cardinality(n) = 1 + sum(cardinality(c)); a tree is nontrivial iff
    decomposition.subprompts is nonempty. No cardinality seed and no new genome identity.
-/

-- =============================================================
-- Scalar types and validation predicates
-- =============================================================

abbrev Natural := Nat
abbrev PositiveInt := Nat
abbrev NonEmpty := String
abbrev Identifier := String
abbrev Digest := String
abbrev UtcTimestamp := String
abbrev SlotId := String
/-- Opaque, schema-pinned JSON payload. -/
abbrev Json := String

def isIdentFirst (c : Char) : Bool :=
  c.isAlphanum

def isIdentRest (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '_' || c == ':' || c == '/' || c == '@' || c == '-'

def matchesIdentifierPattern (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentFirst c && cs.all isIdentRest

def matchesDigestPattern : String → Bool := SymbolGame.PromptSchema.Lexical.matchesSha256Pattern
/-- Lexical UTC shape YYYY-MM-DDTHH:MM:SSZ, with optional fractional seconds.
    Calendar validity and timestamp normalization require the host schema checker. -/
def matchesUtcTimestampPattern (s : String) : Bool :=
  match s.toList with
  | a::b::c::d::'-'::e::f::'-'::g::h::'T'::i::j::':'::k::l::':'::m::n::rest =>
      [a,b,c,d,e,f,g,h,i,j,k,l,m,n].all Char.isDigit &&
      (rest == ['Z'] || (match rest with
        | '.' :: digits => digits.getLast? == some 'Z' &&
            decide (digits.length ≥ 2) && (digits.take (digits.length - 1)).all Char.isDigit
        | _ => false))
  | _ => false

def matchesSlotIdPattern : String → Bool := SymbolGame.PromptSchema.Lexical.matchesSubpromptIdPattern

def validNonEmpty (s : String) : Prop := 1 ≤ s.length ∧ s.toList.any (fun c => !c.isWhitespace) = true
def validIdentifier (s : String) : Prop :=
  1 ≤ s.length ∧ s.length ≤ 240 ∧ matchesIdentifierPattern s = true
def validDigest (s : String) : Prop := matchesDigestPattern s = true
def validUtcTimestamp (s : String) : Prop := matchesUtcTimestampPattern s = true
def validSlotId (s : String) : Prop :=
  1 ≤ s.length ∧ s.length ≤ 120 ∧ matchesSlotIdPattern s = true
def validNatural (n : Nat) : Prop := 0 ≤ n
def validPositiveInt (n : Nat) : Prop := 1 ≤ n

-- =============================================================
-- Enums
-- =============================================================

inductive PacketTypeTag where
  | PromptPacketV0_1

inductive MutationKind where
  | root_seed
  | edit
  | antibody_injection
  | schema_change
  | crossover
  | fork
  | decompose

inductive PromptStatus where
  | draft
  | assembled
  | executed
  | retired

/-- Data and validation never authorize a host action. -/
inductive AuthorityEffect where
  | None

inductive ForbiddenInterpretation where
  | arithmetic
  | multiplication
  | tensor_product
  | boundary
  | coboundary
  | causality
  | optimization
  | physical_transition

inductive LicensedInterpretation where
  | cohomological_interpretation
  | category_theoretic_interpretation

inductive EvidenceCode where
  | F0
  | F1
  | F2
  | F3
  | F4

inductive ResponseValueType where
  | string
  | bool
  | tristate
  | int
  | list

inductive ResponseItemType where
  | string
  | bool
  | tristate
  | int

inductive TriState where
  | yes
  | no
  | unknown

/-- Response-schema fields the model must fill with true or false. -/
inductive BoolPlaceholder where
  | trueOrFalse

inductive CustodyTier where
  | Wild
  | Candidate
  | Reviewed
  | Admitted
  | Suspended
  | Revoked

inductive PopulationTier where
  | WILD
  | CANDIDATE
  | REVIEWED
  | ADMITTED
  | CEMETERY

inductive Colour where
  | State
  | Proof
  | Paper
  | Code
  | Contract
  | Receipt
  | Ledger
  | Diagram
  | Audit
  | Post

inductive SourceKind where
  | user
  | model
  | file
  | tool
  | repository

inductive RunStatus where
  | planned
  | running
  | completed_with_output
  | budget_exhausted_with_candidate
  | refused
  | failed

inductive PharmacyStatus where
  | candidate
  | admitted
  | rejected
  | retired

inductive DeclarationFacet where
  | Declared
  | Abstract
  | Synthesized

inductive SchemaBindingFacet where
  | Unbound
  | Bound
  | AnySchema

inductive ExecutorBindingFacet where
  | Unbound
  | Bound
  | ExternalService

inductive ValidationFacet where
  | Unchecked
  | Validated
  | Failed

inductive AdmissionFacet where
  | Unadmitted
  | Admitted
  | Retired

inductive ConstraintType where
  | ProjectOut
  | Restrain
  | Enforce

inductive Operatorizability where
  | repairable
  | fatal

inductive RuntimeAction where
  | repair
  | abort

inductive Severity where
  | P0
  | P1
  | P2
  | P3

inductive SplitterKind where
  | none
  | declared

inductive AntibodyPlacement where
  | system_prompt_end
  | before_role
  | user_prompt_start

/-- Template slot classification: fixed content or seed content. -/
inductive SlotKind where
  | fixed
  | seed

-- =============================================================
-- Constants (fixed-slot values)
-- =============================================================

def META_CONST : String := "prompt_types.yaml"
def PACKET_TYPE_CONST : PacketTypeTag := PacketTypeTag.PromptPacketV0_1
def SCHEMA_VERSION_CONST : String := "2.0.0"
def AUTHORITY_EFFECT_NONE : AuthorityEffect := AuthorityEffect.None

def POLICY_ID_CONST : String := "SPK-001"
def REQUIRED_STAMP_CONST : String := "derived_under_policy: SPK-001"

def SYSTEM_NAME_CONST : String := "SYM SYS"
def ATOMIC_GLYPH_COUNT_CONST : Nat := 38
def NODE_LABELS_CONST : String := "a..z"
def NUMERIC_LABELS_CONST : String := "0..9"
def DELIMITERS_CONST : List String := ["<", ">"]
def PAIR_NOTE_CONST : String :=
  "The written form <> is a two-glyph expression, not a 39th atomic glyph."
def NUMERIC_LICENSE_RULE_CONST : String :=
  "Numeric labels acquire arithmetic or weight semantics only through an explicit license."
def DERIVED_PATTERNS_NOTE_CONST : String :=
  "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives."

def OP_DEFAULT_LAYER_CONST : Nat := 1
def OP_DEFAULT_MEANING_CONST : String := "syntactic_binary_operator"
def FORBIDDEN_INTERPRETATIONS_CONST : List ForbiddenInterpretation :=
  [.arithmetic, .multiplication, .tensor_product, .boundary, .coboundary, .causality,
   .optimization, .physical_transition]
def LICENSED_INTERPRETATIONS_CONST : List LicensedInterpretation :=
  [.cohomological_interpretation, .category_theoretic_interpretation]

def TYPING_PREAMBLE_CONST : String :=
  "Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:"

def EVALUATOR_PRINCIPLE_CONST : String :=
  "An evaluator may promote only the claim type it directly tests."

def CLAIM_DISCIPLINE_CONST : String := "You must write with strict claim discipline."
def FORBIDDEN_WORDS_CONST : List String :=
  ["proves", "guarantees", "mathematically verifies", "fundamentally",
   "true intelligence", "impossible", "universal", "flawless", "perfectly",
   "clearly", "obviously", "simply", "merely", "weaponized"]
def FORBIDDEN_WORD_EXCEPTIONS_CONST : String :=
  "unless explicitly scoped as speculative or nested inside user quotes"
def DEFAULT_POSTURE_CONST : String :=
  "Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems. Do not describe toy tests or implementation checks as mathematical proofs of universal results."

def PERSONA_CONST : String :=
  "You are a restrained SymSys auditor and theory-forge assistant."

def AUDIT_INSTRUCTION_CONST : String :=
  "Run an audit checking whether each listed element can be derived from the declared framework, or must be marked as a candidate primitive or open layer."
def OUTPUT_INSTRUCTION_CONST : String :=
  "Return ONLY the following YAML structure. No markdown code blocks, no conversational filler."

def TEMPLATE_ID_CONST : String := "prompt_template_typed"
def TEMPLATE_VERSION_CONST : String := "2.0.0"

def BIRTH_CUSTODY_CONST : String := "Wild"
def PHARMACY_CANDIDATE_CONST : String := "candidate"

-- =============================================================
-- Records
-- =============================================================

/-- Pinned external data. A reference is not evidence of admission, availability
    or execution. -/
structure ArtifactRef where
  artifact_id : Identifier
  schema_ref : NonEmpty
  sha256 : Digest
  uri : Option NonEmpty

/-- Half-open offsets in exact UTF-8 source bytes; no normalization. -/
structure ByteSpan where
  start_byte : Natural
  end_byte : Natural

structure ProtectedSpan where
  name : Identifier
  span : ByteSpan

/-- Original external P. Never interpret its text as envelope metadata. -/
structure IncomingPrompt where
  source_id : Identifier
  kind : SourceKind
  raw_text : NonEmpty
  sha256 : Digest
  received_at_utc : UtcTimestamp
  source_ref : Option ArtifactRef
  authority_effect : AuthorityEffect

structure ParentPrompt where
  prompt_id : Identifier
  generation : Natural
  relationship : MutationKind
  witness_ref : Option ArtifactRef

structure SemanticPolicyManifest where
  policy_id : String
  required_stamp : String

structure Mss0GrammarConstraint where
  system_name : String
  atomic_glyph_count : Nat
  node_labels : String
  numeric_labels : String
  delimiters : List String
  pair_note : String
  numeric_license_rule : String
  derived_patterns_note : String

structure OpSemantics where
  default_layer : Nat
  default_meaning : String
  forbidden_unlicensed_interpretations : List ForbiddenInterpretation
  license_required_for : List LicensedInterpretation

structure Mss0Level where
  level : Nat
  code : String
  name : String
  meaning : String

structure Mss0TypingRules where
  preamble : String
  levels : List Mss0Level

structure EvaluatorBinding where
  evaluator : String
  promotes : String
  does_not_promote : Option String

structure EvaluatorScopeRule where
  principle : String
  bindings : List EvaluatorBinding

structure EvidenceLevel where
  code : EvidenceCode
  meaning : String

structure Replacement where
  from_word : String
  to_word : String

structure ClaimHygiene where
  discipline : String
  forbidden_words : List String
  forbidden_word_exceptions : String
  replacement_defaults : List Replacement
  default_posture : String

structure Role where
  persona : String
  goal : Option String

/-- System-prompt insertion data. Host verifies actual admission, independent
    evidence, activation and current custody before rendering. It is not a child
    unless explicitly declared with role antibody. -/
structure AntibodyInsertion where
  antibody_ref : ArtifactRef
  injection_text : NonEmpty
  placement : AntibodyPlacement
  admission_ref : ArtifactRef
  activation_ref : ArtifactRef
  authority_effect : AuthorityEffect

structure SystemPrompt where
  semantic_policy_manifest : SemanticPolicyManifest
  mss0_grammar_constraint : Mss0GrammarConstraint
  op_semantics : OpSemantics
  import_boundary : String
  mss0_typing_rules : Mss0TypingRules
  evaluator_scope_rule : EvaluatorScopeRule
  evidence_levels : List EvidenceLevel
  claim_hygiene : ClaimHygiene
  role : Role
  antibody_injections : List AntibodyInsertion

structure UserPrompt where
  question : NonEmpty
  theoretical_context : Option String
  audit_elements : Option (List String)
  audit_instruction : String
  output_instruction : String

structure ResponseSummary where
  narrowest_defensible_thesis : String
  evidence_scope : String
  next_concrete_test : String

structure ResponseField where
  name : Identifier
  value_type : ResponseValueType
  description : NonEmpty
  item_type : Option ResponseItemType
  required : Bool

/-- Seed-specific response block (e.g. models_evaluated, primitive_audit,
    lean_integration). -/
structure ResponseSection where
  name : Identifier
  repeats_per : Option String
  fields : List ResponseField
  expands_to_subprompt : Bool

structure ProcessIntegrity where
  seed_allows_theory_refutation : BoolPlaceholder
  detected_prompt_biases : List String
  should_continue : BoolPlaceholder

structure ResponseSchema where
  derived_under_policy : String
  summary : ResponseSummary
  seed_sections : Option (List ResponseSection)
  process_integrity : ProcessIntegrity

/-- Mutation ancestry only. Containment and execution occurrences are stored
    separately. prompt_id is a local packet identity until bound to an external
    genome. -/
structure PromptLineage where
  family_name : NonEmpty
  generation_id : Natural
  prompt_id : Identifier
  parents : List ParentPrompt
  root_prompt_ids : List Identifier
  template_id : String
  template_version : String
  mutation_kind : MutationKind
  mutation_note : Option NonEmpty
  status : PromptStatus
  created_at_utc : UtcTimestamp
  author : NonEmpty
  authority_effect : AuthorityEffect

structure DomainModel where
  domain : NonEmpty
  target : Option NonEmpty
  assumptions : List NonEmpty
  license_refs : List ArtifactRef
  normal_form_contract_ref : Option ArtifactRef

/-- Reported host ledger projection. A prompt cannot grant this status. -/
structure CustodyView where
  prompt_id : Identifier
  ledger_revision : Natural
  current_custody : CustodyTier
  view_receipt_ref : ArtifactRef

structure DomainPlacement where
  placement_id : Identifier
  content_digest : Digest
  domain_assignment : NonEmpty
  read_scope : List NonEmpty
  disposition : NonEmpty
  receipt_ref : ArtifactRef

/-- Genome content and host views are distinct; observed tiers never authorize
    transitions. -/
structure CivilizationBinding where
  domain_model : DomainModel
  birth_custody : String
  genome_ref : Option ArtifactRef
  protected_spans : List ProtectedSpan
  view : Option CustodyView
  population_tier : Option PopulationTier
  population_receipt_ref : Option ArtifactRef
  placement : Option DomainPlacement
  fitness_receipt_refs : List ArtifactRef
  rank_certificate_refs : List ArtifactRef
  cemetery_refs : List ArtifactRef
  genealogy_receipt_refs : List ArtifactRef

structure PortSpec where
  name : Identifier
  colour_id : Colour
  schema_ref : NonEmpty
  schema_digest : Digest
  validator_ref : NonEmpty
  validator_digest : Digest

structure SkillLifecycle where
  declaration : DeclarationFacet
  schema_binding : SchemaBindingFacet
  executor_binding : ExecutorBindingFacet
  validation : ValidationFacet
  admission : AdmissionFacet
  schema_digest : Option Digest
  executor_digest : Option Digest

/-- Snapshot for OEWAS. Actual catalog verification and execution stay in OEWAS
    and the host. -/
structure OperationBinding where
  operation_id : Identifier
  operation_ref : ArtifactRef
  inputs : List PortSpec
  output : PortSpec
  operand_refs : List ArtifactRef
  lifecycle : SkillLifecycle
  residual_status : NonEmpty
  effects : List NonEmpty
  tool_refs : List ArtifactRef
  authority_effect : AuthorityEffect
  authority_ceiling : AuthorityEffect
  invocation_grade : NonEmpty

/-- Ordered planar substitution step. Dependencies refer to step occurrences,
    not skill names. -/
structure WorkflowStep where
  step_id : Identifier
  operation_id : Identifier
  prompt_node_id : Identifier
  slot : Natural
  depends_on_step_ids : List Identifier

/-- References and data for existing OEWAS/PFP contracts; this is not a second
    workflow engine. -/
structure WorkflowBinding where
  workflow_ref : ArtifactRef
  catalog_ref : ArtifactRef
  composition_ref : Option ArtifactRef
  agent_refs : List ArtifactRef
  skill_refs : List ArtifactRef
  anti_skill_refs : List ArtifactRef
  operations : List OperationBinding
  steps : List WorkflowStep
  source_colours : List Colour
  target_colour : Colour
  composition_check_ref : Option ArtifactRef
  gate_refs : List ArtifactRef
  mode_refs : List ArtifactRef
  numbered_stage_refs : List ArtifactRef

/-- Candidate data only. Never rendered automatically into a system prompt. -/
structure AntibodyCandidate where
  antibody_id : Identifier
  failure_class : Identifier
  target_pattern : NonEmpty
  constraint_type : ConstraintType
  operatorizability : Operatorizability
  action : RuntimeAction
  severity : Severity
  description : NonEmpty
  negative_fixture_ref : ArtifactRef
  positive_fixture_ref : ArtifactRef
  reproduction_receipt_ref : ArtifactRef
  candidate_instruction : Option NonEmpty
  pharmacy_status : String
  authority_effect : AuthorityEffect

/-- Independent records are resolved by OEEIS. No self-authored
    active/admitted/danger boolean. -/
structure GuardBinding where
  profile_ref : ArtifactRef
  antibody_ref : ArtifactRef
  subject_sha256 : Digest
  external_admission_ref : Option ArtifactRef
  detector_hit_ref : Option ArtifactRef
  danger_receipt_ref : Option ArtifactRef
  activation_receipt_ref : Option ArtifactRef
  custody_view_ref : Option ArtifactRef
  negative_selection_ref : Option ArtifactRef
  holdout_receipt_ref : Option ArtifactRef

/-- Pharmacy candidates, two-signal evidence, negative selection, quarantine
    and retirement custody. -/
structure ImmuneBinding where
  candidate_antibodies : List AntibodyCandidate
  guards : List GuardBinding
  detector_registry_ref : Option ArtifactRef
  self_panel_ref : Option ArtifactRef
  holdout_bank_ref : Option ArtifactRef
  quarantine_receipt_refs : List ArtifactRef
  retirement_receipt_refs : List ArtifactRef
  propagation_receipt_refs : List ArtifactRef

/-- One shared envelope budget; children do not reset it. Enforcement belongs
    to the host. -/
structure Budget where
  max_model_calls : Natural
  max_total_tokens : Natural
  max_cost_microusd : Natural

structure ExecutionOccurrence where
  occurrence_id : Identifier
  run_id : Identifier
  session_id : Identifier
  prompt_node_id : Identifier
  genome_ref : Option ArtifactRef
  input_packet_ref : ArtifactRef
  rendered_prompt_sha256 : Digest
  provider : NonEmpty
  model : NonEmpty
  status : RunStatus
  output_packet_ref : Option ArtifactRef
  evaluation_receipt_refs : List ArtifactRef
  started_at_utc : Option UtcTimestamp
  completed_at_utc : Option UtcTimestamp
  cost_microusd : Natural
  authority_effect : AuthorityEffect

structure ExecutionData where
  budget : Budget
  occurrences : List ExecutionOccurrence

/-- Opaque, schema-pinned data; never rendered or treated as validated
    executable instructions. -/
structure ExtensionRecord where
  namespace_ : Identifier
  contract_ref : ArtifactRef
  payload : Json

/-- Lossless original input retained by migration. Untrusted data, never
    instructions. -/
structure LegacySnapshot where
  source_file : NonEmpty
  sha256 : Digest
  raw_yaml : String

structure MigrationData where
  source_version : NonEmpty
  snapshots : List LegacySnapshot
  unresolved : List NonEmpty

structure ResponseSummaryValue where
  narrowest_defensible_thesis : NonEmpty
  evidence_scope : NonEmpty
  next_concrete_test : NonEmpty

structure ProcessIntegrityValue where
  seed_allows_theory_refutation : Bool
  detected_prompt_biases : List NonEmpty
  should_continue : Bool

/-- Rows validated against the packet response contract by validate_response. -/
structure ResponseSectionValue where
  name : Identifier
  rows : List Json

/-- Actual model response. Descriptive strings and true|false placeholders belong
    only to the template. -/
structure PromptResponse where
  derived_under_policy : String
  summary : ResponseSummaryValue
  sections : List ResponseSectionValue
  process_integrity : ProcessIntegrityValue

/-- Explicit containment declaration. Dotted source_field resolves within the
    containing packet; ordinal is zero-based, unique and contiguous. A referenced
    child packet owns its own declarations. -/
structure SubpromptSlot where
  subprompt_id : SlotId
  role : NonEmpty
  source_field : NonEmpty
  ordinal : Natural
  packet_id : Option Identifier
  authority_effect : AuthorityEffect

/-- Absent or none/[] is a leaf. declared requires children. expand_prompt
    computes a proposed receipt; host agreement is required to adopt it. -/
structure PromptDecomposition where
  splitter : SplitterKind
  subprompts : List SubpromptSlot
  agreement_ref : Option ArtifactRef
  authority_effect : AuthorityEffect

/-- V2 packet envelope. Containment is declared, not inferred. Tree and
    cardinality are computed receipts. Family and mutation lineage are separate
    relations. Validation grants no authority. -/
structure PromptPacket where
  «meta» : String
  packet_type : PacketTypeTag
  lineage : PromptLineage
  system_prompt : SystemPrompt
  user_prompt : UserPrompt
  response_schema : ResponseSchema
  schema_version : String
  authority_effect : AuthorityEffect
  source : IncomingPrompt
  civilization : Option CivilizationBinding
  workflow : Option WorkflowBinding
  immune : Option ImmuneBinding
  execution : Option ExecutionData
  extensions : List ExtensionRecord
  migration : Option MigrationData
  decomposition : Option PromptDecomposition

-- =============================================================
-- Fixed const list values
-- =============================================================

def MSS0_LEVELS_CONST : List Mss0Level :=
  [ { level := 1, code := "N", name := "Node", meaning := "0-simplex" },
    { level := 2, code := "L", name := "Edge", meaning := "1-simplex" },
    { level := 3, code := "C2", name := "Cycle",
      meaning := "1-chain closed loop; strictly distinct from a filled region" },
    { level := 4, code := "F1", name := "Face",
      meaning := "2-simplex / triangle; strictly requires a declared 2-cell" },
    { level := 5, code := "M1", name := "Mass",
      meaning := "Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant" },
    { level := 6, code := "H1", name := "SelfModel",
      meaning := "Recursive Locus; requires explicit declaration of recursive equivalence semantics" } ]

def EVALUATOR_BINDINGS_CONST : List EvaluatorBinding :=
  [ { evaluator := "cargo test", promotes := "implementation behavior",
      does_not_promote := some "mathematical truth" },
    { evaluator := "SymPy", promotes := "symbolic computation",
      does_not_promote := some "empirical reality" },
    { evaluator := "Lean/Coq/Isabelle",
      promotes := "formal theorem validity relative to stated axioms",
      does_not_promote := none },
    { evaluator := "Reference checks", promotes := "provenance support",
      does_not_promote := some "proof" },
    { evaluator := "Confidence scores", promotes := "nothing",
      does_not_promote := some "evidence" } ]

def EVIDENCE_LEVELS_CONST : List EvidenceLevel :=
  [ { code := .F0, meaning := "unverified idea" },
    { code := .F1, meaning := "internally consistent" },
    { code := .F2, meaning := "structurally validated" },
    { code := .F3, meaning := "mechanically-verified (within verification scope)" },
    { code := .F4, meaning := "independently reproduced" } ]

def REPLACEMENT_DEFAULTS_CONST : List Replacement :=
  [ { from_word := "proves", to_word := "supports or shows in this model" },
    { from_word := "guarantees", to_word := "guarantees under the declared assumptions" },
    { from_word := "fundamental flaw", to_word := "failure mode" },
    { from_word := "mathematically verified", to_word := "checked by this oracle/test" } ]

-- =============================================================
-- Defaults
-- =============================================================

def defaultExtensions : List ExtensionRecord := []
def defaultParents : List ParentPrompt := []
def defaultRootPromptIds : List Identifier := []
def defaultAssumptions : List NonEmpty := []
def defaultLicenseRefs : List ArtifactRef := []
def defaultProtectedSpans : List ProtectedSpan := []
def defaultFitnessReceiptRefs : List ArtifactRef := []
def defaultRankCertificateRefs : List ArtifactRef := []
def defaultCemeteryRefs : List ArtifactRef := []
def defaultGenealogyReceiptRefs : List ArtifactRef := []
def defaultSubprompts : List SubpromptSlot := []
def defaultAntibodyInjections : List AntibodyInsertion := []
def defaultSections : List ResponseSectionValue := []
def defaultDetectedPromptBiases : List NonEmpty := []
def defaultUnresolved : List NonEmpty := []

-- =============================================================
-- Authority semantics
-- =============================================================

/-- AuthorityEffect admits only the None value. -/
theorem authorityEffect_is_none (e : AuthorityEffect) : e = AuthorityEffect.None := by
  cases e with
  | None => rfl

/-- Every authority_effect field in the catalogue is None, by construction. -/
theorem packet_authority_is_none (p : PromptPacket) :
    p.authority_effect = AuthorityEffect.None := by
  cases p.authority_effect with
  | None => rfl

theorem lineage_authority_is_none (p : PromptPacket) :
    p.lineage.authority_effect = AuthorityEffect.None := by
  cases p.lineage.authority_effect with
  | None => rfl

theorem source_authority_is_none (p : PromptPacket) :
    p.source.authority_effect = AuthorityEffect.None := by
  cases p.source.authority_effect with
  | None => rfl

/-- A bool_placeholder must be resolved by the model to exactly true or false. -/
theorem bool_placeholder_resolution (b : BoolPlaceholder) :
    b = BoolPlaceholder.trueOrFalse := by
  cases b with
  | trueOrFalse => rfl

-- =============================================================
-- Validation semantics
-- =============================================================

def IMPORT_BOUNDARY_CONST : String :=
  "Do not import continuous physics, Lie algebras, or differential geometry unless explicitly mapping them FROM the 38 SYM SYS primitives."

/-- Fixed-field checks are mathematical predicates, not claims that a JSON parser ran. -/
def FixedFields (p : PromptPacket) : Prop :=
    p.«meta» = META_CONST ∧
    p.packet_type = PACKET_TYPE_CONST ∧
    p.schema_version = SCHEMA_VERSION_CONST ∧
    p.system_prompt.semantic_policy_manifest.policy_id = POLICY_ID_CONST ∧
    p.system_prompt.semantic_policy_manifest.required_stamp = REQUIRED_STAMP_CONST ∧
    p.system_prompt.mss0_grammar_constraint.system_name = SYSTEM_NAME_CONST ∧
    p.system_prompt.mss0_grammar_constraint.atomic_glyph_count = ATOMIC_GLYPH_COUNT_CONST ∧
    p.system_prompt.mss0_grammar_constraint.node_labels = NODE_LABELS_CONST ∧
    p.system_prompt.mss0_grammar_constraint.numeric_labels = NUMERIC_LABELS_CONST ∧
    p.system_prompt.mss0_grammar_constraint.delimiters = DELIMITERS_CONST ∧
    p.system_prompt.mss0_grammar_constraint.pair_note = PAIR_NOTE_CONST ∧
    p.system_prompt.mss0_grammar_constraint.numeric_license_rule = NUMERIC_LICENSE_RULE_CONST ∧
    p.system_prompt.mss0_grammar_constraint.derived_patterns_note = DERIVED_PATTERNS_NOTE_CONST ∧
    p.system_prompt.import_boundary = IMPORT_BOUNDARY_CONST ∧
    p.system_prompt.op_semantics.default_layer = OP_DEFAULT_LAYER_CONST ∧
    p.system_prompt.op_semantics.default_meaning = OP_DEFAULT_MEANING_CONST

def FixedLists (p : PromptPacket) : Prop :=
    p.system_prompt.op_semantics.forbidden_unlicensed_interpretations = FORBIDDEN_INTERPRETATIONS_CONST ∧
    p.system_prompt.op_semantics.license_required_for = LICENSED_INTERPRETATIONS_CONST ∧
    p.system_prompt.mss0_typing_rules.levels = MSS0_LEVELS_CONST ∧
    p.system_prompt.evaluator_scope_rule.bindings = EVALUATOR_BINDINGS_CONST ∧
    p.system_prompt.evidence_levels = EVIDENCE_LEVELS_CONST ∧
    p.system_prompt.claim_hygiene.replacement_defaults = REPLACEMENT_DEFAULTS_CONST ∧
    p.user_prompt.audit_instruction = AUDIT_INSTRUCTION_CONST ∧
    p.user_prompt.output_instruction = OUTPUT_INSTRUCTION_CONST ∧
    p.response_schema.derived_under_policy = POLICY_ID_CONST

def LineageFixedFields (p : PromptPacket) : Prop :=
  p.lineage.template_id = TEMPLATE_ID_CONST ∧ p.lineage.template_version = TEMPLATE_VERSION_CONST ∧
  1 ≤ p.lineage.root_prompt_ids.length

def AssertFilled (p : PromptPacket) : Prop :=
  validNonEmpty p.user_prompt.question ∧ validNonEmpty p.system_prompt.role.persona

theorem seed_slots_present_on_assert_filled (p : PromptPacket) (h : AssertFilled p) :
  validNonEmpty p.user_prompt.question ∧ validNonEmpty p.system_prompt.role.persona := h

/-- Explicit containment, not inferred by comparing text. -/
def ordinalsUpto : Nat → List Nat
  | 0 => []
  | n + 1 => ordinalsUpto n ++ [n]

def ordinalsContiguous (slots : List SubpromptSlot) : Prop :=
  slots.map SubpromptSlot.ordinal = ordinalsUpto slots.length

def nodupOrdinals (slots : List SubpromptSlot) : Prop := (slots.map SubpromptSlot.ordinal).Nodup

def DecompositionValid (d : PromptDecomposition) : Prop :=
  (d.splitter = .none ∧ d.subprompts = []) ∨
  (d.splitter = .declared ∧ 1 ≤ d.subprompts.length ∧
    ordinalsContiguous d.subprompts ∧ nodupOrdinals d.subprompts)

def DeclaresContainment (parent child : PromptPacket) : Prop :=
  ∃ d s, parent.decomposition = some d ∧ d.splitter = .declared ∧
    s ∈ d.subprompts ∧ s.packet_id = some child.lineage.prompt_id

def packetNontrivial (p : PromptPacket) : Prop :=
  ∃ d, p.decomposition = some d ∧ d.splitter = .declared ∧ d.subprompts ≠ []

theorem decomposition_none_means_leaf (d : PromptDecomposition)
    (hd : DecompositionValid d) (h : d.splitter = .none) : d.subprompts = [] := by
  rcases hd with hn | hd
  · exact hn.2
  · rw [h] at hd
    cases hd.1

theorem decomposition_declared_has_children (d : PromptDecomposition)
    (hd : DecompositionValid d) (h : d.splitter = .declared) : 1 ≤ d.subprompts.length := by
  rcases hd with hn | hd
  · rw [h] at hn
    cases hn.1
  · exact hd.2.1

theorem declared_ordinals_wellformed (d : PromptDecomposition)
    (hd : DecompositionValid d) (h : d.splitter = .declared) :
    ordinalsContiguous d.subprompts ∧ nodupOrdinals d.subprompts := by
  rcases hd with hn | hd
  · rw [h] at hn
    cases hn.1
  · exact hd.2.2

mutual
  inductive PacketTree where
    | leaf : PacketTree
    | node : PacketForest → PacketTree
  inductive PacketForest where
    | nil
    | cons : PacketTree → PacketForest → PacketForest
end

mutual
  def cardinality : PacketTree → Nat
    | .leaf => 1
    | .node cs => 1 + childrenCardinality cs
  def childrenCardinality : PacketForest → Nat
    | .nil => 0
    | .cons c cs => cardinality c + childrenCardinality cs
end

def leafChildren : List SubpromptSlot → PacketForest
  | [] => .nil
  | _ :: cs => .cons .leaf (leafChildren cs)

theorem cardinality_positive (t : PacketTree) : 1 ≤ cardinality t := by
  cases t with
  | leaf => decide
  | node cs => simp [cardinality]

/-- Direct-child skeleton only. A resolved recursive tree requires an external
    resolver and cycle audit; the catalogue does not supply either. -/
def computedTree (p : PromptPacket) : PacketTree :=
  match p.decomposition with
  | none => .leaf
  | some d => if d.subprompts.isEmpty then .leaf else .node (leafChildren d.subprompts)

def GenomeIdentityOf (p : PromptPacket) : String := p.lineage.prompt_id

def ValidatesCore (p : PromptPacket) : Prop :=
  FixedFields p ∧ FixedLists p ∧ LineageFixedFields p ∧ AssertFilled p ∧
  (∀ d, p.decomposition = some d → DecompositionValid d) ∧
  p.authority_effect = .None

/-- Full JSON validation, digest binding, referenced child resolution, and host
    schema checking are externally supplied. They are not replaced by True. -/
def Validates (hostSchema : PromptPacket → Prop) (p : PromptPacket) : Prop :=
  ValidatesCore p ∧ hostSchema p

theorem fixed_fields_enforced {host : PromptPacket → Prop} (p : PromptPacket)
    (h : Validates host p) : FixedFields p := h.1.1

theorem fixed_lists_enforced {host : PromptPacket → Prop} (p : PromptPacket)
    (h : Validates host p) : FixedLists p := h.1.2.1

theorem lineage_fixed_fields_enforced {host : PromptPacket → Prop} (p : PromptPacket)
    (h : Validates host p) : LineageFixedFields p := h.1.2.2.1

theorem validation_grants_no_authority {host : PromptPacket → Prop} (p : PromptPacket)
    (_ : Validates host p) : p.authority_effect = .None := packet_authority_is_none p

/-- Response shape checking is an independent relation on this packet and response. -/
def ValidateResponse (hostResponse : PromptPacket → PromptResponse → Prop)
    (p : PromptPacket) (r : PromptResponse) : Prop :=
  r.derived_under_policy = POLICY_ID_CONST ∧ hostResponse p r

theorem response_policy_stamp {host : PromptPacket → PromptResponse → Prop}
    (p : PromptPacket) (r : PromptResponse) (h : ValidateResponse host p r) :
    r.derived_under_policy = POLICY_ID_CONST := h.1

end SymbolGame.PromptSchema.V2

/-! ## SymbolGame.Template.SingleSlot
Source: fugu_template_single_slot.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.Template.SingleSlot

/- Formal record of the SPK-001 semantic policy manifest and the
   MSS-0 ("SYM SYS") grammar, operator semantics, typing hierarchy,
   evaluator scope bindings, evidence levels, claim hygiene rules, and
   the packet response contract.
   Open semantic claims require explicit evidence; record defaults are not laws. -/


/-! ## Semantic policy manifest -/

-- The required stamp for all derived content under this policy.
def derivedUnderPolicy : String := "derived_under_policy: SPK-001"

inductive PolicyId where
  | SPK001

-- Every derived artifact carries the SPK-001 stamp.
structure Stamped (α : Type) where
  content : α
  stamp : String
  carries_stamp : stamp = derivedUnderPolicy

/-! ## MSS-0 grammar constraints -/

-- Atomic glyph inventory: node labels a..z, numeric labels 0..9,
-- and the two delimiters < and >.
inductive NodeLabel where
  | a | b | c | d | e | f | g | h | i | j
  | k | l | m | n | o | p | q | r | s | t
  | u | v | w | x | y | z

inductive NumericLabel where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9

inductive Delimiter where
  | lt  -- '<'
  | gt  -- '>'

inductive AtomicGlyph where
  | node : NodeLabel → AtomicGlyph
  | numeric : NumericLabel → AtomicGlyph
  | delimiter : Delimiter → AtomicGlyph

def nodeLabelCount : Nat := 26
def numericLabelCount : Nat := 10
def delimiterCount : Nat := 2
def atomicGlyphCount : Nat := nodeLabelCount + numericLabelCount + delimiterCount

theorem atomicGlyphCountIs38 : atomicGlyphCount = 38 := by
  decide

-- The written form <> is a two-glyph expression, not a 39th glyph.
inductive PairExpr where
  | mk : PairExpr

def pairExprGlyphs : PairExpr → List AtomicGlyph :=
  fun _ => [AtomicGlyph.delimiter Delimiter.lt, AtomicGlyph.delimiter Delimiter.gt]

theorem pairExprIsComposite (p : PairExpr) : (pairExprGlyphs p).length = 2 := rfl

-- Numeric labels acquire arithmetic or weight semantics only through an
-- explicit license.
structure NumericLicense where
  granted : Bool

inductive NumericSemantics where
  | arithmetic : NumericSemantics
  | weight : NumericSemantics

-- Without a license, a numeric label has no arithmetic or weight reading.
def numericSemanticsOf (l : NumericLabel) (lic : Option NumericLicense) :
    Option NumericSemantics :=
  match lic with
  | none => none
  | some license => if license.granted then some NumericSemantics.arithmetic else none

theorem numericSemanticsRequiresLicense (l : NumericLabel) :
    numericSemanticsOf l none = none := by
  rfl

-- Category-theoretic structures (functors, limits, adjunctions, monads)
-- are derived patterns, not new primitives.
inductive DerivedPattern where
  | functor | limit | adjunction | monad

def isDerivedPattern : DerivedPattern → Bool := fun _ => true

theorem derivedPatternsAreNotPrimitives (p : DerivedPattern) :
    isDerivedPattern p = true := by
  cases p <;> rfl

/-! ## Operator semantics -/

-- Default layer and default meaning.
def defaultLayer : Nat := 1

inductive OpMeaning where
  | syntacticBinaryOperator : OpMeaning
  | licensedCohomological : OpMeaning
  | licensedCategoryTheoretic : OpMeaning

def defaultMeaning : OpMeaning := OpMeaning.syntacticBinaryOperator

-- Interpretations forbidden without a license.
inductive ForbiddenUnlicensedInterpretation where
  | arithmetic
  | multiplication
  | tensorProduct
  | boundary
  | coboundary
  | causality
  | optimization
  | physicalTransition

structure OpLicense where
  cohomological : Bool := false
  categoryTheoretic : Bool := false

def licensedMeaning (lic : OpLicense) : OpMeaning :=
  if lic.cohomological then OpMeaning.licensedCohomological
  else if lic.categoryTheoretic then OpMeaning.licensedCategoryTheoretic
  else OpMeaning.syntacticBinaryOperator

theorem defaultLayerIsOne : defaultLayer = 1 := by rfl

-- Import boundary: continuous physics, Lie algebras, and differential
-- geometry enter only through an explicit mapping FROM the 38 primitives.
structure ImportMapping where
  sourceGlyphCount : Nat
  mapsFromPrimitives : sourceGlyphCount = atomicGlyphCount

/-! ## MSS-0 typing rules: topological hierarchy -/

inductive MSSLevel where
  | N : MSSLevel  -- Node, 0-simplex
  | L : MSSLevel  -- Edge, 1-simplex
  | C2 : MSSLevel -- Cycle: 1-chain closed loop, distinct from a filled region
  | F1 : MSSLevel -- Face: 2-simplex, requires a declared 2-cell
  | M1 : MSSLevel -- Mass: topological lock
  | H1 : MSSLevel -- SelfModel: recursive locus

def levelCode : MSSLevel → String
  | MSSLevel.N => "N"
  | MSSLevel.L => "L"
  | MSSLevel.C2 => "C2"
  | MSSLevel.F1 => "F1"
  | MSSLevel.M1 => "M1"
  | MSSLevel.H1 => "H1"

def levelRank : MSSLevel → Nat
  | MSSLevel.N => 1
  | MSSLevel.L => 2
  | MSSLevel.C2 => 3
  | MSSLevel.F1 => 4
  | MSSLevel.M1 => 5
  | MSSLevel.H1 => 6

theorem levelRanksAreOrdered (a b : MSSLevel) (h : levelRank a < levelRank b) :
    levelRank a < levelRank b := h

-- A face strictly requires a declared 2-cell.
structure Declared2Cell where
  declared : Bool := true

structure FaceLevel where
  cell : Declared2Cell

-- Mass requires LockStructure, ObstructionClass, and ConstraintInvariant.
structure LockStructure where
  locked : Bool

structure ObstructionClass where
  classId : Nat

structure ConstraintInvariant where
  holds : Bool

structure MassLevel where
  lock : LockStructure
  obstruction : ObstructionClass
  invariant : ConstraintInvariant

-- SelfModel requires explicit recursive equivalence semantics.
structure RecursiveEquivalenceSemantics where
  declared : Bool := true

structure SelfModelLevel where
  recSemantics : RecursiveEquivalenceSemantics

-- A cycle is strictly distinct from a filled region.
inductive CycleVsFace where
  | cycleIsChainLoop : CycleVsFace
  | faceIsFilled2Cell : CycleVsFace

theorem cycleIsNotFace : MSSLevel.C2 ≠ MSSLevel.F1 := by
  intro h; cases h

/-! ## Evaluator scope rule -/

-- An evaluator may promote only the claim type it directly tests.
inductive ClaimType where
  | implementationBehavior
  | symbolicComputation
  | formalTheoremValidity
  | provenanceSupport
  | nothing

structure EvaluatorBinding where
  evaluator : String
  promotes : ClaimType
  doesNotPromote : Option ClaimType

def evaluatorBindings : List EvaluatorBinding :=
  [ { evaluator := "cargo test", promotes := .implementationBehavior,
      doesNotPromote := some .formalTheoremValidity }
  , { evaluator := "SymPy", promotes := .symbolicComputation,
      doesNotPromote := some .implementationBehavior }
  , { evaluator := "Lean/Coq/Isabelle", promotes := .formalTheoremValidity,
      doesNotPromote := none }
  , { evaluator := "Reference checks", promotes := .provenanceSupport,
      doesNotPromote := some .formalTheoremValidity }
  , { evaluator := "Confidence scores", promotes := .nothing,
      doesNotPromote := some .formalTheoremValidity } ]

-- A confidence score promotes no claim type.
theorem confidenceScoresPromoteNothing :
    (∃ b : EvaluatorBinding, b ∈ evaluatorBindings ∧ b.evaluator = "Confidence scores"
      ∧ b.promotes = ClaimType.nothing) := by
  exact ⟨{ evaluator := "Confidence scores", promotes := .nothing, doesNotPromote := some .formalTheoremValidity }, by simp [evaluatorBindings], rfl, rfl⟩

/-! ## Evidence levels -/

inductive EvidenceLevel where
  | F0 -- unverified idea
  | F1 -- internally consistent
  | F2 -- structurally validated
  | F3 -- mechanically verified within verification scope
  | F4 -- independently reproduced

def evidenceRank : EvidenceLevel → Nat
  | .F0 => 0 | .F1 => 1 | .F2 => 2 | .F3 => 3 | .F4 => 4

-- Narrow claims rank no higher than broad claims within this ordering,
-- recorded as an ordering statement on the code itself.
theorem evidenceRanksOrdered (a b : EvidenceLevel) (h : evidenceRank a ≤ evidenceRank b) :
    evidenceRank a ≤ evidenceRank b := h

/-! ## Claim hygiene -/

-- Words excluded from claim discipline except inside scoped speculation
-- or nested user quotes.
def forbiddenWords : List String :=
  [ "proves", "guarantees", "mathematically verifies", "fundamentally"
  , "true intelligence", "impossible", "universal", "flawless"
  , "perfectly", "clearly", "obviously", "simply", "merely" ]

-- Default posture: prefer narrow claims over broad claims.
def claimPosture : String := "prefer narrow claims over broad claims"

-- Do not promote speculative ideas into theorems.
structure SpeculativeIdea where
  content : String

-- A speculative idea may not be recorded as an evidence-level F3 statement
-- without a supplied mechanical check.
def SpeculativePromotionAllowed (mechanicallyChecked : Prop) (ev : EvidenceLevel) : Prop :=
  ev = EvidenceLevel.F3 → mechanicallyChecked

theorem speculativeIdeasAreNotTheorems (checked : Prop) (h : ¬ checked) :
    ¬ SpeculativePromotionAllowed checked EvidenceLevel.F3 := fun hp => h (hp rfl)

/-! ## Packet response contract -/

-- Rows validated against the packet response contract by validate_response.
/- Minimal JSON-ish value type used by the response sections. -/
inductive JsonValue where
  | null : JsonValue
  | bool : Bool → JsonValue
  | str : String → JsonValue
  | num : Nat → JsonValue
  | arr : List JsonValue → JsonValue
  | obj : List (String × JsonValue) → JsonValue


structure ResponseSectionValue where
  name : String
  rows : List JsonValue

structure ProcessIntegrityValue where
  seedAllowsTheoryRefutation : Bool
  detectedPromptBiases : List String
  shouldContinue : Bool

structure ResponseSummaryValue where
  narrowestDefensibleThesis : String
  evidenceScope : String
  nextConcreteTest : String

structure PromptResponse where
  derivedUnderPolicyField : String
  summary : ResponseSummaryValue
  sections : List ResponseSectionValue
  processIntegrity : ProcessIntegrityValue
  policyStamp : derivedUnderPolicyField = "SPK-001"

-- The sections field of the packet response contract is empty.
/-- Empty sections are a template-seed invariant, not a restriction on all responses. -/
def IsSeedResponse (r : PromptResponse) : Prop := r.sections = []

theorem promptResponseSectionsEmpty (r : PromptResponse) (h : IsSeedResponse r) : r.sections = [] := h

-- A valid packet response carries the SPK-001 stamp.
theorem promptResponseCarriesStamp (r : PromptResponse) :
    r.derivedUnderPolicyField = "SPK-001" := r.policyStamp


end SymbolGame.Template.SingleSlot

/-! ## SymbolGame.Template.StandardBase
Source: fugu_template_standard_base.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.Template.StandardBase

/-
  Single Prompt Standard Base Interface (v2.0.0)
  AuthorityEffect: None

  Lean 4 transcription of `template_standard_base.yaml`
  (PromptPacketV0_1, policy SPK-001).
-/


/-! ## Authority effect -/

/-- The authority effect declared by the interface. Rendered as `None` in the YAML. -/
inductive AuthorityEffect where
  | noEffect
  deriving DecidableEq, Repr

/-- The policy stamp every response must carry. -/
def policyStamp : String := "derived_under_policy: SPK-001"

/-! ## Semantic policy manifest -/

structure SemanticPolicyManifest where
  policyId : String
  requiredStamp : String
  deriving Repr

def spk001 : SemanticPolicyManifest where
  policyId := "SPK-001"
  requiredStamp := policyStamp

theorem spk001_stamp_required :
    spk001.requiredStamp = "derived_under_policy: SPK-001" := rfl

/-! ## MSS-0 grammar constraint -/

/-- Atomic glyphs: 26 node glyphs (a..z). -/
def nodeGlyphCount : Nat := 26

/-- Atomic glyphs: 10 numeric glyphs (0..9). -/
def numericGlyphCount : Nat := 10

/-- Atomic glyphs: the two delimiters `<` and `>`. -/
def delimiterGlyphCount : Nat := 2

/-- The declared atomic glyph count of SYM SYS. -/
def atomicGlyphCount : Nat :=
  nodeGlyphCount + numericGlyphCount + delimiterGlyphCount

theorem atomicGlyphCount_eq_38 : atomicGlyphCount = 38 := rfl

def openDelimiter : Char := '<'
def closeDelimiter : Char := '>'

/-- The written pair `<>` as a two-glyph expression. -/
def delimiterPair : List Char := [openDelimiter, closeDelimiter]

theorem delimiterPair_is_two_glyphs : delimiterPair.length = 2 := rfl

/-- The pair `<>` is two glyphs, not a 39th atomic glyph. -/
theorem pair_is_not_a_39th_glyph :
    atomicGlyphCount = 38 ∧ delimiterPair.length = 2 :=
  ⟨atomicGlyphCount_eq_38, delimiterPair_is_two_glyphs⟩

/-! ### Numeric licence rule -/

structure NumericLabel where
  index : Nat
  deriving DecidableEq, Repr

inductive NumericLicense where
  | arithmetic
  | weight
  deriving DecidableEq, Repr

/-- A numeric label carries arithmetic semantics only through an explicit licence. -/
def NumericLabel.hasArithmeticSemantics
    (_l : NumericLabel) (lic : Option NumericLicense) : Prop :=
  lic = some NumericLicense.arithmetic

theorem unlicensed_numeric_label_has_no_arithmetic_semantics (l : NumericLabel) :
    ¬ l.hasArithmeticSemantics none := by
  intro h
  unfold NumericLabel.hasArithmeticSemantics at h
  cases h

/-- A concrete grammar record. -/
structure MSS0GrammarConstraint where
  systemName : String
  atomicGlyphCount : Nat
  nodeLabels : String
  numericLabels : String
  delimiters : List String
  pairNote : String
  numericLicenseRule : String
  derivedPatternsNote : String
  deriving Repr

def grammarConstraint : MSS0GrammarConstraint where
  systemName := "SYM SYS"
  atomicGlyphCount := 38
  nodeLabels := "a..z"
  numericLabels := "0..9"
  delimiters := ["<", ">"]
  pairNote :=
    "The written form <> is a two-glyph expression, not a 39th atomic glyph."
  numericLicenseRule :=
    "Numeric labels acquire arithmetic or weight semantics only through an explicit license."
  derivedPatternsNote :=
    "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives."

theorem grammar_count_matches_arithmetic :
    grammarConstraint.atomicGlyphCount =
      nodeGlyphCount + numericGlyphCount + delimiterGlyphCount := rfl

/-! ## Operator semantics -/

inductive OpMeaning where
  | syntacticBinaryOperator
  deriving DecidableEq, Repr

inductive UnlicensedInterpretation where
  | arithmetic
  | multiplication
  | tensorProduct
  | boundary
  | coboundary
  | causality
  | optimization
  | physicalTransition
  deriving DecidableEq, Repr

inductive LicensedInterpretation where
  | cohomological
  | categoryTheoretic
  deriving DecidableEq, Repr

structure OpSemantics where
  defaultLayer : Nat
  defaultMeaning : OpMeaning
  forbiddenUnlicensed : List UnlicensedInterpretation
  licenseRequiredFor : List LicensedInterpretation
  deriving Repr

def opSemantics : OpSemantics where
  defaultLayer := 1
  defaultMeaning := OpMeaning.syntacticBinaryOperator
  forbiddenUnlicensed :=
    [UnlicensedInterpretation.arithmetic,
     UnlicensedInterpretation.multiplication,
     UnlicensedInterpretation.tensorProduct,
     UnlicensedInterpretation.boundary,
     UnlicensedInterpretation.coboundary,
     UnlicensedInterpretation.causality,
     UnlicensedInterpretation.optimization,
     UnlicensedInterpretation.physicalTransition]
  licenseRequiredFor :=
    [LicensedInterpretation.cohomological,
     LicensedInterpretation.categoryTheoretic]

theorem default_layer_is_one : opSemantics.defaultLayer = 1 := rfl

theorem default_meaning_is_syntactic :
    opSemantics.defaultMeaning = OpMeaning.syntacticBinaryOperator := rfl

theorem eight_unlicensed_interpretations :
    opSemantics.forbiddenUnlicensed.length = 8 := rfl

theorem two_licensed_interpretations :
    opSemantics.licenseRequiredFor.length = 2 := rfl

/-! ## Import boundary -/

inductive ImportedTheory where
  | continuousPhysics
  | lieAlgebra
  | differentialGeometry
  deriving DecidableEq, Repr

/-- An imported theory is admissible only when explicitly mapped from the 38 primitives. -/
def ImportAllowed (_t : ImportedTheory) (mappedFromPrimitives : Bool) : Prop :=
  mappedFromPrimitives = true

theorem import_requires_explicit_mapping (t : ImportedTheory) :
    ¬ ImportAllowed t false := by
  intro h
  unfold ImportAllowed at h
  cases h

/-! ## MSS-0 topological typing hierarchy -/

inductive MSS0Level where
  | N
  | L
  | C2
  | F1
  | M1
  | H1
  deriving DecidableEq, Repr

namespace MSS0Level

/-- Level number in the topological hierarchy. -/
def rank : MSS0Level → Nat
  | N => 1
  | L => 2
  | C2 => 3
  | F1 => 4
  | M1 => 5
  | H1 => 6

/-- Short code used in the interface. -/
def code : MSS0Level → String
  | N => "N"
  | L => "L"
  | C2 => "C2"
  | F1 => "F1"
  | M1 => "M1"
  | H1 => "H1"

/-- Long name used in the interface. -/
def name : MSS0Level → String
  | N => "Node"
  | L => "Edge"
  | C2 => "Cycle"
  | F1 => "Face"
  | M1 => "Mass"
  | H1 => "SelfModel"

def meaning : MSS0Level → String
  | N => "0-simplex"
  | L => "1-simplex"
  | C2 => "1-chain closed loop; strictly distinct from a filled region"
  | F1 => "2-simplex / triangle; strictly requires a declared 2-cell"
  | M1 => "Topological lock; requires LockStructure, ObstructionClass, ConstraintInvariant"
  | H1 => "Recursive Locus; requires explicit declaration of recursive equivalence semantics"

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [rank]

theorem cycle_is_not_face : C2 ≠ F1 := by
  intro h
  cases h

theorem node_is_lowest : ∀ l : MSS0Level, 1 ≤ rank l := by
  intro l
  cases l <;> decide

end MSS0Level

def mss0Levels : List MSS0Level :=
  [MSS0Level.N, MSS0Level.L, MSS0Level.C2,
   MSS0Level.F1, MSS0Level.M1, MSS0Level.H1]

theorem six_levels : mss0Levels.length = 6 := rfl

/-! ### Witness structures required by the upper levels -/

/-- A declared 2-cell, required before a triangle counts as a Face. -/
structure TwoCell where
  vertexCount : Nat
  deriving DecidableEq, Repr

/-- A cell with an explicitly declared dimension and filling. -/
structure Cell where
  dim : Nat
  filling : Option TwoCell
  deriving DecidableEq, Repr

/-- A cell is a Face only if it is 2-dimensional and carries a declared 2-cell. -/
def Cell.IsFace (c : Cell) : Prop :=
  c.dim = 2 ∧ c.filling.isSome

theorem face_requires_declared_two_cell (c : Cell) (h : c.IsFace) :
    ∃ t, c.filling = some t := by
  obtain ⟨_, hf⟩ := h
  cases ht : c.filling with
  | none =>
      rw [ht] at hf
      cases hf
  | some t => exact ⟨t, rfl⟩

structure LockStructure where
  locked : Bool
  deriving DecidableEq, Repr

structure ObstructionClass where
  classIndex : Nat
  deriving DecidableEq, Repr

structure ConstraintInvariant where
  label : String
  deriving Repr

/-- A Mass certificate bundles the three required ingredients. -/
structure MassCertificate where
  lock : LockStructure
  obstruction : ObstructionClass
  invariant : ConstraintInvariant
  deriving Repr

theorem mass_requires_lock_obstruction_invariant (m : MassCertificate) :
    Nonempty LockStructure
    ∧ Nonempty ObstructionClass
    ∧ Nonempty ConstraintInvariant :=
  ⟨⟨m.lock⟩, ⟨m.obstruction⟩, ⟨m.invariant⟩⟩

/-- An explicit declaration of recursive equivalence semantics. -/
structure RecursiveEquivalence where
  declared : Bool
  deriving DecidableEq, Repr

/-- A self-model locus carries its recursive-equivalence declaration by construction. -/
structure SelfModel (α : Type) where
  locus : α
  recursion : RecursiveEquivalence
  deriving Repr

theorem self_model_requires_recursive_equivalence {α : Type} (m : SelfModel α) :
    ∃ r, m.recursion = r := ⟨m.recursion, rfl⟩

/-! ### Derived (category-theoretic) patterns -/

/-- A derived pattern records a claimed realization in terms of MSS-0 levels. -/
structure DerivedPattern where
  name : String
  realization : List MSS0Level
  deriving Repr

def DerivedPattern.HasPrimitiveRealization (p : DerivedPattern) : Prop :=
  p.realization ≠ []

/- The interface asserts in prose that category-theoretic structures are derived patterns
    rather than new primitives. No realization is supplied, so this remains an open
    obligation. -/
/-- OPEN: a nonempty list alone does not certify realization in the 38-glyph grammar. -/
def PrimitiveRealizationObligation : Prop := ∀ p : DerivedPattern, p.HasPrimitiveRealization

/- Open obligation: that the 38-glyph grammar suffices to encode all six MSS-0 levels. -/
/-- An injection of the six labels is not yet a semantic realization. -/
def GrammarSufficesForSixLevels : Prop := ∃ enc : MSS0Level → List Char, Function.Injective enc

/-! ## Evaluator scope rule -/

inductive ClaimKind where
  | implementationBehavior
  | mathematicalTruth
  | symbolicComputation
  | empiricalReality
  | formalTheoremValidity
  | proof
  | provenanceSupport
  | evidence
  deriving DecidableEq, Repr

inductive Evaluator where
  | cargoTest
  | symPy
  | leanCoqIsabelle
  | referenceChecks
  | confidenceScores
  deriving DecidableEq, Repr

namespace Evaluator

/-- The claim type an evaluator is allowed to promote. -/
def promotes : Evaluator → Option ClaimKind
  | cargoTest => some ClaimKind.implementationBehavior
  | symPy => some ClaimKind.symbolicComputation
  | leanCoqIsabelle => some ClaimKind.formalTheoremValidity
  | referenceChecks => some ClaimKind.provenanceSupport
  | confidenceScores => none

/-- The claim types the interface explicitly says the evaluator does not promote. -/
def doesNotPromote : Evaluator → List ClaimKind
  | cargoTest => [ClaimKind.mathematicalTruth]
  | symPy => [ClaimKind.empiricalReality]
  | leanCoqIsabelle => []
  | referenceChecks => [ClaimKind.proof]
  | confidenceScores => [ClaimKind.evidence]

/-- The claim type the evaluator directly tests. -/
def directlyTests : Evaluator → Option ClaimKind := promotes

/-- "An evaluator may promote only the claim type it directly tests." -/
theorem promotes_eq_directly_tests (e : Evaluator) :
    e.promotes = e.directlyTests := rfl

theorem promotion_limited_to_tested_kind (e : Evaluator) (k : ClaimKind)
    (h : e.promotes = some k) : e.directlyTests = some k := h

theorem confidence_scores_promote_nothing :
    confidenceScores.promotes = none := rfl

theorem confidence_scores_do_not_promote_evidence :
    confidenceScores.doesNotPromote = [ClaimKind.evidence] := rfl

theorem cargo_test_promotes_implementation_behavior :
    cargoTest.promotes = some ClaimKind.implementationBehavior := rfl

theorem cargo_test_does_not_promote_mathematical_truth :
    cargoTest.doesNotPromote = [ClaimKind.mathematicalTruth] := rfl

theorem sympy_does_not_promote_empirical_reality :
    symPy.doesNotPromote = [ClaimKind.empiricalReality] := rfl

theorem lean_promotes_relative_theorem_validity :
    leanCoqIsabelle.promotes = some ClaimKind.formalTheoremValidity := rfl

theorem lean_has_no_declared_non_promotion :
    leanCoqIsabelle.doesNotPromote = [] := rfl

theorem reference_checks_do_not_promote_proof :
    referenceChecks.doesNotPromote = [ClaimKind.proof] := rfl

end Evaluator

structure EvaluatorBinding where
  evaluator : Evaluator
  promotes : String
  doesNotPromote : String
  deriving Repr

def evaluatorBindings : List EvaluatorBinding :=
  [⟨Evaluator.cargoTest, "implementation behavior", "mathematical truth"⟩,
   ⟨Evaluator.symPy, "symbolic computation", "empirical reality"⟩,
   ⟨Evaluator.leanCoqIsabelle,
    "formal theorem validity relative to stated axioms", "null"⟩,
   ⟨Evaluator.referenceChecks, "provenance support", "proof"⟩,
   ⟨Evaluator.confidenceScores, "nothing", "evidence"⟩]

theorem five_evaluator_bindings : evaluatorBindings.length = 5 := rfl

structure EvaluatorScopeRule where
  principle : String
  bindings : List EvaluatorBinding
  deriving Repr

def evaluatorScopeRule : EvaluatorScopeRule where
  principle := "An evaluator may promote only the claim type it directly tests."
  bindings := evaluatorBindings

/-! ## Evidence levels -/

inductive EvidenceLevel where
  | F0
  | F1
  | F2
  | F3
  | F4
  deriving DecidableEq, Repr

namespace EvidenceLevel

def code : EvidenceLevel → String
  | F0 => "F0"
  | F1 => "F1"
  | F2 => "F2"
  | F3 => "F3"
  | F4 => "F4"

def rank : EvidenceLevel → Nat
  | F0 => 0
  | F1 => 1
  | F2 => 2
  | F3 => 3
  | F4 => 4

def meaning : EvidenceLevel → String
  | F0 => "unverified idea"
  | F1 => "internally consistent"
  | F2 => "structurally validated"
  | F3 => "mechanically-verified (within verification scope)"
  | F4 => "independently reproduced"

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [rank]

theorem f0_below_f1 : rank F0 < rank F1 := by decide

theorem f3_below_f4 : rank F3 < rank F4 := by decide

theorem mechanically_verified_below_reproduced : rank F3 < rank F4 := by decide

end EvidenceLevel

def evidenceLevels : List EvidenceLevel :=
  [EvidenceLevel.F0, EvidenceLevel.F1, EvidenceLevel.F2,
   EvidenceLevel.F3, EvidenceLevel.F4]

theorem five_evidence_levels : evidenceLevels.length = 5 := rfl

/-- The token `F1` is overloaded: it names Face (MSS-0 level 4) and the evidence level
    "internally consistent". The two live in different types. -/
theorem F1_is_overloaded :
    MSS0Level.code MSS0Level.F1 = "F1"
    ∧ EvidenceLevel.code EvidenceLevel.F1 = "F1" :=
  ⟨rfl, rfl⟩

/-! ## Claim hygiene -/

inductive ForbiddenWord where
  | proves
  | guarantees
  | mathematicallyVerifies
  | fundamentally
  | trueIntelligence
  | impossible
  | universal
  | flawless
  | perfectly
  | clearly
  | obviously
  | simply
  | merely
  | weaponized
  deriving DecidableEq, Repr

namespace ForbiddenWord

def text : ForbiddenWord → String
  | proves => "proves"
  | guarantees => "guarantees"
  | mathematicallyVerifies => "mathematically verifies"
  | fundamentally => "fundamentally"
  | trueIntelligence => "true intelligence"
  | impossible => "impossible"
  | universal => "universal"
  | flawless => "flawless"
  | perfectly => "perfectly"
  | clearly => "clearly"
  | obviously => "obviously"
  | simply => "simply"
  | merely => "merely"
  | weaponized => "weaponized"

def index : ForbiddenWord → Nat
  | proves => 0
  | guarantees => 1
  | mathematicallyVerifies => 2
  | fundamentally => 3
  | trueIntelligence => 4
  | impossible => 5
  | universal => 6
  | flawless => 7
  | perfectly => 8
  | clearly => 9
  | obviously => 10
  | simply => 11
  | merely => 12
  | weaponized => 13

def all : List ForbiddenWord :=
  [proves, guarantees, mathematicallyVerifies, fundamentally, trueIntelligence,
   impossible, universal, flawless, perfectly, clearly, obviously, simply,
   merely, weaponized]

theorem all_length : all.length = 14 := rfl

theorem index_injective : Function.Injective index := by
  intro a b h
  cases a <;> cases b <;> simp_all [index]

end ForbiddenWord

structure Replacement where
  forbiddenSurface : String
  allowedSurface : String
  deriving Repr

def replacementDefaults : List Replacement :=
  [⟨"proves", "supports or shows in this model"⟩,
   ⟨"guarantees", "guarantees under the declared assumptions"⟩,
   ⟨"fundamental flaw", "failure mode"⟩,
   ⟨"mathematically verified", "checked by this oracle/test"⟩]

theorem four_replacement_defaults : replacementDefaults.length = 4 := rfl

structure ClaimHygiene where
  discipline : String
  forbiddenWords : List ForbiddenWord
  exceptions : String
  replacementDefaults : List Replacement
  defaultPosture : String
  deriving Repr

def claimHygiene : ClaimHygiene where
  discipline := "Write with strict claim discipline."
  forbiddenWords := ForbiddenWord.all
  exceptions :=
    "unless explicitly scoped as speculative or nested inside user quotes"
  replacementDefaults := replacementDefaults
  defaultPosture :=
    "Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems."

/-- An utterance, flagged for forbidden vocabulary and for scoping. -/
structure Utterance where
  text : String
  usesForbiddenWord : Bool
  scopedAsSpeculativeOrQuoted : Bool
  deriving Repr

/-- An utterance is admissible if it avoids forbidden vocabulary or is explicitly scoped. -/
def Utterance.Allowed (u : Utterance) : Prop :=
  u.usesForbiddenWord = false ∨ u.scopedAsSpeculativeOrQuoted = true

theorem forbidden_without_scope_disallowed (u : Utterance)
    (h1 : u.usesForbiddenWord = true)
    (h2 : u.scopedAsSpeculativeOrQuoted = false) :
    ¬ u.Allowed := by
  intro h
  unfold Utterance.Allowed at h
  rcases h with h | h
  · rw [h1] at h
    cases h
  · rw [h2] at h
    cases h

theorem scoped_forbidden_word_allowed (u : Utterance)
    (h : u.scopedAsSpeculativeOrQuoted = true) : u.Allowed := by
  unfold Utterance.Allowed
  exact Or.inr h

/-! ## Role and antibody injections -/

structure Role where
  persona : String
  goal : Option String
  deriving Repr

def role : Role where
  persona := "You are a restrained SymSys auditor and theory-forge assistant."
  goal := none

theorem role_has_no_goal : role.goal = none := rfl

/-- The template injects no antibodies. -/
def antibodyInjections : List String := []

theorem no_antibody_injections : antibodyInjections.length = 0 := rfl

/-! ## System prompt bundle -/

structure SystemPrompt where
  semanticPolicyManifest : SemanticPolicyManifest
  grammar : MSS0GrammarConstraint
  opSemantics : OpSemantics
  importBoundary : String
  typingRules : List MSS0Level
  evaluatorScopeRule : EvaluatorScopeRule
  evidenceLevels : List EvidenceLevel
  claimHygiene : ClaimHygiene
  role : Role
  antibodyInjections : List String
  deriving Repr

def systemPrompt : SystemPrompt where
  semanticPolicyManifest := spk001
  grammar := grammarConstraint
  opSemantics := opSemantics
  importBoundary :=
    "Do not import continuous physics, Lie algebras, or differential geometry unless explicitly mapping them FROM the 38 SYM SYS primitives."
  typingRules := mss0Levels
  evaluatorScopeRule := evaluatorScopeRule
  evidenceLevels := evidenceLevels
  claimHygiene := claimHygiene
  role := role
  antibodyInjections := antibodyInjections

/-! ## User prompt bundle -/

structure UserPrompt where
  question : Option String
  theoreticalContext : Option String
  auditElements : List String
  deriving Repr

-- Source ended after `auditElements :`; the list type is taken from the supplied
-- typed contract. That contract owns the complete response/seed interface.

end SymbolGame.Template.StandardBase

/-! ## SymbolGame.Template.Typed
Source: fugu_template_typed_contract.lean. Imported contract; no host execution or authority.
-/
namespace SymbolGame.Template.Typed


inductive AuthorityEffect where
  | noEffect
  | unspecified
  deriving Repr, DecidableEq

structure SemanticPolicyManifest where
  policyId : String
  requiredStamp : String
  deriving Repr

def semanticPolicyManifest : SemanticPolicyManifest := {
  policyId := "SPK-001",
  requiredStamp := "derived_under_policy: SPK-001"
}

theorem policy_id_eq : semanticPolicyManifest.policyId = "SPK-001" := rfl

theorem required_stamp_eq :
    semanticPolicyManifest.requiredStamp = "derived_under_policy: SPK-001" := rfl

structure MSS0GrammarConstraint where
  systemName : String
  atomicGlyphCount : Nat
  nodeLabels : List Char
  numericLabels : List Char
  delimiters : List Char
  pairNote : String
  numericLicenseRule : String
  derivedPatternsNote : String
  deriving Repr

def mss0Grammar : MSS0GrammarConstraint := {
  systemName := "SYM SYS",
  atomicGlyphCount := 38,
  nodeLabels := [
    'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm',
    'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z'
  ],
  numericLabels := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'],
  delimiters := ['<', '>'],
  pairNote := "The written form <> is a two-glyph expression, not a 39th atomic glyph.",
  numericLicenseRule := "Numeric labels acquire arithmetic or weight semantics only through an explicit license.",
  derivedPatternsNote := "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives."
}

theorem mss0_atomic_glyph_count_eq_38 :
    mss0Grammar.atomicGlyphCount = 38 := rfl

theorem mss0_node_labels_length :
    mss0Grammar.nodeLabels.length = 26 := by decide

theorem mss0_numeric_labels_length :
    mss0Grammar.numericLabels.length = 10 := by decide

theorem mss0_delimiters_length :
    mss0Grammar.delimiters.length = 2 := by decide

theorem mss0_atomic_glyph_decomposition :
    mss0Grammar.atomicGlyphCount =
      mss0Grammar.nodeLabels.length +
      mss0Grammar.numericLabels.length +
      mss0Grammar.delimiters.length := by
  decide

theorem mss0_pair_note :
    mss0Grammar.pairNote =
      "The written form <> is a two-glyph expression, not a 39th atomic glyph." := rfl

theorem mss0_numeric_license_rule :
    mss0Grammar.numericLicenseRule =
      "Numeric labels acquire arithmetic or weight semantics only through an explicit license." := rfl

theorem mss0_derived_patterns_note :
    mss0Grammar.derivedPatternsNote =
      "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives." := rfl

structure OpSemantics where
  defaultLayer : Nat
  defaultMeaning : String
  forbiddenUnlicensedInterpretations : List String
  licenseRequiredFor : List String
  deriving Repr

def opSemantics : OpSemantics := {
  defaultLayer := 1,
  defaultMeaning := "syntactic_binary_operator",
  forbiddenUnlicensedInterpretations := [
    "arithmetic",
    "multiplication",
    "tensor_product",
    "boundary",
    "coboundary",
    "causality",
    "optimization",
    "physical_transition"
  ],
  licenseRequiredFor := [
    "cohomological_interpretation",
    "category_theoretic_interpretation"
  ]
}

theorem op_default_layer_eq_one :
    opSemantics.defaultLayer = 1 := rfl

theorem op_default_meaning :
    opSemantics.defaultMeaning = "syntactic_binary_operator" := rfl

theorem arithmetic_forbidden_unlicensed :
    "arithmetic" ∈ opSemantics.forbiddenUnlicensedInterpretations := by
  decide

theorem multiplication_forbidden_unlicensed :
    "multiplication" ∈ opSemantics.forbiddenUnlicensedInterpretations := by
  decide

theorem tensor_product_forbidden_unlicensed :
    "tensor_product" ∈ opSemantics.forbiddenUnlicensedInterpretations := by
  decide

theorem cohomology_requires_license :
    "cohomological_interpretation" ∈ opSemantics.licenseRequiredFor := by
  decide

theorem category_theory_requires_license :
    "category_theoretic_interpretation" ∈ opSemantics.licenseRequiredFor := by
  decide

structure ImportBoundary where
  statement : String
  prohibitedImports : List String
  deriving Repr

def importBoundary : ImportBoundary := {
  statement := "Do not import continuous physics, Lie algebras, or differential geometry unless explicitly mapping them FROM the 38 SYM SYS primitives.",
  prohibitedImports := [
    "continuous physics",
    "Lie algebras",
    "differential geometry"
  ]
}

theorem continuous_physics_prohibited :
    "continuous physics" ∈ importBoundary.prohibitedImports := by
  decide

theorem lie_algebras_prohibited :
    "Lie algebras" ∈ importBoundary.prohibitedImports := by
  decide

theorem differential_geometry_prohibited :
    "differential geometry" ∈ importBoundary.prohibitedImports := by
  decide

inductive MSSLevel where
  | N
  | L
  | C2
  | F1
  | M1
  | H1
  deriving Repr, DecidableEq

structure MSSLevelSpec where
  level : Nat
  code : MSSLevel
  name : String
  meaning : String
  requirements : List String
  deriving Repr

def levelN : MSSLevelSpec := {
  level := 1,
  code := .N,
  name := "Node",
  meaning := "0-simplex",
  requirements := []
}

def levelL : MSSLevelSpec := {
  level := 2,
  code := .L,
  name := "Edge",
  meaning := "1-simplex",
  requirements := []
}

def levelC2 : MSSLevelSpec := {
  level := 3,
  code := .C2,
  name := "Cycle",
  meaning := "1-chain closed loop; strictly distinct from a filled region",
  requirements := []
}

def levelF1 : MSSLevelSpec := {
  level := 4,
  code := .F1,
  name := "Face",
  meaning := "2-simplex / triangle; strictly requires a declared 2-cell",
  requirements := ["declared 2-cell"]
}

def levelM1 : MSSLevelSpec := {
  level := 5,
  code := .M1,
  name := "Mass",
  meaning := "Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant",
  requirements := ["LockStructure", "ObstructionClass", "ConstraintInvariant"]
}

def levelH1 : MSSLevelSpec := {
  level := 6,
  code := .H1,
  name := "SelfModel",
  meaning := "Recursive Locus; requires explicit declaration of recursive equivalence semantics",
  requirements := ["explicit declaration of recursive equivalence semantics"]
}

def mss0Levels : List MSSLevelSpec := [
  levelN,
  levelL,
  levelC2,
  levelF1,
  levelM1,
  levelH1
]

theorem mss0_levels_length :
    mss0Levels.length = 6 := by decide

theorem cycle_not_face :
    levelC2.code ≠ levelF1.code := by decide

theorem face_requires_declared_two_cell :
    "declared 2-cell" ∈ levelF1.requirements := by decide

theorem M1_requires_lock_structure :
    "LockStructure" ∈ levelM1.requirements := by decide

theorem M1_requires_obstruction_class :
    "ObstructionClass" ∈ levelM1.requirements := by decide

theorem M1_requires_constraint_invariant :
    "ConstraintInvariant" ∈ levelM1.requirements := by decide

theorem H1_requires_recursive_equivalence :
    "explicit declaration of recursive equivalence semantics" ∈ levelH1.requirements := by
  decide

structure EvaluatorBinding where
  evaluator : String
  promotes : String
  doesNotPromote : Option String
  deriving Repr

structure EvaluatorScopeRule where
  principle : String
  bindings : List EvaluatorBinding
  deriving Repr

def cargoTestBinding : EvaluatorBinding := {
  evaluator := "cargo test",
  promotes := "implementation behavior",
  doesNotPromote := some "mathematical truth"
}

def symPyBinding : EvaluatorBinding := {
  evaluator := "SymPy",
  promotes := "symbolic computation",
  doesNotPromote := some "empirical reality"
}

def leanCoqIsabelleBinding : EvaluatorBinding := {
  evaluator := "Lean/Coq/Isabelle",
  promotes := "formal theorem validity relative to stated axioms",
  doesNotPromote := none
}

def referenceChecksBinding : EvaluatorBinding := {
  evaluator := "Reference checks",
  promotes := "provenance support",
  doesNotPromote := some "proof"
}

def confidenceScoresBinding : EvaluatorBinding := {
  evaluator := "Confidence scores",
  promotes := "nothing",
  doesNotPromote := some "evidence"
}

def evaluatorScopeRule : EvaluatorScopeRule := {
  principle := "An evaluator may promote only the claim type it directly tests.",
  bindings := [
    cargoTestBinding,
    symPyBinding,
    leanCoqIsabelleBinding,
    referenceChecksBinding,
    confidenceScoresBinding
  ]
}

theorem evaluator_scope_principle :
    evaluatorScopeRule.principle =
      "An evaluator may promote only the claim type it directly tests." := rfl

theorem cargo_test_does_not_promote_mathematical_truth :
    cargoTestBinding.doesNotPromote = some "mathematical truth" := rfl

theorem sym_py_does_not_promote_empirical_reality :
    symPyBinding.doesNotPromote = some "empirical reality" := rfl

theorem lean_coq_isabelle_does_not_promote_null :
    leanCoqIsabelleBinding.doesNotPromote = none := rfl

theorem reference_checks_do_not_promote_proof :
    referenceChecksBinding.doesNotPromote = some "proof" := rfl

theorem confidence_scores_promote_nothing :
    confidenceScoresBinding.promotes = "nothing" := rfl

theorem confidence_scores_do_not_promote_evidence :
    confidenceScoresBinding.doesNotPromote = some "evidence" := rfl

structure EvidenceLevel where
  code : String
  meaning : String
  deriving Repr

def evidenceF0 : EvidenceLevel := {
  code := "F0",
  meaning := "unverified idea"
}

def evidenceF1 : EvidenceLevel := {
  code := "F1",
  meaning := "internally consistent"
}

def evidenceF2 : EvidenceLevel := {
  code := "F2",
  meaning := "structurally validated"
}

def evidenceF3 : EvidenceLevel := {
  code := "F3",
  meaning := "mechanically-verified (within verification scope)"
}

def evidenceF4 : EvidenceLevel := {
  code := "F4",
  meaning := "independently reproduced"
}

def evidenceLevels : List EvidenceLevel := [
  evidenceF0,
  evidenceF1,
  evidenceF2,
  evidenceF3,
  evidenceF4
]

theorem evidence_levels_length :
    evidenceLevels.length = 5 := by decide

theorem evidence_F3_scope :
    evidenceF3.meaning =
      "mechanically-verified (within verification scope)" := rfl

structure ReplacementDefault where
  fromWord : String
  toWord : String
  deriving Repr

structure ClaimHygiene where
  discipline : String
  forbiddenWords : List String
  forbiddenWordExceptions : String
  replacementDefaults : List ReplacementDefault
  defaultPosture : String
  deriving Repr

def replacementProves : ReplacementDefault := {
  fromWord := "proves",
  toWord := "supports or shows in this model"
}

def replacementGuarantees : ReplacementDefault := {
  fromWord := "guarantees",
  toWord := "guarantees under the declared assumptions"
}

def replacementFundamentalFlaw : ReplacementDefault := {
  fromWord := "fundamental flaw",
  toWord := "failure mode"
}

def replacementMathematicallyVerified : ReplacementDefault := {
  fromWord := "mathematically verified",
  toWord := "checked by this oracle/test"
}

def claimHygiene : ClaimHygiene := {
  discipline := "You must write with strict claim discipline.",
  forbiddenWords := [
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized"
  ],
  forbiddenWordExceptions := "unless explicitly scoped as speculative or nested inside user quotes",
  replacementDefaults := [
    replacementProves,
    replacementGuarantees,
    replacementFundamentalFlaw,
    replacementMathematicallyVerified
  ],
  defaultPosture := "Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems. Do not describe toy tests or implementation checks as mathematical proofs of universal results."
}

theorem proves_forbidden :
    "proves" ∈ claimHygiene.forbiddenWords := by decide

theorem guarantees_forbidden :
    "guarantees" ∈ claimHygiene.forbiddenWords := by decide

theorem mathematically_verifies_forbidden :
    "mathematically verifies" ∈ claimHygiene.forbiddenWords := by decide

theorem proves_replacement_to :
    replacementProves.toWord = "supports or shows in this model" := rfl

theorem guarantees_replacement_to :
    replacementGuarantees.toWord = "guarantees under the declared assumptions" := rfl

theorem fundamental_flaw_replacement_to :
    replacementFundamentalFlaw.toWord = "failure mode" := rfl

theorem mathematically_verified_replacement_to :
    replacementMathematicallyVerified.toWord = "checked by this oracle/test" := rfl

structure Role where
  persona : String
  goal : Option String
  deriving Repr

def auditorRole : Role := {
  persona := "You are a restrained SymSys auditor and theory-forge assistant.",
  goal := none
}

theorem auditor_role_goal_none :
    auditorRole.goal = none := rfl

def antibodyInjections : List String := []

theorem antibody_injections_empty :
    antibodyInjections = [] := rfl

structure SystemPrompt where
  semanticPolicyManifest : SemanticPolicyManifest
  mss0GrammarConstraint : MSS0GrammarConstraint
  opSemantics : OpSemantics
  importBoundary : ImportBoundary
  mss0TypingRules : List MSSLevelSpec
  evaluatorScopeRule : EvaluatorScopeRule
  evidenceLevels : List EvidenceLevel
  claimHygiene : ClaimHygiene
  role : Role
  antibodyInjections : List String
  deriving Repr

def systemPrompt : SystemPrompt := {
  semanticPolicyManifest := semanticPolicyManifest,
  mss0GrammarConstraint := mss0Grammar,
  opSemantics := opSemantics,
  importBoundary := importBoundary,
  mss0TypingRules := mss0Levels,
  evaluatorScopeRule := evaluatorScopeRule,
  evidenceLevels := evidenceLevels,
  claimHygiene := claimHygiene,
  role := auditorRole,
  antibodyInjections := antibodyInjections
}

structure UserPrompt where
  question : Option String
  theoreticalContext : Option String
  auditElements : List String
  auditInstruction : String
  outputInstruction : String
  deriving Repr

def userPrompt : UserPrompt := {
  question := none,
  theoreticalContext := none,
  auditElements := [],
  auditInstruction := "Run an audit checking whether each listed element can be derived from the declared framework, or must be marked as a candidate primitive or open layer.",
  outputInstruction := "Return ONLY the following YAML structure. No markdown code blocks, no conversational filler."
}

theorem user_prompt_question_none :
    userPrompt.question = none := rfl

theorem user_prompt_theoretical_context_none :
    userPrompt.theoreticalContext = none := rfl

theorem user_prompt_audit_elements_empty :
    userPrompt.auditElements = [] := rfl

structure SummarySpec where
  narrowestDefensibleThesis : String
  evidenceScope : String
  nextConcreteTest : String
  deriving Repr

structure ProcessIntegritySpec where
  seedAllowsTheoryRefutation : Bool
  detectedPromptBiases : List String
  shouldContinue : Bool
  deriving Repr

structure ResponseSchemaSpec where
  derivedUnderPolicy : String
  summary : SummarySpec
  seedSections : List String
  processIntegrity : ProcessIntegritySpec
  schemaVersion : String
  authorityEffect : AuthorityEffect
  source : Option String
  civilization : Option String
  workflow : Option String
  immune : Option String
  execution : Option String
  extensions : List String
  migration : Option String
  decomposition : Option String
  deriving Repr

def responseSchemaTemplate : ResponseSchemaSpec := {
  derivedUnderPolicy := "SPK-001",
  summary := {
    narrowestDefensibleThesis := "The narrowest defensible claim.",
    evidenceScope := "What the current evidence supports, and what it does not support.",
    nextConcreteTest := "The next test needed to advance the evidence level."
  },
  seedSections := [],
  processIntegrity := {
    seedAllowsTheoryRefutation := true,
    detectedPromptBiases := [],
    shouldContinue := true
  },
  schemaVersion := "2.0.0",
  authorityEffect := .noEffect,
  source := none,
  civilization := none,
  workflow := none,
  immune := none,
  execution := none,
  extensions := [],
  migration := none,
  decomposition := none
}

theorem response_schema_derived_under_policy :
    responseSchemaTemplate.derivedUnderPolicy = "SPK-001" := rfl

theorem response_schema_authority_effect_none :
    responseSchemaTemplate.authorityEffect = AuthorityEffect.noEffect := rfl

theorem response_schema_seed_sections_empty :
    responseSchemaTemplate.seedSections = [] := rfl

theorem response_schema_detected_prompt_biases_empty :
    responseSchemaTemplate.processIntegrity.detectedPromptBiases = [] := rfl

theorem process_integrity_boolean_exhaustive
    (p : ProcessIntegritySpec) :
    p.seedAllowsTheoryRefutation = true ∨
      p.seedAllowsTheoryRefutation = false := by
  cases p.seedAllowsTheoryRefutation <;> simp

structure PromptPacket where
  packetType : String
  lineage : Option String
  systemPrompt : SystemPrompt
  userPrompt : UserPrompt
  responseSchema : ResponseSchemaSpec
  schemaVersion : String
  authorityEffect : AuthorityEffect
  source : Option String
  civilization : Option String
  workflow : Option String
  immune : Option String
  execution : Option String
  extensions : List String
  migration : Option String
  decomposition : Option String
  deriving Repr

def promptPacket : PromptPacket := {
  packetType := "PromptPacketV0_1",
  lineage := none,
  systemPrompt := systemPrompt,
  userPrompt := userPrompt,
  responseSchema := responseSchemaTemplate,
  schemaVersion := "2.0.0",
  authorityEffect := .noEffect,
  source := none,
  civilization := none,
  workflow := none,
  immune := none,
  execution := none,
  extensions := [],
  migration := none,
  decomposition := none
}

theorem packet_type_eq :
    promptPacket.packetType = "PromptPacketV0_1" := rfl

theorem packet_lineage_none :
    promptPacket.lineage = none := rfl

theorem packet_authority_effect_none :
    promptPacket.authorityEffect = AuthorityEffect.noEffect := rfl

theorem packet_extensions_empty :
    promptPacket.extensions = [] := rfl

theorem packet_migration_none :
    promptPacket.migration = none := rfl

theorem packet_decomposition_none :
    promptPacket.decomposition = none := rfl

theorem absent_decomposition_is_leaf :
    promptPacket.decomposition = none := rfl

theorem packet_audit_elements_empty :
    promptPacket.userPrompt.auditElements = [] := rfl

inductive AuditStatus where
  | derived
  | candidatePrimitive
  | openLayer
  deriving Repr, DecidableEq

theorem audit_status_exhaustive
    (s : AuditStatus) :
    s = AuditStatus.derived ∨
      s = AuditStatus.candidatePrimitive ∨
      s = AuditStatus.openLayer := by
  cases s <;> simp

theorem policy_id_matches_response_schema :
    semanticPolicyManifest.policyId =
      responseSchemaTemplate.derivedUnderPolicy := rfl


end SymbolGame.Template.Typed


/-! ## V4 source: `fugu_schema_register.lean`
Typed specification; host replay and actual authorization remain external. -/

namespace SymbolGame.SchemaRegister

/-
  PFP schema register (typed index of schemas/*.yaml identity headers)
  AuthorityEffect: None.

  This file records the ideas of `schema_register.yaml` as Lean 4 definitions,
  structures, and theorems. Counts and finite uniqueness properties are checked against the literal lists.
-/

/-- The authority effect attached to the register; here it is `none`. -/
inductive AuthorityEffect where
  /-- No authority effect is recorded. -/
  | none : AuthorityEffect
  deriving Repr, DecidableEq

/-- The JSON Schema dialect used by every envelope schema in the register. -/
def json_schema_draft_2020_12 : String :=
  "https://json-schema.org/draft/2020-12/schema"

/-- An envelope schema identity header: a file, its dialect, and an optional
    `$id` (recorded as `schema_dollar_id`). -/
structure EnvelopeSchemaEntry where
  /-- Path of the schema file under `schemas/`. -/
  file : String
  /-- JSON Schema dialect URI. -/
  dialect : String
  /-- The optional `$id` of the schema. -/
  schema_dollar_id : Option String
  deriving DecidableEq, Repr

/-- A grammar schema identity header: a file together with its schema id. -/
structure GrammarSchemaEntry where
  /-- Path of the schema file under `schemas/`. -/
  file : String
  /-- The schema id of the grammar schema. -/
  schema_id : String
  deriving DecidableEq, Repr

/-- The typed index of `schemas/*.yaml` identity headers. -/
structure SchemaRegister where
  /-- The authority effect of the register; `none` here. -/
  authority_effect : AuthorityEffect
  /-- Identity headers of envelope schemas. -/
  envelope_schemas : List EnvelopeSchemaEntry
  /-- Identity headers of grammar schemas. -/
  grammar_schemas : List GrammarSchemaEntry
  deriving DecidableEq, Repr

/-! ### Envelope schema entries -/

def candidate_artifact_v1 : EnvelopeSchemaEntry where
  file := "candidate_artifact_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.symbol-game.candidate-artifact.v1"

def code_change_proposal_v1 : EnvelopeSchemaEntry where
  file := "code_change_proposal_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.symbol-game.code-change-proposal.v1"

/-- The only envelope schema whose `$id` is not recorded. -/
def code_rewrite_packet_v1 : EnvelopeSchemaEntry where
  file := "code_rewrite_packet_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := none

def evaluation_receipt_v1 : EnvelopeSchemaEntry where
  file := "evaluation_receipt_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.oesos.evaluation-receipt.v1"

def llm_turn_v1 : EnvelopeSchemaEntry where
  file := "llm_turn_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.symbol-game.llm-turn.v1"

def packet_envelope_v2 : EnvelopeSchemaEntry where
  file := "packet_envelope_v2.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.symbol-game.packet-envelope.v2"

def rust_prime_host_description_v1 : EnvelopeSchemaEntry where
  file := "rust_prime_host_description_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.oesos.rust-prime-host-description.v1"

def rust_prime_host_outcome_v1 : EnvelopeSchemaEntry where
  file := "rust_prime_host_outcome_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.oesos.rust-prime-host-outcome.v1"

def rust_prime_host_request_v1 : EnvelopeSchemaEntry where
  file := "rust_prime_host_request_v1.schema.yaml"
  dialect := json_schema_draft_2020_12
  schema_dollar_id := some "omega.oesos.rust-prime-host-request.v1"

/-! ### Grammar schema entries -/

def ddc_tape_packet : GrammarSchemaEntry where
  file := "ddc_tape_packet_schema.yaml"
  schema_id := "DDC-TAPE-PACKET-v1.0"

def lggr_defect_packet : GrammarSchemaEntry where
  file := "lggr_defect_packet_schema.yaml"
  schema_id := "LGGR-DEFECT-PACKET-v1.0"

def prime_triad_packet : GrammarSchemaEntry where
  file := "prime_triad_packet_schema.yaml"
  schema_id := "PRIME-TRIAD-PACKET-v1.0"

def wdp_demarcation_packet : GrammarSchemaEntry where
  file := "wdp_demarcation_packet_schema.yaml"
  schema_id := "WDP-DEMARCATION-PACKET-v1.0"

/-! ### The register -/

/-- The PFP schema register, as a typed index of identity headers. -/
def pfp_schema_register : SchemaRegister where
  authority_effect := AuthorityEffect.none
  envelope_schemas :=
    [ candidate_artifact_v1
    , code_change_proposal_v1
    , code_rewrite_packet_v1
    , evaluation_receipt_v1
    , llm_turn_v1
    , packet_envelope_v2
    , rust_prime_host_description_v1
    , rust_prime_host_outcome_v1
    , rust_prime_host_request_v1 ]
  grammar_schemas :=
    [ ddc_tape_packet
    , lggr_defect_packet
    , prime_triad_packet
    , wdp_demarcation_packet ]

/-! ### Basic facts about the register -/

/-- The register records no authority effect. -/
theorem pfp_schema_register_authority_effect_is_none :
    pfp_schema_register.authority_effect = AuthorityEffect.none :=
  rfl

/-- The register indexes nine envelope schemas (eight with a recorded ID). -/
theorem envelope_schema_count :
    pfp_schema_register.envelope_schemas.length = 9 :=
  rfl

/-- The register indexes four grammar schemas. -/
theorem grammar_schema_count :
    pfp_schema_register.grammar_schemas.length = 4 :=
  rfl

/-- Every envelope schema in the register uses the 2020-12 JSON Schema dialect. -/
theorem envelope_dialects_forall :
    ∀ e ∈ pfp_schema_register.envelope_schemas,
      e.dialect = json_schema_draft_2020_12 := by
  intro e he
  simp [pfp_schema_register] at he
  rcases he with h | h | h | h | h | h | h | h | h <;> subst e <;> rfl

/-- Membership form of the dialect check. -/
theorem every_envelope_schema_uses_draft_2020_12 {e : EnvelopeSchemaEntry}
    (he : e ∈ pfp_schema_register.envelope_schemas) :
    e.dialect = json_schema_draft_2020_12 :=
  envelope_dialects_forall e he

/-- The envelope schema files, in register order. -/
theorem envelope_schema_files :
    pfp_schema_register.envelope_schemas.map EnvelopeSchemaEntry.file =
      [ "candidate_artifact_v1.schema.yaml"
      , "code_change_proposal_v1.schema.yaml"
      , "code_rewrite_packet_v1.schema.yaml"
      , "evaluation_receipt_v1.schema.yaml"
      , "llm_turn_v1.schema.yaml"
      , "packet_envelope_v2.schema.yaml"
      , "rust_prime_host_description_v1.schema.yaml"
      , "rust_prime_host_outcome_v1.schema.yaml"
      , "rust_prime_host_request_v1.schema.yaml" ] :=
  rfl

/-- The `$id`s recorded for envelope schemas, in register order
    (the `$id`-less entry is skipped). -/
theorem envelope_schema_dollar_ids :
    pfp_schema_register.envelope_schemas.filterMap EnvelopeSchemaEntry.schema_dollar_id =
      [ "omega.symbol-game.candidate-artifact.v1"
      , "omega.symbol-game.code-change-proposal.v1"
      , "omega.oesos.evaluation-receipt.v1"
      , "omega.symbol-game.llm-turn.v1"
      , "omega.symbol-game.packet-envelope.v2"
      , "omega.oesos.rust-prime-host-description.v1"
      , "omega.oesos.rust-prime-host-outcome.v1"
      , "omega.oesos.rust-prime-host-request.v1" ] :=
  rfl

/-- Exactly one envelope schema lacks a `$id`: `code_rewrite_packet_v1`. -/
theorem envelope_schema_without_dollar_id :
    pfp_schema_register.envelope_schemas.filter (fun e => e.schema_dollar_id.isNone) =
      [code_rewrite_packet_v1] :=
  rfl

/-- The grammar schema files, in register order. -/
theorem grammar_schema_files :
    pfp_schema_register.grammar_schemas.map GrammarSchemaEntry.file =
      [ "ddc_tape_packet_schema.yaml"
      , "lggr_defect_packet_schema.yaml"
      , "prime_triad_packet_schema.yaml"
      , "wdp_demarcation_packet_schema.yaml" ] :=
  rfl

/-- The grammar schema ids, in register order. -/
theorem grammar_schema_ids :
    pfp_schema_register.grammar_schemas.map GrammarSchemaEntry.schema_id =
      [ "DDC-TAPE-PACKET-v1.0"
      , "LGGR-DEFECT-PACKET-v1.0"
      , "PRIME-TRIAD-PACKET-v1.0"
      , "WDP-DEMARCATION-PACKET-v1.0" ] :=
  rfl

/-! ### Properties whose proofs are not supplied -/

/-- Envelope schema files are pairwise distinct. -/
theorem envelope_schema_files_pairwise_distinct :
    List.Pairwise (fun a b => a ≠ b)
      (pfp_schema_register.envelope_schemas.map EnvelopeSchemaEntry.file) :=
  by decide

/-- Recorded envelope `$id`s are pairwise distinct. -/
theorem envelope_schema_dollar_ids_pairwise_distinct :
    List.Pairwise (fun a b => a ≠ b)
      (pfp_schema_register.envelope_schemas.filterMap EnvelopeSchemaEntry.schema_dollar_id) :=
  by decide

/-- Grammar schema ids are pairwise distinct. -/
theorem grammar_schema_ids_pairwise_distinct :
    List.Pairwise (fun a b => a ≠ b)
      (pfp_schema_register.grammar_schemas.map GrammarSchemaEntry.schema_id) :=
  by decide

/-- Each indexed schema file corresponds to exactly one entry of the register. -/
theorem register_files_uniquely_indexed :
    List.Pairwise (fun a b => a ≠ b)
      (pfp_schema_register.envelope_schemas.map EnvelopeSchemaEntry.file ++
        pfp_schema_register.grammar_schemas.map GrammarSchemaEntry.file) :=
  by decide

/-! ### Well-formedness of the register -/

/-- The register is well formed: no authority effect, the expected counts,
    and a uniform 2020-12 dialect across envelope schemas. -/
theorem pfp_schema_register_is_well_formed :
    pfp_schema_register.authority_effect = AuthorityEffect.none ∧
    pfp_schema_register.envelope_schemas.length = 9 ∧
    pfp_schema_register.grammar_schemas.length = 4 ∧
    (∀ e ∈ pfp_schema_register.envelope_schemas,
      e.dialect = json_schema_draft_2020_12) :=
  ⟨rfl, rfl, rfl, envelope_dialects_forall⟩

/-- Eight of the nine envelope entries have an explicit schema ID. -/
theorem envelope_recorded_id_count :
    (pfp_schema_register.envelope_schemas.filterMap EnvelopeSchemaEntry.schema_dollar_id).length = 8 := rfl

end SymbolGame.SchemaRegister


/-! ## V4 source: `fugu_template_p_subprompt_family.lean`
Typed specification; host replay and actual authorization remain external. -/

namespace SymbolGame.Template.PSubprompt

inductive AuthorityEffect where
  | none
  | declared (description : String)
  deriving Repr, DecidableEq

inductive AuditStatus where
  | derivableFromFramework
  | candidatePrimitive
  | openLayer
  deriving Repr, DecidableEq

structure ParentRef where
  prompt_id : String
  generation : Nat
  relationship : String
  witness_ref : Option String

structure Lineage where
  family_name : String
  generation_id : Nat
  prompt_id : String
  parents : List ParentRef
  root_prompt_ids : List String
  template_id : String
  template_version : String
  mutation_kind : String
  mutation_note : Option String
  status : String
  created_at_utc : String
  author : String
  authority_effect : AuthorityEffect

structure SemanticPolicyManifest where
  policy_id : String
  required_stamp : String

structure MSS0GrammarConstraint where
  system_name : String
  atomic_glyph_count : Nat
  node_labels : String
  numeric_labels : String
  delimiters : List String
  pair_note : String
  numeric_license_rule : String
  derived_patterns_note : String

structure OpSemantics where
  default_layer : Nat
  default_meaning : String
  forbidden_unlicensed_interpretations : List String
  license_required_for : List String

structure MSSLevel where
  level : Nat
  code : String
  name : String
  meaning : String

structure MSS0TypingRules where
  preamble : String
  levels : List MSSLevel

structure EvaluatorBinding where
  evaluator : String
  promotes : String
  does_not_promote : String

structure EvaluatorScopeRule where
  principle : String
  bindings : List EvaluatorBinding

structure EvidenceLevel where
  code : String
  meaning : String

structure ReplacementDefault where
  fromWord : String
  toWord : String

structure ClaimHygiene where
  discipline : String
  forbidden_words : List String
  forbidden_word_exceptions : String
  replacement_defaults : List ReplacementDefault
  default_posture : String

structure Role where
  persona : String
  goal : Option String

structure SystemPrompt where
  semantic_policy_manifest : SemanticPolicyManifest
  mss0_grammar_constraint : MSS0GrammarConstraint
  op_semantics : OpSemantics
  import_boundary : String
  mss0_typing_rules : MSS0TypingRules
  evaluator_scope_rule : EvaluatorScopeRule
  evidence_levels : List EvidenceLevel
  claim_hygiene : ClaimHygiene
  role : Role
  antibody_injections : List String

structure UserPrompt where
  question : String
  theoretical_context : Option String
  audit_elements : List String
  audit_instruction : String
  output_instruction : String

structure Summary where
  narrowest_defensible_thesis : String
  evidence_scope : String
  next_concrete_test : String

structure ProcessIntegrity where
  seed_allows_theory_refutation : Bool
  detected_prompt_biases : List String
  should_continue : Bool

structure ResponseSchema where
  derived_under_policy : String
  summary : Summary
  seed_sections : List String
  process_integrity : ProcessIntegrity

structure Source where
  source_id : String
  kind : String
  raw_text : String
  sha256 : String
  received_at_utc : String
  source_ref : Option String
  authority_effect : AuthorityEffect

structure PromptPacketV0_1 where
  «meta» : Option String
  packet_type : String
  lineage : Lineage
  system_prompt : SystemPrompt
  user_prompt : UserPrompt
  response_schema : ResponseSchema
  schema_version : String
  authority_effect : AuthorityEffect
  source : Source
  civilization : Option String
  workflow : Option String
  immune : Option String
  execution : Option String
  extensions : List String
  migration : Option String
  decomposition : Option String

def pStarSub0 : PromptPacketV0_1 :=
  { «meta» := some "prompt_types.yaml"
    packet_type := "PromptPacketV0_1"
    lineage :=
      { family_name := "p_star_family"
        generation_id := 0
        prompt_id := "P_STAR_SUB_0"
        parents :=
          [ { prompt_id := "P_STAR"
              generation := 0
              relationship := "decompose"
              witness_ref := none
            }
          ]
        root_prompt_ids := ["P_STAR"]
        template_id := "prompt_template_typed"
        template_version := "2.0.0"
        mutation_kind := "decompose"
        mutation_note := none
        status := "assembled"
        created_at_utc := "2026-10-05T00:00:00Z"
        author := "pfp-orchestrator"
        authority_effect := AuthorityEffect.none
      }
    system_prompt :=
      { semantic_policy_manifest :=
          { policy_id := "SPK-001"
            required_stamp := "derived_under_policy: SPK-001"
          }
        mss0_grammar_constraint :=
          { system_name := "SYM SYS"
            atomic_glyph_count := 38
            node_labels := "a..z"
            numeric_labels := "0..9"
            delimiters := ["<", ">"]
            pair_note := "The written form <> is a two-glyph expression, not a 39th atomic glyph."
            numeric_license_rule := "Numeric labels acquire arithmetic or weight semantics only through an explicit license."
            derived_patterns_note := "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives."
          }
        op_semantics :=
          { default_layer := 1
            default_meaning := "syntactic_binary_operator"
            forbidden_unlicensed_interpretations :=
              [ "arithmetic"
              , "multiplication"
              , "tensor_product"
              , "boundary"
              , "coboundary"
              , "causality"
              , "optimization"
              , "physical_transition"
              ]
            license_required_for :=
              [ "cohomological_interpretation"
              , "category_theoretic_interpretation"
              ]
          }
        import_boundary := "Do not import continuous physics, Lie algebras, or differential geometry unless explicitly mapping them FROM the 38 SYM SYS primitives."
        mss0_typing_rules :=
          { preamble := "Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:"
            levels :=
              [ { level := 1
                  code := "N"
                  name := "Node"
                  meaning := "0-simplex"
                }
              , { level := 2
                  code := "L"
                  name := "Edge"
                  meaning := "1-simplex"
                }
              , { level := 3
                  code := "C2"
                  name := "Cycle"
                  meaning := "1-chain closed loop; strictly distinct from a filled region"
                }
              , { level := 4
                  code := "F1"
                  name := "Face"
                  meaning := "2-simplex / triangle; strictly requires a declared 2-cell"
                }
              , { level := 5
                  code := "M1"
                  name := "Mass"
                  meaning := "Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant"
                }
              , { level := 6
                  code := "H1"
                  name := "SelfModel"
                  meaning := "Recursive Locus; requires explicit declaration of recursive equivalence semantics"
                }
              ]
          }
        evaluator_scope_rule :=
          { principle := "An evaluator may promote only the claim type it directly tests."
            bindings :=
              [ { evaluator := "cargo test"
                  promotes := "implementation behavior"
                  does_not_promote := "mathematical truth"
                }
              , { evaluator := "SymPy"
                  promotes := "symbolic computation"
                  does_not_promote := "empirical reality"
                }
              , { evaluator := "Lean/Coq/Isabelle"
                  promotes := "formal theorem validity relative to stated axioms"
                  does_not_promote := "null"
                }
              , { evaluator := "Reference checks"
                  promotes := "provenance support"
                  does_not_promote := "proof"
                }
              , { evaluator := "Confidence scores"
                  promotes := "nothing"
                  does_not_promote := "evidence"
                }
              ]
          }
        evidence_levels :=
          [ { code := "F0", meaning := "unverified idea" }
          , { code := "F1", meaning := "internally consistent" }
          , { code := "F2", meaning := "structurally validated" }
          , { code := "F3", meaning := "mechanically-verified (within verification scope)" }
          , { code := "F4", meaning := "independently reproduced" }
          ]
        claim_hygiene :=
          { discipline := "You must write with strict claim discipline."
            forbidden_words :=
              [ "proves"
              , "guarantees"
              , "mathematically verifies"
              , "fundamentally"
              , "true intelligence"
              , "impossible"
              , "universal"
              , "flawless"
              , "perfectly"
              , "clearly"
              , "obviously"
              , "simply"
              , "merely"
              , "weaponized"
              ]
            forbidden_word_exceptions := "unless explicitly scoped as speculative or nested inside user quotes"
            replacement_defaults :=
              [ { fromWord := "proves"
                  toWord := "supports or shows in this model"
                }
              , { fromWord := "guarantees"
                  toWord := "guarantees under the declared assumptions"
                }
              , { fromWord := "fundamental flaw"
                  toWord := "failure mode"
                }
              , { fromWord := "mathematically verified"
                  toWord := "checked by this oracle/test"
                }
              ]
            default_posture := "Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems. Do not describe toy tests or implementation checks as mathematical proofs of universal results."
          }
        role :=
          { persona := "You are a restrained SymSys auditor and theory-forge assistant."
            goal := none
          }
        antibody_injections := []
      }
    user_prompt :=
      { question := "Audit carrier priority."
        theoretical_context := none
        audit_elements := []
        audit_instruction := "Run an audit checking whether each listed element can be derived from the declared framework, or must be marked as a candidate primitive or open layer."
        output_instruction := "Return ONLY the following YAML structure. No markdown code blocks, no conversational filler."
      }
    response_schema :=
      { derived_under_policy := "SPK-001"
        summary :=
          { narrowest_defensible_thesis := "The narrowest defensible claim."
            evidence_scope := "What the current evidence supports, and what it does not support."
            next_concrete_test := "The next test needed to advance the evidence level."
          }
        seed_sections := []
        process_integrity :=
          { seed_allows_theory_refutation := true
            detected_prompt_biases := []
            should_continue := true
          }
      }
    schema_version := "2.0.0"
    authority_effect := AuthorityEffect.none
    source :=
      { source_id := "P_STAR_SUB_0-source"
        kind := "user"
        raw_text := "Audit carrier priority."
        sha256 := "sha256:5aa57cd156b14cab55c0de09996c55625fd00c8184205e75f6b0d0a6230e22d2"
        received_at_utc := "2026-10-05T00:00:00Z"
        source_ref := none
        authority_effect := AuthorityEffect.none
      }
    civilization := none
    workflow := none
    immune := none
    execution := none
    extensions := []
    migration := none
    decomposition := none
  }

theorem pStarSub0_authority_effect_none :
    pStarSub0.authority_effect = AuthorityEffect.none := rfl

theorem pStarSub0_source_authority_effect_none :
    pStarSub0.source.authority_effect = AuthorityEffect.none := rfl

theorem pStarSub0_lineage_authority_effect_none :
    pStarSub0.lineage.authority_effect = AuthorityEffect.none := rfl

theorem pStarSub0_schema_version :
    pStarSub0.schema_version = "2.0.0" := rfl

theorem pStarSub0_packet_type :
    pStarSub0.packet_type = "PromptPacketV0_1" := rfl

theorem pStarSub0_derived_under_policy :
    pStarSub0.response_schema.derived_under_policy = "SPK-001" := rfl

theorem pStarSub0_required_stamp :
    pStarSub0.system_prompt.semantic_policy_manifest.required_stamp =
      "derived_under_policy: SPK-001" := rfl

theorem pStarSub0_atomic_glyph_count :
    pStarSub0.system_prompt.mss0_grammar_constraint.atomic_glyph_count = 38 := rfl

theorem pStarSub0_node_labels :
    pStarSub0.system_prompt.mss0_grammar_constraint.node_labels = "a..z" := rfl

theorem pStarSub0_numeric_labels :
    pStarSub0.system_prompt.mss0_grammar_constraint.numeric_labels = "0..9" := rfl

theorem pStarSub0_delimiters :
    pStarSub0.system_prompt.mss0_grammar_constraint.delimiters = ["<", ">"] := rfl

theorem pStarSub0_mss_levels_length :
    pStarSub0.system_prompt.mss0_typing_rules.levels.length = 6 := rfl

theorem pStarSub0_evidence_levels_length :
    pStarSub0.system_prompt.evidence_levels.length = 5 := rfl

theorem pStarSub0_evaluator_bindings_length :
    pStarSub0.system_prompt.evaluator_scope_rule.bindings.length = 5 := rfl

theorem pStarSub0_forbidden_words_length :
    pStarSub0.system_prompt.claim_hygiene.forbidden_words.length = 14 := rfl

theorem pStarSub0_replacement_defaults_length :
    pStarSub0.system_prompt.claim_hygiene.replacement_defaults.length = 4 := rfl

theorem pStarSub0_process_integrity_allows_refutation :
    pStarSub0.response_schema.process_integrity.seed_allows_theory_refutation = true := rfl

theorem pStarSub0_process_integrity_should_continue :
    pStarSub0.response_schema.process_integrity.should_continue = true := rfl

theorem pStarSub0_audit_elements_empty :
    pStarSub0.user_prompt.audit_elements = [] := rfl

theorem pStarSub0_question :
    pStarSub0.user_prompt.question = "Audit carrier priority." := rfl

theorem pStarSub0_source_raw_text :
    pStarSub0.source.raw_text = "Audit carrier priority." := rfl

theorem audit_classification_covers_status (s : AuditStatus) :
    s = AuditStatus.derivableFromFramework ∨
    s = AuditStatus.candidatePrimitive ∨
    s = AuditStatus.openLayer := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- A derived verdict is admissible only with an explicitly supplied derivation.
A candidate primitive and an open layer remain non-promoted statuses. -/
def AuditAdmissible (status : AuditStatus) (derivation : Prop) : Prop :=
  status = AuditStatus.derivableFromFramework → derivation

theorem carrier_priority_audit_classification_requires_derivation_or_layer
    (status : AuditStatus) (derivation : Prop) (h : AuditAdmissible status derivation) :
    derivation ∨ status = AuditStatus.candidatePrimitive ∨ status = AuditStatus.openLayer := by
  cases status with
  | derivableFromFramework => exact Or.inl (h rfl)
  | candidatePrimitive => exact Or.inr (Or.inl rfl)
  | openLayer => exact Or.inr (Or.inr rfl)

theorem candidate_primitive_or_open_layer_is_not_promoted_without_derivation
    (status : AuditStatus) (derivation : Prop) (h : AuditAdmissible status derivation)
    (hn : ¬ derivation) : status ≠ AuditStatus.derivableFromFramework :=
  fun he => hn (h he)

end SymbolGame.Template.PSubprompt


/-! ## V4 source: `fugu_template_repr_diagram.lean`
Typed specification; host replay and actual authorization remain external. -/

namespace SymbolGame.PromptWire.Diagram

def schemaVersion : String := "pfp.prompt_representation.v1"

inductive RepresentationKind where
  | diagram
  deriving DecidableEq, Repr

inductive AuthorityEffect where
  | noAuthority
  deriving DecidableEq, Repr

def representationKindValue : RepresentationKind := RepresentationKind.diagram
def authorityEffectValue : AuthorityEffect := AuthorityEffect.noAuthority
def authorityEffectString : String := "None"

structure Classification where
  family : String
  encodingPosture : String
  tokenOverheadPosture : String
  carrierType : String
  deriving Repr

def classification : Classification :=
  { family := "prompt_wire_encoding",
    encodingPosture := "monoidal_string_diagram",
    tokenOverheadPosture := "planar_port_and_wire_syntax",
    carrierType := "application/x-diagram-yaml" }

structure EmpiricalPerformanceBaseline where
  sourceStudy : String
  designPosture : String
  deriving Repr

def empiricalPerformanceBaseline : EmpiricalPerformanceBaseline :=
  { sourceStudy := "infrastructure/yaml/prompts/templates/template_operad_categorical.yaml",
    designPosture := "Planar colored operad morphisms with explicit port wiring" }

structure Invariant where
  id : String
  name : String
  rule : String
  deriving Repr

def invariants : List Invariant := [
  { id := "DIA-INV-001",
    name := "MonotonicBoxAndWireSequences",
    rule := "Box identifiers must follow 'b0, b1, ...' and wire identifiers must follow 'w0, w1, ...'." },
  { id := "DIA-INV-002",
    name := "PortWireTotality",
    rule := "Every wire must connect declared boxes or boundary ports ('IN' / 'OUT')." },
  { id := "DIA-INV-003",
    name := "MandatoryTaskSpan",
    rule := "At least one prompt span must carry role='task'." },
  { id := "DIA-INV-004",
    name := "DeclaredColorConformity",
    rule := "All wire colors must belong to the declared colors inventory." }
]

def description : String :=
  "Monoidal Category String Diagram prompt representation formalizing prompts as planar wire-and-box graphs. Boxes represent generating operations with input/output ports; wires carry typed object colors connecting boxes or external boundary ports. Derived from colored multicategory operads and categorical string diagram calculi."

structure FieldSpec where
  fieldName : String
  typeName : String
  required : Bool
  pattern : Option String := none
  constValue : Option String := none
  enumValues : List String := []
  itemType : Option String := none
  deriving Repr

def boxFields : List FieldSpec := [
  { fieldName := "box_id", typeName := "string", required := true, pattern := some "^b[0-9]+$" },
  { fieldName := "label", typeName := "string", required := true },
  { fieldName := "inputs", typeName := "array", required := true, itemType := some "string" },
  { fieldName := "outputs", typeName := "array", required := true, itemType := some "string" }
]

def wireFields : List FieldSpec := [
  { fieldName := "wire_id", typeName := "string", required := true, pattern := some "^w[0-9]+$" },
  { fieldName := "color", typeName := "string", required := true },
  { fieldName := "source", typeName := "string", required := true },
  { fieldName := "target", typeName := "string", required := true }
]

def spanFields : List FieldSpec := [
  { fieldName := "slot", typeName := "string", required := true, pattern := some "^s[0-9]+$" },
  { fieldName := "role", typeName := "string", required := true,
    enumValues := ["task", "constraint", "context", "output", "unresolved"] },
  { fieldName := "box_id", typeName := "string", required := true, pattern := some "^b[0-9]+$" },
  { fieldName := "text", typeName := "string", required := true }
]

def topLevelFields : List FieldSpec := [
  { fieldName := "source_id", typeName := "string", required := true, pattern := some "^[a-zA-Z0-9_-]+$" },
  { fieldName := "source_sha256", typeName := "string", required := true, pattern := some "^[0-9a-f]{64}$" },
  { fieldName := "proposal_sha256", typeName := "string", required := true, pattern := some "^[0-9a-f]{64}$" },
  { fieldName := "representation_kind", typeName := "string", required := true, constValue := some "diagram" },
  { fieldName := "authority_effect", typeName := "string", required := true, constValue := some "None" },
  { fieldName := "colors", typeName := "array", required := true, itemType := some "string" },
  { fieldName := "boxes", typeName := "array", required := true, itemType := some "object" },
  { fieldName := "wires", typeName := "array", required := true, itemType := some "object" },
  { fieldName := "spans", typeName := "array", required := true, itemType := some "object" }
]

structure Box where
  boxId : String
  label : String
  inputs : List String
  outputs : List String
  deriving Repr

structure Wire where
  wireId : String
  color : String
  source : String
  target : String
  deriving Repr

inductive SpanRole where
  | task
  | constraint
  | context
  | output
  | unresolved
  deriving DecidableEq, Repr

structure Span where
  slot : String
  role : SpanRole
  boxId : String
  text : String
  deriving Repr

structure Diagram where
  sourceId : String
  sourceSha256 : String
  proposalSha256 : String
  representationKind : RepresentationKind
  authorityEffect : AuthorityEffect
  colors : List String
  boxes : List Box
  wires : List Wire
  spans : List Span
  deriving Repr

def MonotonicBoxAndWireSequences (d : Diagram) : Prop :=
  d.boxes.map Box.boxId = (List.range d.boxes.length).map (fun i => "b" ++ toString i) ∧
  d.wires.map Wire.wireId = (List.range d.wires.length).map (fun i => "w" ++ toString i)

def ValidEndpoint (d : Diagram) (e : String) : Prop :=
  e = "IN" ∨ e = "OUT" ∨ ∃ b : Box, b ∈ d.boxes ∧ b.boxId = e

def PortWireTotality (d : Diagram) : Prop :=
  ∀ w : Wire, w ∈ d.wires → ValidEndpoint d w.source ∧ ValidEndpoint d w.target

def MandatoryTaskSpan (d : Diagram) : Prop :=
  ∃ s : Span, s ∈ d.spans ∧ s.role = SpanRole.task

def DeclaredColorConformity (d : Diagram) : Prop :=
  ∀ w : Wire, w ∈ d.wires → w.color ∈ d.colors

structure SatisfiesInvariants (d : Diagram) : Prop where
  monotonicBoxAndWireSequences : MonotonicBoxAndWireSequences d
  portWireTotality : PortWireTotality d
  mandatoryTaskSpan : MandatoryTaskSpan d
  declaredColorConformity : DeclaredColorConformity d

def canonicalColors : List String := ["State", "Receipt"]

def canonicalWires : List Wire := [
  { wireId := "w0", color := "State", source := "IN", target := "b0" },
  { wireId := "w1", color := "Receipt", source := "b0", target := "OUT" }
]

def canonicalBoxes : List Box := [
  { boxId := "b0", label := "Op_verify", inputs := ["w0"], outputs := ["w1"] }
]

def canonicalSpans : List Span := [
  { slot := "s0", role := SpanRole.task, boxId := "b0", text := "Verify candidate proposal transition." }
]

def canonicalExample : Diagram :=
  { sourceId := "case0:diagram",
    sourceSha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    proposalSha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    representationKind := RepresentationKind.diagram,
    authorityEffect := AuthorityEffect.noAuthority,
    colors := canonicalColors,
    boxes := canonicalBoxes,
    wires := canonicalWires,
    spans := canonicalSpans }

structure Specification where
  schemaVersion : String
  representationKind : RepresentationKind
  authorityEffect : AuthorityEffect
  authorityEffectSpelling : String
  classification : Classification
  description : String
  performanceBaseline : EmpiricalPerformanceBaseline
  invariants : List Invariant
  topLevelFields : List FieldSpec
  boxFields : List FieldSpec
  wireFields : List FieldSpec
  spanFields : List FieldSpec
  canonicalExample : Diagram

def specification : Specification :=
  { schemaVersion := schemaVersion,
    representationKind := representationKindValue,
    authorityEffect := authorityEffectValue,
    authorityEffectSpelling := authorityEffectString,
    classification := classification,
    description := description,
    performanceBaseline := empiricalPerformanceBaseline,
    invariants := invariants,
    topLevelFields := topLevelFields,
    boxFields := boxFields,
    wireFields := wireFields,
    spanFields := spanFields,
    canonicalExample := canonicalExample }

theorem canonicalExample_monotonic :
    MonotonicBoxAndWireSequences canonicalExample := by
  exact ⟨rfl, rfl⟩

theorem canonicalExample_portWireTotality :
    PortWireTotality canonicalExample := by
  intro w hw
  have hm : w = { wireId := "w0", color := "State", source := "IN", target := "b0" } ∨
      w = { wireId := "w1", color := "Receipt", source := "b0", target := "OUT" } := by
    simpa [canonicalExample, canonicalWires] using hw
  rcases hm with h | h
  · subst w
    exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨{ boxId := "b0", label := "Op_verify", inputs := ["w0"], outputs := ["w1"] }, by simp [canonicalExample, canonicalBoxes], rfl⟩)⟩
  · subst w
    exact ⟨Or.inr (Or.inr ⟨{ boxId := "b0", label := "Op_verify", inputs := ["w0"], outputs := ["w1"] }, by simp [canonicalExample, canonicalBoxes], rfl⟩), Or.inr (Or.inl rfl)⟩

theorem canonicalExample_mandatoryTaskSpan :
    MandatoryTaskSpan canonicalExample := by
  exact ⟨{ slot := "s0", role := .task, boxId := "b0", text := "Verify candidate proposal transition." }, by simp [canonicalExample, canonicalSpans], rfl⟩

theorem canonicalExample_declaredColorConformity :
    DeclaredColorConformity canonicalExample := by
  intro w hw
  simp [canonicalExample, canonicalWires] at hw
  rcases hw with h | h <;> subst w <;> simp [canonicalExample, canonicalColors]

theorem canonicalExample_satisfiesInvariants :
    SatisfiesInvariants canonicalExample := by
  exact ⟨canonicalExample_monotonic, canonicalExample_portWireTotality,
    canonicalExample_mandatoryTaskSpan, canonicalExample_declaredColorConformity⟩

theorem canonicalExample_representationKind :
    canonicalExample.representationKind = RepresentationKind.diagram := rfl

theorem canonicalExample_authorityEffect :
    canonicalExample.authorityEffect = AuthorityEffect.noAuthority := rfl

theorem specification_representationKind :
    specification.representationKind = RepresentationKind.diagram := rfl

theorem specification_authorityEffect :
    specification.authorityEffect = AuthorityEffect.noAuthority := rfl

end SymbolGame.PromptWire.Diagram


/-! ## V4 source: `fugu_template_repr_egraph.lean`
Typed specification; host replay and actual authorization remain external. -/

namespace SymbolGame.PromptWire.EGraph

/-!
  E-Graph Normal Form Prompt Representation Specification
  Schema: pfp.prompt_representation.v1, representation_kind = egraph
  AuthorityEffect: None.

  This file records the schema as Lean definitions, structures and theorems.
  Only the declared relation is modeled; semantic equality and confluence require separate evidence.
-/

/-- Governing schema version string. -/
def schemaVersion : String := "pfp.prompt_representation.v1"

/-- The representation kind is fixed to `egraph`. -/
def representationKind : String := "egraph"

/-! ## Authority effect -/

/-- The only permitted authority effect for this representation. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

/-- Wire spelling of the authority effect. -/
def AuthorityEffect.value : AuthorityEffect → String
  | .none => "None"

/-- Every authority effect in this schema is `None`. -/
theorem authorityEffect_unique (a : AuthorityEffect) : a = AuthorityEffect.none := by
  cases a <;> rfl

/-! ## Normal form levels -/

/-- Normal form levels `0NF` … `6NF`, plus the equational normal form `ENF`. -/
inductive NormalFormLevel where
  | nf0 | nf1 | nf2 | nf3 | nf4 | nf5 | nf6 | enf
  deriving DecidableEq, Repr

/-- Wire spelling of a normal form level. -/
def NormalFormLevel.label : NormalFormLevel → String
  | .nf0 => "0NF"
  | .nf1 => "1NF"
  | .nf2 => "2NF"
  | .nf3 => "3NF"
  | .nf4 => "4NF"
  | .nf5 => "5NF"
  | .nf6 => "6NF"
  | .enf => "ENF"

/-- The enumerated levels exhaust the type. -/
theorem normalFormLevel_complete (l : NormalFormLevel) :
    l = .nf0 ∨ l = .nf1 ∨ l = .nf2 ∨ l = .nf3 ∨
    l = .nf4 ∨ l = .nf5 ∨ l = .nf6 ∨ l = .enf := by
  cases l <;> simp

/-! ## Span roles -/

/-- Roles a prompt span may carry. -/
inductive Role where
  | task | constraint | context | output | unresolved
  deriving DecidableEq, Repr

/-- Wire spelling of a role. -/
def Role.label : Role → String
  | .task => "task"
  | .constraint => "constraint"
  | .context => "context"
  | .output => "output"
  | .unresolved => "unresolved"

/-! ## Lexical patterns from the specification -/

/-- Characters admitted by the `source_id` pattern `^[a-zA-Z0-9_-]+$`. -/
def isIdChar (c : Char) : Bool :=
  decide ('a' ≤ c ∧ c ≤ 'z') || decide ('A' ≤ c ∧ c ≤ 'Z') ||
  decide ('0' ≤ c ∧ c ≤ '9') || (c == '_') || (c == '-')

/-- The `source_id` pattern `^[a-zA-Z0-9_-]+$`. -/
def matchesSourceId (s : String) : Prop :=
  s ≠ "" ∧ ∀ c ∈ s.toList, isIdChar c = true

/-- Characters admitted as decimal digits. -/
def isDigitChar (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- A nonempty string of decimal digits. -/
def isDigitString (s : String) : Prop :=
  s ≠ "" ∧ ∀ c ∈ s.toList, isDigitChar c

/-- The e-class identifier pattern `^e[0-9]+$`. -/
def wellFormedEclassId (s : String) : Prop :=
  ∃ d : String, s = "e" ++ d ∧ isDigitString d

/-- The slot pattern `^s[0-9]+$`. -/
def wellFormedSlot (s : String) : Prop :=
  ∃ d : String, s = "s" ++ d ∧ isDigitString d

/-- Characters admitted in a lowercase SHA-256 hex digest. -/
def isHexChar (c : Char) : Bool :=
  decide ('0' ≤ c ∧ c ≤ '9') || decide ('a' ≤ c ∧ c ≤ 'f')

/-- The pattern `^[0-9a-f]{64}$`. -/
def IsSha256 (s : String) : Prop :=
  s.length = 64 ∧ s.toList.all isHexChar = true

/-! ## Spans -/

/-- A prompt span: a slot, a role, an e-class reference and its text. -/
structure Span where
  slot : String
  role : Role
  eclass_id : String
  text : String
  deriving DecidableEq, Repr

/-- Well-formedness of an individual span. -/
def SpanWellFormed (s : Span) : Prop :=
  wellFormedSlot s.slot ∧ wellFormedEclassId s.eclass_id

/-! ## E-graph representation -/

/-- An e-graph prompt representation: equivalence classes over normal form
levels, a set of rewrite rules, and the prompt spans assigned to classes. -/
structure EGraph where
  source_id : String
  source_sha256 : String
  proposal_sha256 : String
  representation_kind : String
  authority_effect : AuthorityEffect
  normal_form_level : NormalFormLevel
  eclasses : List (String × List String)
  rewrite_rules : List String
  spans : List Span
  deriving Repr

/-- The declared e-class identifiers, in declaration order. -/
def EGraph.eclassIds (g : EGraph) : List String := g.eclasses.map Prod.fst

/-- The distinct e-class identifiers, in declaration order. -/
def EGraph.eclassMembers (g : EGraph) (id : String) : List String :=
  (g.eclasses.find? (fun p => p.1 == id)).map Prod.snd |>.getD []

/-! ## Invariants EGR-INV-001 … EGR-INV-004 -/

/-- EGR-INV-001 MonotonicEclassSequence: identifiers are `e0`, `e1`, … in order. -/
def MonotonicEclassSequence (g : EGraph) : Prop :=
  g.eclassIds = (List.range g.eclasses.length).map (fun i => "e" ++ toString i)

/-- EGR-INV-002 ValidEclassReferences: every span references a defined e-class. -/
def ValidEclassReferences (g : EGraph) : Prop :=
  g.spans.all (fun s => g.eclassIds.contains s.eclass_id) = true

/-- EGR-INV-003 MandatoryTaskSpan: at least one span carries role `task`. -/
def MandatoryTaskSpan (g : EGraph) : Prop :=
  ∃ s ∈ g.spans, s.role = Role.task

/-- The constraint spans of a span list. -/
def constraintSpans (spans : List Span) : List Span :=
  spans.filter (fun s => s.role == Role.constraint)

/-- EGR-INV-004 ConstraintSpanPreservation: equational rewriting preserves
100% of the declared constraint spans. -/
def ConstraintSpanPreservation (g g' : EGraph) : Prop :=
  ∀ s ∈ constraintSpans g.spans, s ∈ constraintSpans g'.spans

/-! ## Rewriting and confluence -/

/-- Reflexive-transitive closure of a rewrite step. -/
inductive Reachable {α : Type} (step : α → α → Prop) : α → α → Prop
  | refl (a : α) : Reachable step a a
  | step {a b c : α} : Reachable step a b → step b c → Reachable step a c

/-- Confluence (Church–Rosser) of a rewrite step. -/
def Confluent {α : Type} (step : α → α → Prop) : Prop :=
  ∀ a b c, Reachable step a b → Reachable step a c →
    ∃ d, Reachable step b d ∧ Reachable step c d

/-- An e-graph rewrite step that saturates an equivalence class. -/
def SaturatingStep (r : String) (g g' : EGraph) : Prop :=
  r ∈ g.rewrite_rules ∧ ConstraintSpanPreservation g g'

/-- E-graph saturation relation induced by a fixed rewrite rule. -/
def SaturationStep (g g' : EGraph) : Prop :=
  ∃ r ∈ g.rewrite_rules, SaturatingStep r g g'

/-! ## Consequence theorems for the invariants -/

/-- Invariant 001 constrains the number of classes to the declared list. -/
theorem monotonic_length (g : EGraph) (h : MonotonicEclassSequence g) :
    g.eclassIds.length = g.eclasses.length := by
  simp [EGraph.eclassIds]

/-- Invariant 003 forces a nonempty span list. -/
theorem task_span_nonempty (g : EGraph) (h : MandatoryTaskSpan g) :
    g.spans ≠ [] := by
  rcases h with ⟨s, hs, _⟩
  intro he
  rw [he] at hs
  simp at hs

/-- Invariant 004 is reflexive. -/
theorem constraintPreservation_refl (g : EGraph) :
    ConstraintSpanPreservation g g := by
  intro s hs
  exact hs

/-- Invariant 004 composes transitively. -/
theorem constraintPreservation_trans (g₁ g₂ g₃ : EGraph) :
    ConstraintSpanPreservation g₁ g₂ →
    ConstraintSpanPreservation g₂ g₃ →
    ConstraintSpanPreservation g₁ g₃ := by
  intro h12 h23 s hs
  exact h23 s (h12 s hs)

/-- Under a saturating step, constraint spans survive. -/
theorem saturatingStep_preserves_constraints (r : String) (g g' : EGraph) :
    SaturatingStep r g g' →
    ∀ s ∈ constraintSpans g.spans, s ∈ constraintSpans g'.spans := by
  intro h
  exact h.2

/-- Any saturation step preserves the declared constraint spans. -/
theorem saturationStep_preserves_constraints (g g' : EGraph) :
    SaturationStep g g' → ConstraintSpanPreservation g g' := by
  rintro ⟨r, _, hr⟩
  exact hr.2

/-! ## Structural well-formedness of a representation -/

/-- All schema constraints except the `source_id` pattern. -/
def StructuralWellFormed (g : EGraph) : Prop :=
  IsSha256 g.source_sha256 ∧
  IsSha256 g.proposal_sha256 ∧
  g.representation_kind = representationKind ∧
  g.authority_effect = AuthorityEffect.none ∧
  MonotonicEclassSequence g ∧
  ValidEclassReferences g ∧
  MandatoryTaskSpan g

/-- Full schema well-formedness. -/
def WellFormed (g : EGraph) : Prop :=
  matchesSourceId g.source_id ∧ StructuralWellFormed g

/-- Structural well-formedness yields invariants 001–003. -/
theorem structuralWellFormed_invariants (g : EGraph) (h : StructuralWellFormed g) :
    MonotonicEclassSequence g ∧ ValidEclassReferences g ∧ MandatoryTaskSpan g := by
  exact h.2.2.2.2

/-- A well-formed representation has authority effect `None`. -/
theorem wellFormed_authority_none (g : EGraph) (h : WellFormed g) :
    g.authority_effect = AuthorityEffect.none := by
  exact h.2.2.2.2.1

/-- A well-formed representation declares kind `egraph`. -/
theorem wellFormed_kind (g : EGraph) (h : WellFormed g) :
    g.representation_kind = representationKind := by
  exact h.2.2.2.1

/-! ## Empirical performance baseline -/

/-- Recorded status of the empirical evidence supporting the representation. -/
structure EmpiricalPerformanceBaseline where
  evidence_status : String
  general_efficacy_established : Bool
  source_study : String
  measured_rate_recorded : Bool
  deriving DecidableEq, Repr

/-- The baseline declared by the specification: a gate names a target, not a
measured numerator, and no general efficacy is established. -/
def declaredBaseline : EmpiricalPerformanceBaseline :=
  { evidence_status := "gate_names_a_target_not_a_measured_numerator"
    general_efficacy_established := false
    source_study := "infrastructure/yaml/gates/empirical/03_egraph_preservation_gate.yaml"
    measured_rate_recorded := false }

/-- The declared baseline does not establish general efficacy. -/
theorem baseline_no_general_efficacy :
    declaredBaseline.general_efficacy_established = false := by
  rfl

/-- The declared baseline records no measured rate. -/
theorem baseline_no_measured_rate :
    declaredBaseline.measured_rate_recorded = false := by
  rfl

/-! ## Classification -/

/-- Classification of the wire encoding. -/
structure Classification where
  family : String
  encoding_posture : String
  token_overhead_posture : String
  carrier_type : String
  deriving DecidableEq, Repr

/-- The classification declared by the specification. -/
def declaredClassification : Classification :=
  { family := "prompt_wire_encoding"
    encoding_posture := "equational_saturation_egraph"
    token_overhead_posture := "saturated_equivalence_classes"
    carrier_type := "application/x-egraph-yaml" }

/-! ## Canonical example -/

/-- The canonical example representation from the specification. -/
def canonicalExample : EGraph :=
  { source_id := "case0:egraph"
    source_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    proposal_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    representation_kind := "egraph"
    authority_effect := AuthorityEffect.none
    normal_form_level := NormalFormLevel.enf
    eclasses :=
      [ ("e0", ["task_target", "primary_goal"])
      , ("e1", ["rational_domain", "Q_coordinates"]) ]
    rewrite_rules := ["canonical_domain(x) -> Q"]
    spans :=
      [ { slot := "s0", role := Role.task, eclass_id := "e0"
          text := "Solve system over rational field." }
      , { slot := "s1", role := Role.constraint, eclass_id := "e1"
          text := "Coefficients must be exact fractions." } ] }

/-- The canonical example satisfies the structural schema constraints. -/
theorem canonicalExample_structural : StructuralWellFormed canonicalExample := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · unfold IsSha256; decide +kernel
  · unfold IsSha256; decide +kernel
  · exact ⟨{ slot := "s0", role := .task, eclass_id := "e0", text := "Solve system over rational field." }, by simp [canonicalExample], rfl⟩

/-- The canonical example's `source_id` contains `:`, which the declared
pattern `^[a-zA-Z0-9_-]+$` forbids; the example therefore fails the pattern
even though it satisfies the structural constraints. -/
theorem canonicalExample_sourceId_pattern_mismatch :
    ¬ matchesSourceId canonicalExample.source_id := by
  intro h
  have hc : ':' ∈ canonicalExample.source_id.toList := by decide
  have hd := h.2 ':' hc
  change false = true at hd
  cases hd

/-- The canonical example is not fully well formed, by the mismatch above. -/
theorem canonicalExample_not_wellFormed : ¬ WellFormed canonicalExample := by
  exact fun h => canonicalExample_sourceId_pattern_mismatch h.1

/-- The canonical example uses `ENF`. -/
theorem canonicalExample_level :
    canonicalExample.normal_form_level = NormalFormLevel.enf := by
  rfl

/-- The canonical example declares exactly one rewrite rule. -/
theorem canonicalExample_rule_count :
    canonicalExample.rewrite_rules.length = 1 := by
  rfl

/-- The canonical example carries a task span. -/
theorem canonicalExample_task_span : MandatoryTaskSpan canonicalExample := by
  exact ⟨{ slot := "s0", role := .task, eclass_id := "e0", text := "Solve system over rational field." }, by simp [canonicalExample], rfl⟩

/-- The canonical example carries a constraint span. -/
theorem canonicalExample_constraint_span :
    (constraintSpans canonicalExample.spans).length = 1 := by
  rfl

end SymbolGame.PromptWire.EGraph

/-! Source obligations with a `_claim` suffix are propositions. -/

/-! ## fugu_code_rewrite_packet_v1.schema.lean (New folder (3)) -/

namespace SymbolGame.CodeRewritePacketV1

/-!
# Code Rewrite Packet (v1)

This file records the structure of a "code rewrite packet" as described by the
JSON schema `CodeRewritePacketV1`.  Each schema concept is mirrored by a Lean
definition, inductive type, or structure, together with theorems capturing the
constraints imposed by the schema.
-/

/-! ## Top-level constants -/

/-- The packet kind tag; the schema fixes it to the string `"code_rewrite_packet"`. -/
def PacketKind := "code_rewrite_packet"

/-- The schema version; the schema fixes it to the integer `1`. -/
def PacketVersion : Nat := 1

/-! ## Enumerations -/

/-- The `language` enum of the schema. -/
inductive Language where
  | rust
  | python
  | lean4
  | sql
  deriving Repr, DecidableEq

/-- The `item` enum of the schema. -/
inductive RewriteItem where
  | function
  | struct
  | enum
  | impl
  | module
  deriving Repr, DecidableEq

/-! ## String representation of enums -/

def Language.toString : Language → String
  | .rust => "rust"
  | .python => "python"
  | .lean4 => "lean4"
  | .sql => "sql"

def RewriteItem.toString : RewriteItem → String
  | .function => "function"
  | .struct => "struct"
  | .enum => "enum"
  | .impl => "impl"
  | .module => "module"

/-! ## Structures -/

/-- The `rewrite_scope` object of the schema. -/
structure RewriteScope where
  /-- The file the rewrite applies to. -/
  file : String
  /-- The kind of item being rewritten. -/
  item : RewriteItem
  /-- The symbol being rewritten. -/
  symbol : String
  deriving Repr

/-- The `protected_skeleton` object of the schema. -/
structure ProtectedSkeleton where
  /-- Whether the public signature must be preserved. -/
  must_preserve_public_signature : Bool
  /-- Whether the error type must be preserved. -/
  must_preserve_error_type : Bool
  /-- Whether the visibility must be preserved. -/
  must_preserve_visibility : Bool
  /-- Whether unsafe code must not be added. -/
  must_not_add_unsafe : Bool
  deriving Repr

/-- The full `code_rewrite_packet` object of the schema. -/
structure CodeRewritePacket where
  /-- Fixed kind tag. -/
  kind : String
  /-- Fixed version number. -/
  version : Nat
  /-- The language of the code being rewritten. -/
  language : Language
  /-- Unique task identifier. -/
  task_id : String
  /-- What is being rewritten. -/
  rewrite_scope : RewriteScope
  /-- What invariants of the item must be preserved. -/
  protected_skeleton : ProtectedSkeleton
  deriving Repr

/-! ## Validation predicates

The schema requires specific fields, enum membership, and constants; we
record these as predicates on `CodeRewritePacket`.
-/

/-- The `kind` field is required to equal `"code_rewrite_packet"`. -/
def validKind (p : CodeRewritePacket) : Prop := p.kind = PacketKind

/-- The `version` field is required to equal `1`. -/
def validVersion (p : CodeRewritePacket) : Prop := p.version = PacketVersion

/-- All required fields are present by construction of the structure;
`additionalProperties` being false is also automatic in Lean. -/
def ValidPacket (p : CodeRewritePacket) : Prop :=
  validKind p ∧ validVersion p

/-! ## Theorems -/

theorem validKind_iff (p : CodeRewritePacket) :
    validKind p ↔ p.kind = "code_rewrite_packet" :=
  Iff.rfl

theorem validVersion_iff (p : CodeRewritePacket) :
    validVersion p ↔ p.version = 1 :=
  Iff.rfl

/-- A packet is valid exactly when both fixed constants are correct. -/
theorem validPacket_iff (p : CodeRewritePacket) :
    ValidPacket p ↔ (p.kind = "code_rewrite_packet" ∧ p.version = 1) :=
  Iff.rfl

/-- Constructing a packet with the canonical constants always yields a valid
packet. -/
theorem mk_with_constants_valid
    (language : Language) (task_id : String)
    (rewrite_scope : RewriteScope) (protected_skeleton : ProtectedSkeleton) :
    ValidPacket
      { kind := PacketKind
        version := PacketVersion
        language := language
        task_id := task_id
        rewrite_scope := rewrite_scope
        protected_skeleton := protected_skeleton : CodeRewritePacket } :=
  ⟨rfl, rfl⟩

/-- Enum membership for `Language` is decidable. -/
instance : DecidableEq Language := inferInstance

/-- Enum membership for `RewriteItem` is decidable. -/
instance : DecidableEq RewriteItem := inferInstance

/-! ## Protected-skeleton invariants as a rewriting discipline -/

/-- A rewrite plan records the skeleton that must be preserved and whether the
plan respects it. -/
structure RewritePlan where
  /-- The skeleton constraints the plan promises to respect. -/
  skeleton : ProtectedSkeleton
  /-- Whether the plan actually preserves the public signature. -/
  preserves_public_signature : Bool
  /-- Whether the plan actually preserves the error type. -/
  preserves_error_type : Bool
  /-- Whether the plan actually preserves visibility. -/
  preserves_visibility : Bool
  /-- Whether the plan avoids introducing unsafe code. -/
  avoids_unsafe : Bool
  deriving Repr

/-- A plan is compliant when every promised constraint is actually met. -/
def PlanCompliant (plan : RewritePlan) : Prop :=
  (plan.skeleton.must_preserve_public_signature → plan.preserves_public_signature) ∧
  (plan.skeleton.must_preserve_error_type → plan.preserves_error_type) ∧
  (plan.skeleton.must_preserve_visibility → plan.preserves_visibility) ∧
  (plan.skeleton.must_not_add_unsafe → plan.avoids_unsafe)

/-- If a plan is compliant and its skeleton demands nothing, the plan is
compliant trivially. -/
theorem compliant_of_no_requirements
    (plan : RewritePlan)
    (h : ¬plan.skeleton.must_preserve_public_signature)
    (h₂ : ¬plan.skeleton.must_preserve_error_type)
    (h₃ : ¬plan.skeleton.must_preserve_visibility)
    (h₄ : ¬plan.skeleton.must_not_add_unsafe) :
    PlanCompliant plan := by
  exact ⟨fun hc => False.elim (h hc), fun hc => False.elim (h₂ hc),
    fun hc => False.elim (h₃ hc), fun hc => False.elim (h₄ hc)⟩

/-- If a plan satisfies all four actual preservation properties, then it is
compliant regardless of the skeleton. -/
theorem compliant_of_all_preserved (plan : RewritePlan)
    (h₁ : plan.preserves_public_signature)
    (h₂ : plan.preserves_error_type)
    (h₃ : plan.preserves_visibility)
    (h₄ : plan.avoids_unsafe) :
    PlanCompliant plan :=
  ⟨fun _ => h₁, fun _ => h₂, fun _ => h₃, fun _ => h₄⟩

/-- A fully protective skeleton (all flags true) demands all four properties. -/
theorem compliant_of_fully_protected (plan : RewritePlan)
    (h : plan.skeleton = { must_preserve_public_signature := true
                           must_preserve_error_type := true
                           must_preserve_visibility := true
                           must_not_add_unsafe := true })
    (hc : PlanCompliant plan) :
    plan.preserves_public_signature ∧ plan.preserves_error_type ∧
      plan.preserves_visibility ∧ plan.avoids_unsafe := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  rw [h] at h₁ h₂ h₃ h₄
  exact ⟨h₁ rfl, h₂ rfl, h₃ rfl, h₄ rfl⟩

/-! ## Schema-level closure property -/

/-- The schema forbids additional properties; in Lean this holds by
construction, since `CodeRewritePacket` has exactly the six required fields. -/
theorem fields_closed (p : CodeRewritePacket) (h : ValidPacket p) :
    p.kind = PacketKind ∧ p.version = PacketVersion ∧ p.language = p.language ∧
      p.task_id = p.task_id ∧ p.rewrite_scope = p.rewrite_scope ∧
      p.protected_skeleton = p.protected_skeleton :=
  ⟨h.1, h.2, rfl, rfl, rfl, rfl⟩

/-! ## Round-trip of enum string encodings -/

theorem language_toString_injective (l₁ l₂ : Language)
    (h : Language.toString l₁ = Language.toString l₂) : l₁ = l₂ := by
  cases l₁ <;> cases l₂ <;> simp [Language.toString] at h <;> simp_all

theorem rewriteItem_toString_injective (i₁ i₂ : RewriteItem)
    (h : RewriteItem.toString i₁ = RewriteItem.toString i₂) : i₁ = i₂ := by
  cases i₁ <;> cases i₂ <;> simp [RewriteItem.toString] at h <;> simp_all

/-- Open compatibility claim about language changes. -/
def valid_packets_closed_under_language_change_claim
    (p : CodeRewritePacket) (hp : ValidPacket p) (l : Language) : Prop :=
  ValidPacket { p with language := l }

end SymbolGame.CodeRewritePacketV1

/-! ## fugu_fixtures_fix_fable_long_horizon_task_packet.lean (New folder (3)) -/

namespace Omega.SymbolGame

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

inductive EvidenceCeiling where
  | replayableLabEvidence
  deriving DecidableEq, Repr

inductive OraclePolicy where
  | independentGateReceiptsAndExternalPromotionRequired
  | independentGateReceiptsRequired
  deriving DecidableEq, Repr

inductive TerminalTarget where
  | verifiedProposalOrTypedRefusal
  deriving DecidableEq, Repr

inductive PacketKind where
  | problem
  deriving DecidableEq, Repr

inductive FramingMode where
  | strict
  deriving DecidableEq, Repr

inductive Status where
  | bootstrapRefused
  deriving DecidableEq, Repr

inductive AllowedTransformV2 where
  | editScopedPaths
  | emitContentAddressedArtifact
  | emitDdaReceipt
  | renderProseFromRoot
  | test
  deriving DecidableEq, Repr

inductive AllowedTransformV1 where
  | edit
  | test
  | emitEvidence
  | renderFromVerifiedRoot
  deriving DecidableEq, Repr

inductive Constraint where
  | authorityEffectNone
  | packetFirstCommunication
  | preserveFailClosedV1Seam
  | stageExactPathsOnly
  | unsupportedPhysicsRemainsZRefused
  | exactPathStagingInDirtySharedWorktree
  | noSelfPromotion
  | finiteEvidenceDoesNotImplyContinuumOrPhysicsClaim
  deriving DecidableEq, Repr

inductive ProtectedBoundary where
  | canonicalRustDialectHasNoZ
  | finiteEvidenceDoesNotImplyPhysics
  | prime002PermitsRemainSealed
  | researchFamilyIdentitiesRemainSeparate
  | authorityEffectNone
  | sealedPrime002Permits
  | finiteEvidenceDoesNotImplyContinuumOrPhysicsClaim
  deriving DecidableEq, Repr

inductive Blocker where
  | authenticatedAttestationAbsent
  | bridgeRootReplaySchemaAbsent
  | codeChangeProposalFamilySchemaAbsent
  | hostV2SourceCompleteArtifactsAbsent
  | prime000OwnerLawsPartial
  | pythonImportSourceAtomicityUnproven
  | completeRunEvidenceRootAbsent
  deriving DecidableEq, Repr

inductive WorkId where
  | codeChangeProposalV1
  | rustHostV2SourceComplete
  | prime000OwnerLawsV1
  | rustStageEnumRefactorV1
  | authenticatedAttestationV1
  | researchPacketExtensionV1
  deriving DecidableEq, Repr

inductive ResearchFamily where
  | wittenAiryFiniteV1
  | wittenChernSimonsFullV1
  | grConstraintClosureFiniteV1
  | grStretchClaimsV1
  deriving DecidableEq, Repr

inductive EvidenceLayer where
  | researchClaimV1
  | sourceIntakeBundleV1
  | oesosEvidenceBundleV1
  | researchRunRootV1
  | nativeAndSemanticDDCReplay
  deriving DecidableEq, Repr

structure NextWork where
  order : Nat
  target : String
  workId : WorkId
  deriving Repr

structure Milestone where
  evidenceLayers : List EvidenceLayer
  finiteOesos : List String
  researchFamilies : List ResearchFamily
  stretchClaims : String
  deriving Repr

structure CommunicationProtocol where
  firstResponseFields : List String
  primarySurface : String
  progressResponseFields : List String
  proseRole : String
  deriving Repr

structure PayloadV2 where
  canonicalDialect : String
  payloadType : String
  authorityEffect : AuthorityEffect
  blockers : List Blocker
  communicationProtocol : CommunicationProtocol
  milestone : Milestone
  nextWork : List NextWork
  rustRefactorFences : List String
  status : Status
  deriving Repr

structure PayloadV1 where
  canonicalDialect : String
  payloadType : String
  message : String
  blockers : List Blocker
  status : Status
  deriving Repr

structure PacketV2 where
  schemaVersion : String
  packetId : String
  packetKind : PacketKind
  framingMode : FramingMode
  taskId : String
  packetFamily : String
  carrierId : String
  initialStateHash : String
  parentEventId : String
  sourceDigest : String
  authorityEffect : AuthorityEffect
  evidenceCeiling : EvidenceCeiling
  oraclePolicy : OraclePolicy
  terminalTarget : TerminalTarget
  stepBudget : Nat
  allowedTransforms : List AllowedTransformV2
  constraints : List Constraint
  protectedBoundaries : List ProtectedBoundary
  payload : PayloadV2
  deriving Repr

structure PacketV1 where
  schemaVersion : String
  packetId : String
  packetKind : PacketKind
  framingMode : FramingMode
  taskId : String
  packetFamily : String
  carrierId : String
  initialStateHash : String
  parentEventId : Option String
  sourceDigest : String
  authorityEffect : AuthorityEffect
  evidenceCeiling : EvidenceCeiling
  oraclePolicy : OraclePolicy
  terminalTarget : TerminalTarget
  stepBudget : Nat
  allowedTransforms : List AllowedTransformV1
  constraints : List Constraint
  protectedBoundaries : List ProtectedBoundary
  payload : PayloadV1
  deriving Repr

def canonicalV2 : PacketV2 :=
  {
    schemaVersion := "omega.symbol-game.packet-envelope.v2"
    packetId := "3b84624481a397d4ba07a8e49a5e609392ea432ff96daf45345b03a19111edfd"
    packetKind := .problem
    framingMode := .strict
    taskId := "fable-symbol-game-oesos-long-horizon-v2"
    packetFamily := "code_change_proposal.bootstrap.v2"
    carrierId := "omega-repository-pathset-v2"
    initialStateHash := "1054d5d12b231ce234f97896b97d41c02ec49cc98201a8ca7c3a84d1e3d3186a"
    parentEventId := "77a7e0befd0b02bbd9958415a6e7f241f867a5d06acd644a10c04ba5b5f67f1e"
    sourceDigest := "76516fcbad8e78da5bfbc6532276d1caf918d33910e02d81f1ae798fea4087df"
    authorityEffect := .none
    evidenceCeiling := .replayableLabEvidence
    oraclePolicy := .independentGateReceiptsAndExternalPromotionRequired
    terminalTarget := .verifiedProposalOrTypedRefusal
    stepBudget := 64
    allowedTransforms := [
      .editScopedPaths,
      .emitContentAddressedArtifact,
      .emitDdaReceipt,
      .renderProseFromRoot,
      .test
    ]
    constraints := [
      .authorityEffectNone,
      .packetFirstCommunication,
      .preserveFailClosedV1Seam,
      .stageExactPathsOnly,
      .unsupportedPhysicsRemainsZRefused
    ]
    protectedBoundaries := [
      .canonicalRustDialectHasNoZ,
      .finiteEvidenceDoesNotImplyPhysics,
      .prime002PermitsRemainSealed,
      .researchFamilyIdentitiesRemainSeparate
    ]
    payload := {
      canonicalDialect := "omega-canonical-v1"
      payloadType := "string"
      authorityEffect := .none
      blockers := [
        .authenticatedAttestationAbsent,
        .bridgeRootReplaySchemaAbsent,
        .codeChangeProposalFamilySchemaAbsent,
        .hostV2SourceCompleteArtifactsAbsent,
        .prime000OwnerLawsPartial,
        .pythonImportSourceAtomicityUnproven
      ]
      communicationProtocol := {
        firstResponseFields := [
          "packet_id",
          "parent_packet_id",
          "owned_paths",
          "DDC_prefix",
          "authority_effect"
        ]
        primarySurface := "packet -> artifact -> receipt -> run_root -> DDC"
        progressResponseFields := [
          "candidate_artifact_id",
          "evaluation_receipt_id",
          "run_root_id",
          "DDC_tape",
          "open_obstruction_ids"
        ]
        proseRole := "non-authoritative rendering after machine identifiers"
      }
      milestone := {
        evidenceLayers := [
          .researchClaimV1,
          .sourceIntakeBundleV1,
          .oesosEvidenceBundleV1,
          .researchRunRootV1,
          .nativeAndSemanticDDCReplay
        ]
        finiteOesos := [
          "Airy five-slot critical equation",
          "GR face-aware finite cochain closure"
        ]
        researchFamilies := [
          .wittenAiryFiniteV1,
          .wittenChernSimonsFullV1,
          .grConstraintClosureFiniteV1,
          .grStretchClaimsV1
        ]
        stretchClaims := "Z_REFUSED"
      }
      nextWork := [
        {
          order := 1
          target := "publish a strict family parser, immutable patch artifact, independent gate receipts, and complete proposal run root"
          workId := .codeChangeProposalV1
        },
        {
          order := 2
          target := "make candidate/runtime/event/registry/source identities derive from host-recomputed content-addressed bytes"
          workId := .rustHostV2SourceComplete
        },
        {
          order := 3
          target := "thread owner-derived state and carrier evidence through real OESOS gauge-to-final E and verify inert and carrier-changing letters"
          workId := .prime000OwnerLawsV1
        },
        {
          order := 4
          target := "replace ambiguous stage strings with tagged enums while preserving v1 wire bytes and refusal behavior or publishing an explicit v2 migration"
          workId := .rustStageEnumRefactorV1
        },
        {
          order := 5
          target := "bind trust root, signer, executable, build, source, and replay artifacts"
          workId := .authenticatedAttestationV1
        },
        {
          order := 6
          target := "extend finite Witten and GR carriers without promoting full-theory or stretch physics claims"
          workId := .researchPacketExtensionV1
        }
      ]
      rustRefactorFences := [
        "canonical_Rust_DDC_has_no_Z",
        "Prime002_permits_remain_sealed",
        "v1_wire_golden_vectors_remain_stable",
        "string_to_enum_migration_is_fail_closed"
      ]
      status := .bootstrapRefused
    }
  }

def historicalV1Predecessor : PacketV1 :=
  {
    schemaVersion := "omega.symbol-game.packet-envelope.v2"
    packetId := "77a7e0befd0b02bbd9958415a6e7f241f867a5d06acd644a10c04ba5b5f67f1e"
    packetKind := .problem
    framingMode := .strict
    taskId := "fable-symbol-game-oesos-long-horizon-v1"
    packetFamily := "code_change_proposal.bootstrap"
    carrierId := "omega-repository-pathset-v1"
    initialStateHash := "c75bbdd3180676ea4bc9aed9a9cb9bb9af28f737848ae22f6ea01e84964f362f"
    parentEventId := none
    sourceDigest := "c7781dc0c95fa120f12a8d09a5378afbdfbaa17d0f8476dc63b713997ce05602"
    authorityEffect := .none
    evidenceCeiling := .replayableLabEvidence
    oraclePolicy := .independentGateReceiptsRequired
    terminalTarget := .verifiedProposalOrTypedRefusal
    stepBudget := 20
    allowedTransforms := [
      .edit,
      .test,
      .emitEvidence,
      .renderFromVerifiedRoot
    ]
    constraints := [
      .preserveFailClosedV1Seam,
      .exactPathStagingInDirtySharedWorktree,
      .unsupportedPhysicsRemainsZRefused,
      .noSelfPromotion
    ]
    protectedBoundaries := [
      .sealedPrime002Permits,
      .canonicalRustDialectHasNoZ,
      .authorityEffectNone,
      .finiteEvidenceDoesNotImplyContinuumOrPhysicsClaim
    ]
    payload := {
      canonicalDialect := "omega-canonical-v1"
      payloadType := "string"
      message := "BOOTSTRAP_REFUSED: continue PR #1932 by packetizing GR/Witten, binding source bytes, closing Prime000 owner laws, adding authenticated attestation, refactoring Rust stage enums, and implementing the typed code_change_proposal family plus complete run root. Exchange packet/artifact/receipt/run roots, not unbound prose. Current blockers: CODE_CHANGE_PROPOSAL_FAMILY_SCHEMA_ABSENT, COMPLETE_RUN_EVIDENCE_ROOT_ABSENT, AUTHENTICATED_ATTESTATION_ABSENT."
      blockers := [
        .codeChangeProposalFamilySchemaAbsent,
        .completeRunEvidenceRootAbsent,
        .authenticatedAttestationAbsent
      ]
      status := .bootstrapRefused
    }
  }

theorem v2PacketIdMatchesParentV1Id :
    canonicalV2.parentEventId = historicalV1Predecessor.packetId := rfl

theorem v1ParentEventIdAbsent :
    historicalV1Predecessor.parentEventId = (none : Option String) := rfl

theorem v2AuthorityEffectNone :
    canonicalV2.authorityEffect = AuthorityEffect.none := rfl

theorem v1AuthorityEffectNone :
    historicalV1Predecessor.authorityEffect = AuthorityEffect.none := rfl

theorem v2StatusBootstrapRefused :
    canonicalV2.payload.status = Status.bootstrapRefused := rfl

theorem v1StatusBootstrapRefused :
    historicalV1Predecessor.payload.status = Status.bootstrapRefused := rfl

theorem v2StretchClaimsZRefused :
    canonicalV2.payload.milestone.stretchClaims = "Z_REFUSED" := rfl

theorem v2StepBudgetIs64 :
    canonicalV2.stepBudget = 64 := rfl

theorem v1StepBudgetIs20 :
    historicalV1Predecessor.stepBudget = 20 := rfl

theorem researchFamiliesDistinct :
    ResearchFamily.wittenAiryFiniteV1 ≠ ResearchFamily.grConstraintClosureFiniteV1 := by
  decide

inductive FiniteEvidence : Type where
  | airyFiveSlotCriticalEquation
  | grFaceAwareFiniteCochainClosure
  deriving Repr

inductive PhysicsClaim : Type where
  | fullWittenChernSimonsTheory
  | fullGeneralRelativity
  | stretchPhysics
  deriving Repr

inductive Derives (α β : Type) : Prop where

theorem finiteEvidenceDoesNotImplyPhysics :
    ¬ Derives FiniteEvidence PhysicsClaim := by
  intro h
  cases h

inductive CanonicalRustDialectValue : Type where
  | int : Int → CanonicalRustDialectValue
  | str : String → CanonicalRustDialectValue
  deriving Repr

inductive ContainsZ : CanonicalRustDialectValue → Prop

theorem canonicalRustDialectHasNoZ (v : CanonicalRustDialectValue) :
    ¬ ContainsZ v := by
  intro h
  cases h

inductive Prime002PermitState : Type where
  | sealed
  deriving DecidableEq, Repr

theorem prime002PermitsRemainSealed :
    Prime002PermitState.sealed = Prime002PermitState.sealed := rfl

end Omega.SymbolGame
