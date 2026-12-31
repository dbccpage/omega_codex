import Std
/-!
# Rewriting — consolidated PFP / SymbolGame rewriting techniques (ANA-053)

Consolidation header (added at consolidation; the body below is the
byte-identical body of `lean/GrammarRewriting.lean` at base
`dcf97bc1703a846237c51de9a7107deaf392af33`, blob
`346757c6c9285f0baf6606878b46fc84b82d02fb`, transferred as the single
owner of the ANA-053 Lean rewriting techniques; `GrammarRewriting.lean`
is retired through the deletion ledger in `DELETION_LEDGER.md`).

Technique catalogue (specification: `lean/rewriting/README.md` and
`lean/rewriting/rewriting_strategies_pfp_wire.md`; typed contracts:
`lean/rewriting/rewriting_types.yaml`):

* Wire inscription and flat-packet refusal (`Letter`, `Input`, `payload`,
  `inscription`, `flat`); observational sameness and replay necessity
  (`Same`, `quiescent`, `forcedLift`, `replayNecessary`).
* Semi-Thue packet rewriting (`Word`, `Packet`, `SemiThue`, `AtRule`).
* Boundary wire `mss-boundary-v1`: dialects, roles, byte spans, codebook
  entries, lossless decode, wire rendering (`Dialect`, `Role`, `Span`,
  `Entry`, `book`, `decode`, `texts`, `lossless`, `wire`).
* Boundary codec and repair (`Boundary`, `Codec`, `noCollision`,
  `normalizeDigits`, `leadingZero`, `boundaryRepair`).
* Polygraph paths and confluence (`Path`, `Path.append`, `Join`, `newman`).
* Section retraction / S(n) descent (`Section`, `cancel`, `descend`,
  `composite`, `rewrite09`, `outside`; TypedDescent: `section_injective`,
  `nonDescent_iff`).
* Prompt expansion and gate receipts (`Prompt`, `expand`, `Tree`,
  `cardinality`, `Gate`, `Signals`, `fires`, `Clear`, `missingRefuses`,
  `Receipt`, `Refusal`, `sealResult`, `pass`).
* Genesis / pre-genesis grammar recognition (`SymbolGame.Grammar`:
  `Expr`, `production`, `Matches`, `strip`, `suffixes`, `recognizes`,
  `strip_sound`, `suffixes_sound`, `Case`, `cases`, `mismatches`).
* Future-sensitive rewrite contracts (`partialStep`, `observe`, `Future`,
  `future_stable`, `future_of_stable`, `refusal_separates`,
  `path_preserves_future`).
* Genesis wire rewriting strategies G1–G10 (GenesisWire section:
  `GenesisState`, `GenesisItem`, `GenesisEvent`, `GenesisError`,
  `isDiagonal`, `applyItem`, `applyDelta`, `stepEvent`, `sealGenesis`
  and its seven audited theorems, plus two `#guard` executable checks).

AuthorityEffect: None.
-/

namespace PFP.Rewriting

-- PG1–8. Empty input, a bare glyph, one inscription and a host list differ.
inductive Letter where | a | b
inductive Input where
  | empty | bare (c : Letter) | inscription (payload : List Letter)
  | regime (entries : List (List Letter))

def payload : List Char → Option (List Letter)
  | ['>'] => some []
  | 'a' :: cs => (payload cs).map (.a :: ·)
  | 'b' :: cs => (payload cs).map (.b :: ·)
  | _ => none

def inscription : List Char → Option Input
  | '<' :: cs => (payload cs).map .inscription
  | _ => none

theorem flat (cs : List Char) : inscription ('<' :: '<' :: cs) = none := rfl

def Internal (_ _ : Input) : Prop := False

variable {A B C : Type} {x y z : A}

def Same (tests : List (A → B)) (a b : A) := ∀ f ∈ tests, f a = f b

theorem quiescent : Same ([] : List (A → B)) x y := by simp [Same]

theorem forcedLift (f : A → B) (fs : List (A → B)) (h : f x ≠ f y) :
    ¬ Same (f :: fs) x y := fun e => h (e f (by simp))

theorem replayNecessary (view : A → B) (task : A → C)
    (e : view x = view y) (h : task x ≠ task y) :
    ¬ ∃ replay : B → C, ∀ a, replay (view a) = task a := by
  rintro ⟨r, hr⟩
  exact h ((hr x).symm.trans ((congrArg r e).trans (hr y)))

-- MSS-N. Strict atoms are nonempty. Applications have at least one child.
abbrev Word := List (Fin 36)
inductive Packet where
  | void | atom (head : Fin 36) (tail : Word)
  | app (first : Packet) (rest : List Packet)

def SemiThue (lhs rhs a b : Word) :=
  ∃ l r, a = l ++ lhs ++ r ∧ b = l ++ rhs ++ r

inductive AtRule (rule : Packet → Packet → Prop) :
    List Nat → Packet → Packet → Prop where
  | root : rule a b → AtRule rule [] a b
  | first : AtRule rule p a b → AtRule rule (0 :: p) (.app a xs) (.app b xs)
  | later {l : List Packet} : AtRule rule p a b →
      AtRule rule ((l.length + 1) :: p)
        (.app c (l ++ a :: r)) (.app c (l ++ b :: r))

-- R1–8. Bind the dialect and carrier outside strict syntax.
inductive Dialect where | strict | headWord | directive
inductive Role where | task | constraint | context | output | unresolved
structure Span where
  role : Role
  text : String
  occupied : text ≠ ""

structure Entry where
  index : Nat
  start : Nat
  span : Span

def book (i offset : Nat) : List Span → List Entry
  | [] => []
  | s :: ss => ⟨i, offset, s⟩ :: book (i+1) (offset+s.text.utf8ByteSize) ss

def decode (es : List Entry) := String.join (es.map fun e => e.span.text)

theorem texts (ss : List Span) (i off : Nat) :
    (book i off ss).map (fun e => e.span.text) = ss.map Span.text := by
  induction ss generalizing i off with
  | nil => rfl
  | cons s ss ih => simp [book, ih]

theorem lossless (ss : List Span) (i off : Nat) :
    decode (book i off ss) = String.join (ss.map Span.text) :=
  congrArg String.join (texts ss i off)

def wire (tag : Role → Fin 26) (es : List Entry) : String :=
  "<<p><v1>" ++ String.join (es.map fun e =>
    "<<" ++ String.singleton (Char.ofNat (97 + (tag e.span.role).val)) ++
    "><s" ++ toString e.index ++ ">>") ++ ">"

structure Boundary (hash : String → String) (source : String) where
  first : Span
  rest : List Span
  digest : String
  bound : digest = hash source
  exactText : decode (book 0 0 (first :: rest)) = source

structure Codec (α : Type) where
  encode : α → Packet
  parse : Packet → Option α
  roundtrip : ∀ a, parse (encode a) = some a

theorem noCollision (c : Codec A) (e : c.encode x = c.encode y) : x = y :=
  Option.some.inj ((c.roundtrip x).symm.trans ((congrArg c.parse e).trans (c.roundtrip y)))

def normalizeDigits (ds : List (Fin 10)) :=
  ds.foldl (fun n d => 10 * n + d.val) 0

theorem leadingZero (ds : List (Fin 10)) :
    normalizeDigits (0 :: ds) = normalizeDigits ds := rfl

-- R9–12. Boundary reduction, decreasing steps and critical joins.
theorem boundaryRepair (face : A → B) (boundary : B → C)
    (sub : B → B → B) (zero : C)
    (cancel : ∀ b f, boundary f = zero → boundary (sub b f) = boundary b)
    (square : ∀ a, boundary (face a) = zero) (b : B) :
    boundary (sub b (face x)) = boundary b := cancel b _ (square x)

inductive Path (R : A → A → Prop) : A → A → Prop where
  | refl : Path R a a
  | step : R a b → Path R b c → Path R a c

variable {R : A → A → Prop}

theorem Path.append (p : Path R x y) (q : Path R y z) : Path R x z := by
  induction p with
  | refl => exact q
  | step h _ ih => exact .step h (ih q)

def Join (r : A → A → Prop) (a b : A) := ∃ c, Path r a c ∧ Path r b c

theorem newman (w : A → Nat) (drop : ∀ a b, R a b → w b < w a)
    (localJoin : ∀ a b c, R a b → R a c → Join R b c)
    (a b c : A) (p : Path R a b) (q : Path R a c) : Join R b c := by
  cases p with
  | refl => exact ⟨_, q, .refl⟩
  | @step _ u _ hu pu =>
    cases q with
    | refl => exact ⟨_, .refl, .step hu pu⟩
    | @step _ v _ hv pv =>
      obtain ⟨d, ud, vd⟩ := localJoin _ _ _ hu hv
      obtain ⟨e, be, de⟩ := newman w drop localJoin u _ _ pu ud
      obtain ⟨f, cf, ef⟩ := newman w drop localJoin v _ _ pv (vd.append de)
      exact ⟨f, be.append ef, cf⟩
termination_by w a
decreasing_by all_goals apply drop <;> assumption

-- S(n). Only typed sections cancel. None represents NON_DESCENT.
structure Section (α β : Type) where
  up : α → β
  down : β → Option α
  image : ∀ a b, down b = some a ↔ up a = b

theorem cancel (s : Section A B) : s.down (s.up x) = some x :=
  (s.image _ _).mpr rfl

def descend (s : Section A B) (t : Section B C) (c : C) :=
  (t.down c).bind s.down

theorem composite (s : Section A B) (t : Section B C) :
    descend s t (t.up (s.up x)) = some x := by simp [descend, cancel]

def rewrite09 [Add A] (s : Section (A × A) B) (licensed : Bool) (b : B) :=
  if licensed then (s.down b).map (fun p => p.1 + p.2) else none

theorem outside (s : Section A B) (b : B) (h : ∀ a, s.up a ≠ b) :
    s.down b = none := by
  cases e : s.down b with
  | none => rfl
  | some a => exact False.elim (h a ((s.image a b).mp e))

-- PFP. Every child inherits the generation and extends its address.
structure Prompt where
  generation : Nat
  address : List String
  body : Packet

def expand (p : Prompt) (id : String) (template : Packet → Packet) : Prompt :=
  { p with address := p.address ++ [id], body := template p.body }

inductive Tree where
  | node (p : Prompt) (children : List Tree)

def cardinality : Tree → Nat
  | .node _ cs => 1 + (cs.map cardinality).sum

inductive Gate where
  | hella | koroviev | begemot | azazello | abadonna | margarita | master
  | bezdomny | bengalsky | annushka | stravinsky | pilate | woland
  deriving DecidableEq

structure Signals where
  antiOp : Bool
  armed : Bool
  matchFound : Bool
  danger : Bool

def fires (s : Signals) := s.antiOp || (s.armed && s.matchFound && s.danger)

def Clear (log : Fin 8 → Gate → Option Signals) :=
  ∀ i g, g ≠ .stravinsky → ∃ s, log i g = some s ∧ fires s = false

theorem missingRefuses {log : Fin 8 → Gate → Option Signals} (i : Fin 8)
    (g : Gate) (req : g ≠ .stravinsky) (h : log i g = none) : ¬ Clear log := by
  intro ok
  obtain ⟨_, e, _⟩ := ok i g req
  simp [h] at e

structure Receipt (r : Packet → Packet → Prop) (p q : Prompt) where
  log : Fin 8 → Gate → Option Signals
  lineage : p.generation = q.generation
  trace : Path r p.body q.body
  checked : Clear log

inductive Refusal where
  | noCarrier | ambiguous | unresolved | nonDescent | gateFailure

def sealResult (s : Section A B) (candidate : B) (log : Fin 8 → Gate → Option Signals)
    [Decidable (Clear log)] : Except Refusal A :=
  match s.down candidate with
  | none => .error .nonDescent
  | some a => if Clear log then .ok a else .error .gateFailure

theorem pass (s : Section A B) (log : Fin 8 → Gate → Option Signals)
    [Decidable (Clear log)] (ok : Clear log) :
    sealResult s (s.up x) log = .ok x := by simp [sealResult, cancel, ok]

end PFP.Rewriting

/-! The grammar and its observation boundary.
All productions are transcribed from rewriting/pfp.ebnf and rewriting/genesis.ebnf.
Every recognizer call has an explicit start. Literal spelling (including Unicode
sequences) is retained; parsing is not admission, denotation, or permission.
-/
namespace SymbolGame.Grammar

inductive Expr where
  | eps
  | lit (text : String)
  | ref (name : String)
  | seq (left right : Expr)
  | alt (left right : Expr)
  | many (body : Expr)
  deriving Repr

def production : String → Option Expr
  | "raw_glyphs" => some (.many (.alt (.alt (.ref "glyph") (.lit "<")) (.lit ">")))
  | "word" => some (.seq (.ref "glyph") (.many (.ref "glyph")))
  | "glyph_path" => some (.seq (.ref "glyph") (.many (.seq (.ref "direction") (.ref "glyph"))))
  | "label_path" => some (.seq (.ref "word") (.many (.seq (.ref "direction") (.ref "word"))))
  | "suffix_path" => some (.seq (.ref "suffix_vertex") (.many (.seq (.ref "direction") (.ref "suffix_vertex"))))
  | "suffix_vertex" => some (.seq (.ref "lower_latin") (.ref "digits"))
  | "direction" => some (.alt (.lit ">") (.lit "<"))
  | "path_list" => some (.seq (.ref "glyph_path") (.many (.seq (.lit ";") (.ref "glyph_path"))))
  | "suffix_list" => some (.seq (.ref "suffix_path") (.many (.seq (.lit ";") (.ref "suffix_path"))))
  | "scalar_path" => some (.seq (.ref "scalar_vertex") (.many (.seq (.ref "direction") (.ref "scalar_vertex"))))
  | "scalar_vertex" => some (.seq (.seq (.ref "lower_latin") (.lit ":")) (.ref "scalar"))
  | "vector_path" => some (.seq (.ref "vector_vertex") (.many (.seq (.ref "direction") (.ref "vector_vertex"))))
  | "vector_vertex" => some (.seq (.seq (.seq (.seq (.ref "lower_latin") (.lit "[")) (.ref "scalar")) (.many (.seq (.lit ",") (.ref "scalar")))) (.lit "]"))
  | "scalar" => some (.seq (.seq (.alt .eps (.alt (.lit "+") (.lit "-"))) (.ref "digits")) (.alt .eps (.alt (.seq (.lit ".") (.ref "digits")) (.seq (.lit "/") (.ref "digits")))))
  | "edge_weight_path" => some (.seq (.ref "lower_latin") (.many (.seq (.ref "weighted_link") (.ref "lower_latin"))))
  | "weighted_link" => some (.alt (.seq (.seq (.lit ">") (.ref "scalar")) (.lit ">")) (.seq (.seq (.lit "<") (.ref "scalar")) (.lit "<")))
  | "labelled_path" => some (.seq (.ref "lower_latin") (.many (.seq (.seq (.seq (.lit "-") (.ref "word")) (.lit ">")) (.ref "lower_latin"))))
  | "prefix_tree" => some (.alt (.ref "glyph") (.seq (.seq (.ref "direction") (.ref "prefix_tree")) (.ref "prefix_tree")))
  | "postfix_tree" => some (.seq (.ref "glyph") (.many (.seq (.ref "postfix_tree") (.ref "direction"))))
  | "sequence" => some (.seq (.ref "glyph") (.many (.seq (.lit ",") (.ref "glyph"))))
  | "nested_tree" => some (.alt (.ref "glyph") (.seq (.seq (.lit "(") (.alt .eps (.seq (.ref "nested_tree") (.many (.seq (.lit ",") (.ref "nested_tree")))))) (.lit ")")))
  | "head_term" => some (.seq (.ref "word") (.alt .eps (.seq (.seq (.lit "(") (.alt .eps (.seq (.ref "head_term") (.many (.seq (.lit ",") (.ref "head_term")))))) (.lit ")"))))
  | "incidence" => some (.seq (.ref "incidence_item") (.many (.seq (.lit ";") (.ref "incidence_item"))))
  | "incidence_item" => some (.seq (.seq (.ref "glyph_group") (.lit ">")) (.ref "glyph_group"))
  | "glyph_group" => some (.seq (.seq (.seq (.lit "[") (.ref "glyph")) (.many (.seq (.lit ",") (.ref "glyph")))) (.lit "]"))
  | "unicode_path" => some (.seq (.ref "unicode_glyph") (.many (.seq (.ref "unicode_direction") (.ref "unicode_glyph"))))
  | "arrow_path" => some (.seq (.ref "glyph") (.many (.seq (.ref "unicode_direction") (.ref "glyph"))))
  | "unicode_direction" => some (.alt (.lit "→") (.lit "←"))
  | "unicode_glyph" => some (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.lit "α") (.lit "β")) (.lit "γ")) (.lit "□")) (.lit "●")) (.lit "𓀀")) (.lit "𓂀")) (.lit "👩‍💻"))
  | "bitstream" => some (.seq (.ref "bit") (.many (.ref "bit")))
  | "bit" => some (.alt (.lit "0") (.lit "1"))
  | "octets" => some (.seq (.seq (.ref "hex_digit") (.ref "hex_digit")) (.many (.seq (.ref "hex_digit") (.ref "hex_digit"))))
  | "hex_digit" => some (.alt (.alt (.alt (.alt (.alt (.alt (.ref "digit") (.lit "a")) (.lit "b")) (.lit "c")) (.lit "d")) (.lit "e")) (.lit "f"))
  | "rewrite_rule" => some (.seq (.seq (.many (.ref "glyph")) (.lit "=>")) (.many (.ref "glyph")))
  | "digits" => some (.seq (.ref "digit") (.many (.ref "digit")))
  | "glyph" => some (.alt (.ref "lower_latin") (.ref "digit"))
  | "digit" => some (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.lit "0") (.lit "1")) (.lit "2")) (.lit "3")) (.lit "4")) (.lit "5")) (.lit "6")) (.lit "7")) (.lit "8")) (.lit "9"))
  | "lower_latin" => some (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.alt (.lit "a") (.lit "b")) (.lit "c")) (.lit "d")) (.lit "e")) (.lit "f")) (.lit "g")) (.lit "h")) (.lit "i")) (.lit "j")) (.lit "k")) (.lit "l")) (.lit "m")) (.lit "n")) (.lit "o")) (.lit "p")) (.lit "q")) (.lit "r")) (.lit "s")) (.lit "t")) (.lit "u")) (.lit "v")) (.lit "w")) (.lit "x")) (.lit "y")) (.lit "z"))
  | "pre_genesis_regime" => some (.seq (.seq (.lit "{") (.alt .eps (.seq (.ref "inscription") (.many (.seq (.lit ",") (.ref "inscription")))))) (.lit "}"))
  | "inscription" => some (.alt (.ref "ground_token") (.ref "occupied_token"))
  | "ground_token" => some (.lit "<>")
  | "occupied_token" => some (.seq (.seq (.lit "<") (.ref "payload")) (.lit ">"))
  | "payload" => some (.seq (.ref "payload_glyph") (.many (.ref "payload_glyph")))
  | "payload_glyph" => some (.alt (.lit "a") (.lit "b"))
  | "sn_presentation" => some (.alt (.alt (.alt (.alt (.alt (.ref "ground_token") (.ref "supplied_token")) (.ref "relation_token")) (.ref "section_lift")) (.ref "retraction_map")) (.ref "non_descent"))
  | "supplied_token" => some (.seq (.seq (.lit "<") (.ref "glyph")) (.lit ">"))
  | "relation_token" => some (.alt (.alt (.ref "retained_pair") (.ref "directed_cut")) (.ref "simplex_cut"))
  | "retained_pair" => some (.seq (.seq (.seq (.lit "<") (.ref "glyph")) (.ref "glyph")) (.lit ">"))
  | "directed_cut" => some (.seq (.seq (.seq (.seq (.lit "<") (.ref "glyph")) (.lit "->")) (.ref "glyph")) (.lit ">"))
  | "simplex_cut" => some (.seq (.seq (.seq (.seq (.lit "[") (.ref "glyph")) (.lit ",")) (.ref "glyph")) (.lit "]"))
  | "section_lift" => some (.seq (.seq (.seq (.seq (.lit "u_") (.ref "digits")) (.lit "<")) (.ref "inner_body")) (.lit ">"))
  | "retraction_map" => some (.seq (.seq (.seq (.seq (.lit "r_") (.ref "digits")) (.lit "<")) (.ref "inner_body")) (.lit ">"))
  | "non_descent" => some (.lit "NON_DESCENT")
  | "inner_body" => some (.alt (.alt (.seq (.seq (.ref "glyph") (.lit "->")) (.ref "glyph")) (.seq (.seq (.ref "glyph") (.lit ",")) (.ref "glyph"))) (.ref "glyphs"))
  | "glyphs" => some (.many (.ref "glyph"))
  | "wdp_statement" => some (.alt (.alt (.alt (.alt (.ref "difference_item") (.ref "transport_event")) (.ref "quotient_witness")) (.ref "balance_matrix")) (.ref "refusal"))
  | "difference_item" => some (.alt (.alt (.ref "distinct_cut") (.ref "simplex_pair")) (.ref "marked_quotient"))
  | "distinct_cut" => some (.seq (.seq (.seq (.seq (.lit "<") (.ref "glyph")) (.lit "!=")) (.ref "glyph")) (.lit ">"))
  | "simplex_pair" => some (.seq (.seq (.seq (.seq (.lit "<") (.ref "glyph")) (.lit ",")) (.ref "glyph")) (.lit ">"))
  | "marked_quotient" => some (.seq (.seq (.seq (.seq (.lit "quot<") (.ref "glyph")) (.lit "/")) (.ref "word")) (.lit ">"))
  | "transport_event" => some (.alt (.alt (.ref "d0_map") (.ref "d1_map")) (.ref "h_homotopy"))
  | "d0_map" => some (.seq (.seq (.lit "d0(") (.ref "glyph")) (.lit ")"))
  | "d1_map" => some (.seq (.seq (.seq (.seq (.lit "d1(") (.ref "glyph")) (.lit ",")) (.ref "glyph")) (.lit ")"))
  | "h_homotopy" => some (.seq (.seq (.seq (.seq (.lit "H(") (.ref "glyph")) (.lit ",")) (.ref "glyph")) (.lit ")"))
  | "quotient_witness" => some (.seq (.seq (.seq (.seq (.seq (.seq (.lit "witness<") (.lit "fiber:")) (.ref "word")) (.lit ",")) (.lit "status:")) (.ref "witness_status")) (.lit ">"))
  | "witness_status" => some (.alt (.alt (.alt (.lit "EXACT_REPAIR") (.lit "HOMOTOPIC_ZERO")) (.lit "CLOSED_CLASS")) (.lit "OPEN_OBSTRUCTION"))
  | "balance_matrix" => some (.seq (.seq (.seq (.seq (.seq (.seq (.lit "balance<") (.lit "sites:")) (.ref "digits")) (.lit ",")) (.lit "trace:")) (.ref "digits")) (.lit ">"))
  | "refusal" => some (.seq (.seq (.lit "refusal<") (.ref "refusal_code")) (.lit ">"))
  | "refusal_code" => some (.alt (.alt (.alt (.lit "ERR_FIBER_NON_CONSTANT") (.lit "ERR_MALFORMED_FILLER")) (.lit "ERR_CAPACITY_EXHAUSTED")) (.lit "ERR_DUAL_IMBALANCE"))
  | "genesis_statement" => some (.alt (.alt (.alt (.ref "genesis_event") (.ref "delta_candidate")) (.ref "regime_snapshot")) (.ref "token"))
  | "token" => some (.alt (.alt (.alt (.ref "ground_token") (.ref "supplied_token")) (.ref "pair_token")) (.ref "cut_token"))
  | "pair_token" => some (.seq (.seq (.seq (.lit "<") (.ref "glyph")) (.ref "glyph")) (.lit ">"))
  | "cut_token" => some (.seq (.seq (.seq (.seq (.lit "<") (.ref "glyph")) (.lit "->")) (.ref "glyph")) (.lit ">"))
  | "genesis_event" => some (.alt (.alt (.alt (.alt (.alt (.ref "supply_event") (.ref "admit_datum_event")) (.ref "admit_form_event")) (.ref "admit_inst_event")) (.ref "admit_rule_all_event")) (.ref "impose_event"))
  | "supply_event" => some (.seq (.seq (.lit "supply(") (.ref "token")) (.lit ")"))
  | "admit_datum_event" => some (.seq (.seq (.lit "admit_datum(") (.ref "token")) (.lit ")"))
  | "admit_form_event" => some (.seq (.seq (.lit "admit_form(") (.ref "digits")) (.lit ")"))
  | "admit_inst_event" => some (.seq (.seq (.seq (.seq (.seq (.seq (.lit "admit_inst(") (.ref "digits")) (.lit ",")) (.lit "[")) (.alt .eps (.seq (.ref "digits") (.many (.seq (.lit ",") (.ref "digits")))))) (.lit "]")) (.lit ")"))
  | "admit_rule_all_event" => some (.seq (.seq (.lit "admit_rule_all(") (.ref "digits")) (.lit ")"))
  | "impose_event" => some (.seq (.seq (.seq (.seq (.lit "impose(") (.ref "digits")) (.lit ",")) (.ref "digits")) (.lit ")"))
  | "delta_candidate" => some (.seq (.seq (.lit "delta<") (.alt .eps (.seq (.ref "candidate_item") (.many (.seq (.lit ";") (.ref "candidate_item")))))) (.lit ">"))
  | "candidate_item" => some (.alt (.alt (.alt (.ref "new_datum") (.ref "new_form")) (.ref "new_inst")) (.ref "new_rule_all"))
  | "new_datum" => some (.lit "NewDatum")
  | "new_form" => some (.seq (.seq (.lit "NewForm(") (.ref "digits")) (.lit ")"))
  | "new_inst" => some (.seq (.seq (.seq (.seq (.seq (.seq (.lit "NewInst(") (.ref "digits")) (.lit ",")) (.lit "[")) (.alt .eps (.seq (.ref "digits") (.many (.seq (.lit ",") (.ref "digits")))))) (.lit "]")) (.lit ")"))
  | "new_rule_all" => some (.seq (.seq (.lit "NewRuleAll(") (.ref "digits")) (.lit ")"))
  | "regime_snapshot" => some (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.lit "regime<") (.lit "data:")) (.ref "digits")) (.lit ",")) (.lit "forms:")) (.ref "digits")) (.lit ",")) (.lit "insts:")) (.ref "digits")) (.seq (.seq (.seq (.lit ",") (.lit "rules:")) (.ref "digits")) (.lit ">")))
  | _ => none

/-- The unbounded declarative contract; repetition must make progress. -/
inductive Matches : Expr → List Char → Prop where
  | eps : Matches .eps []
  | lit (s : String) : Matches (.lit s) s.toList
  | ref {name e input} : production name = some e →
      Matches e input → Matches (.ref name) input
  | seq {a b x y} : Matches a x → Matches b y → Matches (.seq a b) (x ++ y)
  | left {a b x} : Matches a x → Matches (.alt a b) x
  | right {a b x} : Matches b x → Matches (.alt a b) x
  | zero {e} : Matches (.many e) []
  | more {e x y} : x ≠ [] → Matches e x → Matches (.many e) y →
      Matches (.many e) (x ++ y)

def strip : List Char → List Char → Option (List Char)
  | [], xs => some xs
  | c :: cs, d :: ds => if c == d then strip cs ds else none
  | _ :: _, [] => none

/-- Bounded suffix recognizer. Fuel bounds derivation depth, not syntax
validity; the declarative relation remains the specification. -/
def suffixes : Nat → Expr → List Char → List (List Char)
  | 0, _, _ => []
  | _n + 1, .eps, xs => [xs]
  | _n + 1, .lit s, xs => (strip s.toList xs).toList
  | n + 1, .ref name, xs =>
      match production name with
      | none => []
      | some e => suffixes n e xs
  | n + 1, .seq a b, xs =>
      (suffixes n a xs).flatMap (suffixes n b)
  | n + 1, .alt a b, xs => suffixes n a xs ++ suffixes n b xs
  | n + 1, .many e, xs =>
      xs :: ((suffixes n e xs).filter (fun ys => ys.length < xs.length)).flatMap
        (suffixes n (.many e))

def recognizes (fuel : Nat) (start text : String) : Bool :=
  (suffixes fuel (.ref start) text.toList).any List.isEmpty

theorem strip_sound {pre xs rest : List Char} (h : strip pre xs = some rest) :
    xs = pre ++ rest := by
  induction pre generalizing xs with
  | nil => exact Option.some.inj h
  | cons c cs ih =>
    cases xs with
    | nil => contradiction
    | cons d ds =>
      simp [strip] at h
      rcases h with ⟨rfl, h⟩
      exact congrArg (List.cons c) (ih h)

/-- Every returned suffix has a derivation for the consumed prefix.
    The converse at an arbitrary finite fuel is intentionally not claimed. -/
theorem suffixes_sound (fuel : Nat) (expr : Expr) (input rest : List Char)
    (h : rest ∈ suffixes fuel expr input) :
    ∃ pre, Matches expr pre ∧ input = pre ++ rest := by
  induction fuel generalizing expr input rest with
  | zero => simp [suffixes] at h
  | succ n ih =>
    cases expr with
    | eps =>
      simp [suffixes] at h
      exact ⟨[], .eps, h.symm⟩
    | lit s =>
      have e : strip s.toList input = some rest := by
        simpa [suffixes] using h
      exact ⟨s.toList, .lit s, strip_sound e⟩
    | ref name =>
      cases e : production name with
      | none => simp [suffixes, e] at h
      | some b =>
        obtain ⟨p, hp, ep⟩ := ih b input rest (by simpa [suffixes, e] using h)
        exact ⟨p, .ref e hp, ep⟩
    | seq a b =>
      obtain ⟨mid, ha, hb⟩ := List.mem_flatMap.mp (by simpa [suffixes] using h)
      obtain ⟨p, hp, ep⟩ := ih a input mid ha
      obtain ⟨q, hq, eq⟩ := ih b mid rest hb
      exact ⟨p ++ q, .seq hp hq, by rw [ep, eq, List.append_assoc]⟩
    | alt a b =>
      rcases List.mem_append.mp (by simpa [suffixes] using h) with ha | hb
      · obtain ⟨p, hp, ep⟩ := ih a input rest ha
        exact ⟨p, .left hp, ep⟩
      · obtain ⟨p, hp, ep⟩ := ih b input rest hb
        exact ⟨p, .right hp, ep⟩
    | many a =>
      change rest ∈ input :: _ at h
      rcases List.mem_cons.mp h with e | h
      · exact ⟨[], .zero, e.symm⟩
      · obtain ⟨mid, ha, hb⟩ := List.mem_flatMap.mp h
        obtain ⟨ha, shorter⟩ := List.mem_filter.mp ha
        obtain ⟨p, hp, ep⟩ := ih a input mid ha
        obtain ⟨q, hq, eq⟩ := ih (.many a) mid rest hb
        have nonempty : p ≠ [] := by
          intro e
          subst p
          simp at ep
          subst input
          simp at shorter
        exact ⟨p ++ q, .more nonempty hp hq, by rw [ep, eq, List.append_assoc]⟩

structure Case where
  id : String
  start : String
  text : String
  accept : Bool
  deriving Repr

def cases : List Case := [
  ⟨"MSSN_001", "raw_glyphs", "", true⟩,
  ⟨"MSSN_002", "raw_glyphs", "a><b0<<", true⟩,
  ⟨"MSSN_003", "raw_glyphs", "a>b>c>a", true⟩,
  ⟨"MSSN_004", "raw_glyphs", "a0>b2>c1>a0", true⟩,
  ⟨"MSSN_005", "word", "alpha", true⟩,
  ⟨"MSSN_006", "word", "", false⟩,
  ⟨"MSSN_007", "glyph_path", "a>b>c>a", true⟩,
  ⟨"MSSN_008", "glyph_path", "a0>b2>c1>a0", false⟩,
  ⟨"MSSN_009", "glyph_path", "a>b<c", true⟩,
  ⟨"MSSN_010", "glyph_path", "a>>b", false⟩,
  ⟨"MSSN_011", "label_path", "a0>b2>c1>a0", true⟩,
  ⟨"MSSN_012", "label_path", "alpha>beta<gamma", true⟩,
  ⟨"MSSN_013", "suffix_path", "a0>b2>c1>a0", true⟩,
  ⟨"MSSN_014", "suffix_path", "a0>b12<c3", true⟩,
  ⟨"MSSN_015", "suffix_path", "a>b", false⟩,
  ⟨"MSSN_016", "path_list", "a>b;c<d", true⟩,
  ⟨"MSSN_017", "path_list", "a>b,c<d", false⟩,
  ⟨"MSSN_018", "suffix_list", "a0>b1;c2<d3", true⟩,
  ⟨"MSSN_019", "scalar_path", "a:1.5>b:-2/3", true⟩,
  ⟨"MSSN_020", "scalar_path", "a:1/0>b:2", true⟩,
  ⟨"MSSN_021", "vector_path", "a[1,2]>b[3,4]", true⟩,
  ⟨"MSSN_022", "edge_weight_path", "a>2.5>b<1<c", true⟩,
  ⟨"MSSN_023", "edge_weight_path", "a>2<b", false⟩,
  ⟨"MSSN_024", "labelled_path", "a-step>b-jump>c", true⟩,
  ⟨"MSSN_025", "prefix_tree", ">ab", true⟩,
  ⟨"MSSN_026", "prefix_tree", "><ab>cd", true⟩,
  ⟨"MSSN_027", "postfix_tree", "ab>", true⟩,
  ⟨"MSSN_028", "sequence", "a,b,c", true⟩,
  ⟨"MSSN_029", "nested_tree", "(a,(b,c))", true⟩,
  ⟨"MSSN_030", "head_term", "f(x,g(y))", true⟩,
  ⟨"MSSN_031", "incidence", "[a,b]>[c,d]", true⟩,
  ⟨"MSSN_032", "unicode_path", "α→β←γ", true⟩,
  ⟨"MSSN_033", "arrow_path", "a→b←c", true⟩,
  ⟨"MSSN_034", "bitstream", "10011010", true⟩,
  ⟨"MSSN_035", "bitstream", "102", false⟩,
  ⟨"MSSN_036", "octets", "deadbeef", true⟩,
  ⟨"MSSN_037", "octets", "4", false⟩,
  ⟨"MSSN_038", "rewrite_rule", "a=>b", true⟩,
  ⟨"MSSN_039", "rewrite_rule", "=>a", true⟩,
  ⟨"PG_001", "ground_token", "<>", true⟩,
  ⟨"PG_002", "ground_token", "", false⟩,
  ⟨"PG_003", "ground_token", "<a>", false⟩,
  ⟨"PG_004", "ground_token", "<><>", false⟩,
  ⟨"PG_005", "inscription", "<>", true⟩,
  ⟨"PG_006", "inscription", "<a>", true⟩,
  ⟨"PG_007", "inscription", "<b>", true⟩,
  ⟨"PG_008", "inscription", "<ab>", true⟩,
  ⟨"PG_009", "inscription", "<ba>", true⟩,
  ⟨"PG_010", "inscription", "<aab>", true⟩,
  ⟨"PG_011", "inscription", "", false⟩,
  ⟨"PG_012", "inscription", "<", false⟩,
  ⟨"PG_013", "inscription", ">", false⟩,
  ⟨"PG_014", "inscription", "a", false⟩,
  ⟨"PG_015", "inscription", "<c>", false⟩,
  ⟨"PG_016", "inscription", "<<>>", false⟩,
  ⟨"PG_017", "inscription", "<a><b>", false⟩,
  ⟨"PG_018", "inscription", "< >", false⟩,
  ⟨"PG_019", "inscription", "[]", false⟩,
  ⟨"PG_020", "inscription", "<a->b>", false⟩,
  ⟨"PG_021", "pre_genesis_regime", "{}", true⟩,
  ⟨"PG_022", "pre_genesis_regime", "{<>}", true⟩,
  ⟨"PG_023", "pre_genesis_regime", "{<>,<a>}", true⟩,
  ⟨"PG_024", "pre_genesis_regime", "{<a>,<ab>,<>}", true⟩,
  ⟨"PG_025", "pre_genesis_regime", "", false⟩,
  ⟨"PG_026", "pre_genesis_regime", "<>", false⟩,
  ⟨"PG_027", "pre_genesis_regime", "{<>,}", false⟩,
  ⟨"PG_028", "pre_genesis_regime", "{", false⟩,
  ⟨"PG_029", "pre_genesis_regime", "{ <> }", false⟩,
  ⟨"PG_030", "pre_genesis_regime", "{supply(<>)}", false⟩,
  ⟨"PG_031", "ground_token", "<><a><ab>", false⟩,
  ⟨"PG_032", "inscription", "<><a><ab>", false⟩,
  ⟨"PG_033", "pre_genesis_regime", "<><a><ab>", false⟩,
  ⟨"PG_034", "pre_genesis_regime", "{<><a><ab>}", false⟩,
  ⟨"PG_035", "pre_genesis_regime", "{<>,<a>,<ab>}", true⟩,
  ⟨"PG_036", "pre_genesis_regime", "{<a>,<a>}", true⟩,
  ⟨"PG_037", "pre_genesis_regime", "{<a>,<b>}", true⟩,
  ⟨"PG_038", "pre_genesis_regime", "{<b>,<a>}", true⟩,
  ⟨"PG_039", "inscription", "<<cert><t><receipt>>>", false⟩,
  ⟨"PG_040", "pre_genesis_regime", "{<<cert><t><receipt>>>}", false⟩,
  ⟨"SN_001", "sn_presentation", "<>", true⟩,
  ⟨"SN_002", "sn_presentation", "<a>", true⟩,
  ⟨"SN_003", "sn_presentation", "<ab>", true⟩,
  ⟨"SN_004", "sn_presentation", "<a->b>", true⟩,
  ⟨"SN_005", "sn_presentation", "[a,b]", true⟩,
  ⟨"SN_006", "sn_presentation", "u_0<>", true⟩,
  ⟨"SN_007", "sn_presentation", "u_1<a>", true⟩,
  ⟨"SN_008", "sn_presentation", "u_2<ab>", true⟩,
  ⟨"SN_009", "sn_presentation", "u_6<a->b>", true⟩,
  ⟨"SN_010", "sn_presentation", "r_0<>", true⟩,
  ⟨"SN_011", "sn_presentation", "r_1<a>", true⟩,
  ⟨"SN_012", "sn_presentation", "r_6<ab>", true⟩,
  ⟨"SN_013", "sn_presentation", "r_6<a->b>", true⟩,
  ⟨"SN_014", "sn_presentation", "NON_DESCENT", true⟩,
  ⟨"SN_015", "sn_presentation", "", false⟩,
  ⟨"SN_016", "sn_presentation", "a", false⟩,
  ⟨"SN_017", "sn_presentation", "<a,b>", false⟩,
  ⟨"SN_018", "sn_presentation", "u_1", false⟩,
  ⟨"SN_019", "sn_presentation", "r_<ab>", false⟩,
  ⟨"SN_020", "ground_token", "<>", true⟩,
  ⟨"SN_021", "ground_token", "< >", false⟩,
  ⟨"SN_022", "ground_token", "<0>", false⟩,
  ⟨"SN_023", "ground_token", "", false⟩,
  ⟨"SN_024", "supplied_token", "<a>", true⟩,
  ⟨"SN_025", "supplied_token", "<0>", true⟩,
  ⟨"SN_026", "supplied_token", "<z>", true⟩,
  ⟨"SN_027", "supplied_token", "<ab>", false⟩,
  ⟨"SN_028", "supplied_token", "<>", false⟩,
  ⟨"SN_029", "supplied_token", "<A>", false⟩,
  ⟨"SN_030", "retained_pair", "<ab>", true⟩,
  ⟨"SN_031", "retained_pair", "<a0>", true⟩,
  ⟨"SN_032", "retained_pair", "<01>", true⟩,
  ⟨"SN_033", "retained_pair", "<a>", false⟩,
  ⟨"SN_034", "retained_pair", "<abc>", false⟩,
  ⟨"SN_035", "directed_cut", "<a->b>", true⟩,
  ⟨"SN_036", "directed_cut", "<0->1>", true⟩,
  ⟨"SN_037", "directed_cut", "<x->y>", true⟩,
  ⟨"SN_038", "directed_cut", "<a-b>", false⟩,
  ⟨"SN_039", "directed_cut", "<a=>b>", false⟩,
  ⟨"SN_040", "simplex_cut", "[a,b]", true⟩,
  ⟨"SN_041", "simplex_cut", "[0,1]", true⟩,
  ⟨"SN_042", "simplex_cut", "[a;b]", false⟩,
  ⟨"SN_043", "simplex_cut", "[ab]", false⟩,
  ⟨"SN_044", "relation_token", "<ab>", true⟩,
  ⟨"SN_045", "relation_token", "<a->b>", true⟩,
  ⟨"SN_046", "relation_token", "[a,b]", true⟩,
  ⟨"SN_047", "relation_token", "<a>", false⟩,
  ⟨"SN_048", "section_lift", "u_0<>", true⟩,
  ⟨"SN_049", "section_lift", "u_1<a>", true⟩,
  ⟨"SN_050", "section_lift", "u_2<ab>", true⟩,
  ⟨"SN_051", "section_lift", "u_6<a->b>", true⟩,
  ⟨"SN_052", "section_lift", "u_12<x,y>", true⟩,
  ⟨"SN_053", "section_lift", "u_<>", false⟩,
  ⟨"SN_054", "section_lift", "u_a<>", false⟩,
  ⟨"SN_055", "retraction_map", "r_0<>", true⟩,
  ⟨"SN_056", "retraction_map", "r_1<a>", true⟩,
  ⟨"SN_057", "retraction_map", "r_6<ab>", true⟩,
  ⟨"SN_058", "retraction_map", "r_6<a->b>", true⟩,
  ⟨"SN_059", "retraction_map", "r_<>", false⟩,
  ⟨"SN_060", "non_descent", "NON_DESCENT", true⟩,
  ⟨"SN_061", "non_descent", "non_descent", false⟩,
  ⟨"SN_062", "non_descent", "REFUSAL", false⟩,
  ⟨"SN_063", "digits", "0", true⟩,
  ⟨"SN_064", "digits", "123", true⟩,
  ⟨"SN_065", "digits", "", false⟩,
  ⟨"SN_066", "glyph", "a", true⟩,
  ⟨"SN_067", "glyph", "9", true⟩,
  ⟨"SN_068", "glyph", "ab", false⟩,
  ⟨"SN_069", "sn_presentation", "u_10<a>", true⟩,
  ⟨"SN_070", "sn_presentation", "u_11<a->b>", true⟩,
  ⟨"SN_071", "sn_presentation", "r_12<a->b>", true⟩,
  ⟨"SN_072", "sn_presentation", "u_13<ab>", true⟩,
  ⟨"SN_073", "sn_presentation", "r_14<a,b>", true⟩,
  ⟨"SN_074", "sn_presentation", "u_15<a->b>", true⟩,
  ⟨"SN_075", "sn_presentation", "r_16<ab>", true⟩,
  ⟨"SN_076", "sn_presentation", "u_17<a->b>", true⟩,
  ⟨"SN_077", "sn_presentation", "u_18<a,b>", true⟩,
  ⟨"SN_078", "sn_presentation", "r_19<a->b>", true⟩,
  ⟨"SN_079", "sn_presentation", "u_20<a,b>", true⟩,
  ⟨"SN_080", "sn_presentation", "u_21<a->b>", true⟩,
  ⟨"SN_081", "section_lift", "u_18<a,b>", true⟩,
  ⟨"SN_082", "retraction_map", "r_20<a->b>", true⟩,
  ⟨"SN_083", "section_lift", "u_21<a,b>", true⟩,
  ⟨"SN_084", "section_lift", "u_bad", false⟩,
  ⟨"SN_085", "retraction_map", "r_bad", false⟩,
  ⟨"WDP_001_MASTER_DIFF_CUT", "wdp_statement", "<a!=b>", true⟩,
  ⟨"WDP_002_MASTER_SIMPLEX_PAIR", "wdp_statement", "<x,y>", true⟩,
  ⟨"WDP_003_MASTER_QUOTIENT", "wdp_statement", "quot<a/fiber1>", true⟩,
  ⟨"WDP_004_MASTER_D0_TRANSPORT", "wdp_statement", "d0(t)", true⟩,
  ⟨"WDP_005_MASTER_D1_TRANSPORT", "wdp_statement", "d1(a,b)", true⟩,
  ⟨"WDP_006_MASTER_HOMOTOPY", "wdp_statement", "H(a,b)", true⟩,
  ⟨"WDP_007_MASTER_WITNESS_EXACT", "wdp_statement", "witness<fiber:w1,status:EXACT_REPAIR>", true⟩,
  ⟨"WDP_008_MASTER_WITNESS_HOMOTOPIC", "wdp_statement", "witness<fiber:w2,status:HOMOTOPIC_ZERO>", true⟩,
  ⟨"WDP_009_MASTER_WITNESS_CLOSED", "wdp_statement", "witness<fiber:w3,status:CLOSED_CLASS>", true⟩,
  ⟨"WDP_010_MASTER_BALANCE_MATRIX", "wdp_statement", "balance<sites:2,trace:1>", true⟩,
  ⟨"WDP_011_MASTER_REFUSAL_NON_CONSTANT", "wdp_statement", "refusal<ERR_FIBER_NON_CONSTANT>", true⟩,
  ⟨"WDP_012_MASTER_REFUSAL_MALFORMED", "wdp_statement", "refusal<ERR_MALFORMED_FILLER>", true⟩,
  ⟨"WDP_013_DIFF_CUT_ACCEPT", "distinct_cut", "<u!=v>", true⟩,
  ⟨"WDP_014_DIFF_CUT_REJECT_NO_BANG", "distinct_cut", "<u=v>", false⟩,
  ⟨"WDP_015_TRANSPORT_D0_ACCEPT", "d0_map", "d0(x)", true⟩,
  ⟨"WDP_016_TRANSPORT_D0_REJECT_EMPTY", "d0_map", "d0()", false⟩,
  ⟨"WDP_017_WITNESS_REJECT_INVALID_STATUS", "quotient_witness", "witness<fiber:w,status:INVALID_STATUS>", false⟩,
  ⟨"WDP_018_REFUSAL_REJECT_UNKNOWN_CODE", "refusal", "refusal<UNKNOWN_ERROR>", false⟩,
  ⟨"GEN_001", "genesis_statement", "<>", true⟩,
  ⟨"GEN_002", "genesis_statement", "<a>", true⟩,
  ⟨"GEN_003", "genesis_statement", "<ab>", true⟩,
  ⟨"GEN_004", "genesis_statement", "<a->b>", true⟩,
  ⟨"GEN_005", "genesis_statement", "supply(<>)", true⟩,
  ⟨"GEN_006", "genesis_statement", "admit_datum(<ab>)", true⟩,
  ⟨"GEN_007", "genesis_statement", "admit_form(2)", true⟩,
  ⟨"GEN_008", "genesis_statement", "admit_inst(0,[])", true⟩,
  ⟨"GEN_009", "genesis_statement", "admit_inst(1,[0,2])", true⟩,
  ⟨"GEN_010", "genesis_statement", "admit_rule_all(3)", true⟩,
  ⟨"GEN_011", "genesis_statement", "impose(1,2)", true⟩,
  ⟨"GEN_012", "genesis_statement", "delta<>", true⟩,
  ⟨"GEN_013", "genesis_statement", "delta<NewDatum;NewForm(1);NewInst(2,[0,1]);NewRuleAll(3)>", true⟩,
  ⟨"GEN_014", "genesis_statement", "regime<data:2,forms:1,insts:3,rules:0>", true⟩,
  ⟨"GEN_015", "genesis_event", "supply<>", false⟩,
  ⟨"GEN_016", "admit_inst_event", "admit_inst(1,[0,])", false⟩,
  ⟨"GEN_017", "delta_candidate", "delta<NewDatum,NewForm(1)>", false⟩,
  ⟨"GEN_018", "regime_snapshot", "regime<data:1,forms:1,insts:1>", false⟩,
  ⟨"GEN_019", "delta_candidate", "delta<NewDatum;NewDatum;NewForm(1);NewForm(2);NewInst(1,[1,2]);NewInst(2,[3,1]);NewRuleAll(1)>", true⟩,
]

def mismatches : List String :=
  (cases.filter fun c =>
    recognizes (32 * (c.text.toList.length + 1)) c.start c.text != c.accept).map Case.id

#guard cases.length == 201
#guard mismatches == []

end SymbolGame.Grammar


/-! Future-sensitive rewrite contracts (One/Aleph IR-3).
A failed partial action is observable and absorbing. Agreement of current
reports does not license erasing a distinction separated by a continuation.
-/
namespace PFP.Rewriting

section Future
variable {X Act Obs : Type}

def partialStep (step : X → Act → Option X) (x : Option X) (a : Act) :
    Option X := x.bind (fun t => step t a)

def observe (q : X → Obs) (x : Option X) : Option Obs := x.map q

def Future (step : X → Act → Option X) (q : X → Obs)
    (x y : Option X) : Prop :=
  ∀ w : List Act,
    observe q (w.foldl (partialStep step) x) =
    observe q (w.foldl (partialStep step) y)

theorem future_stable (step : X → Act → Option X) (q : X → Obs)
    {x y : Option X} (h : Future step q x y) (a : Act) :
    Future step q (partialStep step x a) (partialStep step y a) :=
  fun w => h (a :: w)

theorem future_of_stable (step : X → Act → Option X) (q : X → Obs)
    (R : Option X → Option X → Prop)
    (out : ∀ x y, R x y → observe q x = observe q y)
    (stable : ∀ x y, R x y → ∀ a, R (partialStep step x a) (partialStep step y a))
    {x y : Option X} (h : R x y) : Future step q x y := by
  intro w
  induction w generalizing x y with
  | nil => exact out x y h
  | cons a w ih => exact ih (stable x y h a)

theorem refusal_separates (step : X → Act → Option X) (q : X → Obs)
    (x y z : X) (a : Act)
    (hx : step x a = none) (hy : step y a = some z) :
    ¬ Future step q (some x) (some y) := by
  intro h
  have e := h [a]
  change observe q (step x a) = observe q (step y a) at e
  rw [hx, hy] at e
  cases e

/-- A locally confluent rewrite still needs semantic preservation.
    Composition follows from pointwise preservation of all future probes. -/
theorem path_preserves_future (step : X → Act → Option X) (q : X → Obs)
    {r : X → X → Prop}
    (sound : ∀ a b, r a b → Future step q (some a) (some b))
    {x y : X} (p : Path r x y) : Future step q (some x) (some y) := by
  induction p with
  | refl => intro w; rfl
  | step h _ ih => intro w; exact (sound _ _ h w).trans (ih w)

end Future

section TypedDescent
variable {X Y : Type}

theorem section_injective (s : Section X Y) {a b : X}
    (h : s.up a = s.up b) : a = b :=
  Option.some.inj ((cancel s (x := a)).symm.trans
    ((congrArg s.down h).trans (cancel s (x := b))))

/-- Exact refusal is an interface law, not a synthetic default value. -/
theorem nonDescent_iff (s : Section X Y) (b : Y) :
    s.down b = none ↔ ∀ a, s.up a ≠ b := by
  constructor
  · intro h a e
    have k := (s.image a b).mpr e
    rw [h] at k
    cases k
  · exact outside s b

end TypedDescent

/-! Genesis Wire Rewriting Strategies (G1–G10, transcribed from
    rewriting/rewriting_strategies_gen_wire.md). AuthorityEffect: None. -/
section GenesisWire

/-- 4-coordinate Genesis regime state (Def 2.1). -/
structure GenesisState where
  data  : List String
  forms : List Nat
  insts : List (Nat × List Nat)
  rules : List Nat
  deriving DecidableEq, Repr

def GenesisState.empty : GenesisState :=
  { data := [], forms := [], insts := [], rules := [] }

/-- Canonical snapshot encoding (Strategy G3). -/
def GenesisState.snapshot (σ : GenesisState) : String :=
  "regime<data:" ++ toString σ.data.length ++
  ",forms:" ++ toString σ.forms.length ++
  ",insts:" ++ toString σ.insts.length ++
  ",rules:" ++ toString σ.rules.length ++ ">"

inductive GenesisItem where
  | newDatum (token : String)
  | newForm (id : Nat)
  | newInst (formId : Nat) (args : List Nat)
  | newRuleAll (formId : Nat)
  deriving DecidableEq, Repr

inductive GenesisEvent where
  | supply (token : String)
  | admitDatum (token : String)
  | admitForm (id : Nat)
  | admitInst (formId : Nat) (args : List Nat)
  | admitRuleAll (formId : Nat)
  | impose (d1 d2 : Nat)
  deriving DecidableEq, Repr

inductive GenesisError where
  | diagonalViolation
  | unadmittedFormArity
  | unsatisfiedObstruction
  deriving DecidableEq, Repr

def isDiagonal : List Nat → Bool
  | [a, b] => a == b
  | _ => false

/-- Apply one candidate item under declared dedup (G7) and irreflexivity (Def 2.7) policy. -/
def applyItem (dedup : Bool) (irrefl : List Nat) (σ : GenesisState) :
    GenesisItem → Except GenesisError GenesisState
  | .newDatum t =>
      if dedup && σ.data.contains t then .ok σ
      else .ok { σ with data := σ.data ++ [t] }
  | .newForm k =>
      .ok { σ with forms := σ.forms ++ [k] }
  | .newInst k args =>
      if !σ.forms.contains k then .error .unadmittedFormArity
      else if irrefl.contains k && isDiagonal args then .error .diagonalViolation
      else .ok { σ with insts := σ.insts ++ [(k, args)] }
  | .newRuleAll k =>
      .ok { σ with rules := σ.rules ++ [k] }

/-- Atomic sequential delta fold (Strategy G2). -/
def applyDelta (dedup : Bool) (irrefl : List Nat) (σ : GenesisState)
    (items : List GenesisItem) : Except GenesisError GenesisState :=
  items.foldlM (applyItem dedup irrefl) σ

/-- Elementary event transition (Def 2.2, Strategy G1). -/
def stepEvent (dedup : Bool) (irrefl : List Nat) (σ : GenesisState) :
    GenesisEvent → Except GenesisError GenesisState
  | .supply _ => .ok σ
  | .impose _ _ => .ok σ
  | .admitDatum t => applyItem dedup irrefl σ (.newDatum t)
  | .admitForm k => applyItem dedup irrefl σ (.newForm k)
  | .admitInst k args => applyItem dedup irrefl σ (.newInst k args)
  | .admitRuleAll k => applyItem dedup irrefl σ (.newRuleAll k)

/-- Terminal receipt sealing (Strategies G8 & G10, AP-GEN08). -/
def sealGenesis (sat : GenesisState → Bool) (σ : GenesisState) :
    Except GenesisError String :=
  if sat σ then .ok ("<<cert><" ++ σ.snapshot ++ "><receipt>>>")
  else .error .unsatisfiedObstruction

theorem supply_preserves_state (dedup : Bool) (irrefl : List Nat)
    (σ : GenesisState) (t : String) :
    stepEvent dedup irrefl σ (.supply t) = .ok σ := rfl

theorem admitDatum_dedup_idempotent (irrefl : List Nat) (σ : GenesisState)
    (t : String) (hMem : σ.data.contains t = true) :
    stepEvent true irrefl σ (.admitDatum t) = .ok σ := by
  dsimp only [stepEvent, applyItem]
  rw [hMem]
  rfl

theorem admitDatum_occurrence_grows (irrefl : List Nat) (σ : GenesisState)
    (t : String) :
    stepEvent false irrefl σ (.admitDatum t) =
      .ok { σ with data := σ.data ++ [t] } := by
  simp [stepEvent, applyItem]

theorem unadmitted_form_refused (dedup : Bool) (irrefl : List Nat)
    (σ : GenesisState) (k : Nat) (args : List Nat)
    (hMiss : σ.forms.contains k = false) :
    applyItem dedup irrefl σ (.newInst k args) = .error .unadmittedFormArity := by
  dsimp only [applyItem]
  rw [hMiss]
  rfl

theorem diagonal_refused_under_irreflexive (dedup : Bool) (irrefl : List Nat)
    (σ : GenesisState) (k a : Nat)
    (hForm : σ.forms.contains k = true) (hIrr : irrefl.contains k = true) :
    applyItem dedup irrefl σ (.newInst k [a, a]) = .error .diagonalViolation := by
  dsimp only [applyItem]
  rw [hForm, hIrr]
  simp [isDiagonal]

theorem sealGenesis_blocks_unsatisfied (sat : GenesisState → Bool)
    (σ : GenesisState) (hUnsat : sat σ = false) :
    sealGenesis sat σ = .error .unsatisfiedObstruction := by
  simp [sealGenesis, hUnsat]

theorem sealGenesis_ok_of_sat (sat : GenesisState → Bool)
    (σ : GenesisState) (hSat : sat σ = true) :
    sealGenesis sat σ = .ok ("<<cert><" ++ σ.snapshot ++ "><receipt>>>") := by
  simp [sealGenesis, hSat]

-- Trace 1 executable check: supply(<>) does not mutate; admit yields regime<data:2,forms:1,insts:1,rules:0>
private def trace1Result : Except GenesisError String := do
  let s0 ← stepEvent true [] GenesisState.empty (.supply "<>")
  let s1 ← applyDelta true [] s0
    [.newDatum "<a>", .newDatum "<b>", .newForm 1, .newInst 1 [1, 2]]
  pure s1.snapshot

#guard match trace1Result with
  | .ok "regime<data:2,forms:1,insts:1,rules:0>" => true
  | _ => false

-- AP-GEN02 executable check: diagonal self-loop under irreflexive policy is refused
#guard match applyDelta true [1] GenesisState.empty [.newDatum "<a>", .newForm 1, .newInst 1 [1, 1]] with
  | .error .diagonalViolation => true
  | _ => false

end GenesisWire

end PFP.Rewriting

#print axioms PFP.Rewriting.supply_preserves_state
#print axioms PFP.Rewriting.admitDatum_dedup_idempotent
#print axioms PFP.Rewriting.admitDatum_occurrence_grows
#print axioms PFP.Rewriting.unadmitted_form_refused
#print axioms PFP.Rewriting.diagonal_refused_under_irreflexive
#print axioms PFP.Rewriting.sealGenesis_blocks_unsatisfied
#print axioms PFP.Rewriting.sealGenesis_ok_of_sat

/-! ## Limits of the two boundary claims above -/
namespace PFP.Rewriting

/-- The rendered wire keeps roles and positions and drops the text, so it cannot
be decoded alone. `lossless` is about the codebook, not about the wire. -/
theorem wire_drops_text (tag : Role → Fin 26) :
    wire tag (book 0 0 [⟨.task, "a", by decide⟩]) = wire tag (book 0 0 [⟨.task, "b", by decide⟩]) := rfl

/-- A log with no `stravinsky` entries at all can still be `Clear`: the refusal
of missing entries covers every other gate, not that one. -/
theorem missing_stravinsky_is_clear :
    ∃ log : Fin 8 → Gate → Option Signals, (∀ i, log i .stravinsky = none) ∧ Clear log := by
  refine ⟨fun _ g => match g with
    | .stravinsky => none
    | _ => some { armed := false, matchFound := false, danger := false, antiOp := false },
    fun _ => rfl, fun i g h => ?_⟩
  cases g <;> first | exact absurd rfl h | exact ⟨_, rfl, rfl⟩

end PFP.Rewriting
