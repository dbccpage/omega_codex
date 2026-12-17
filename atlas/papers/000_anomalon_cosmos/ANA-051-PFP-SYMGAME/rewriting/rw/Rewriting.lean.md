import Std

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
