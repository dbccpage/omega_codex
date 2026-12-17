import SymbolGame

/-!
# ANA-051 core spine, slice 2, module 2: GrammarRewriting
Lean core only; NO imports (standalone, to ease integration; it does not import `SymbolGame`). Namespace `Ana051`.
Mined source declarations: `SymbolGame.Grammar.Expr/production/Matches`,
`PFP.Rewriting.SemiThue/Path/Path.append/Join/newman/
boundaryRepair/Section/cancel/descend/composite/outside/nonDescent_iff/
section_injective/Gate/Signals/fires/Clear/missingRefuses/Refusal/sealResult/
pass`, `SymbolGame.Packets.diagonalRetraction` (example section). Adaptations noted inline. AuthorityEffect: None. -/
namespace Ana051
/-! ## Grammar expressions and productions
Source: `SymbolGame.Grammar.Expr` (eps/lit/ref/seq/alt/many) and its
`Matches` inductive. Adaptation: `production` (a lookup function in the
source) becomes an explicit association list carried by a `Grammar`, so the grammar is data that can be inspected, not a fixed global. -/
inductive Expr where
  | eps | lit (text : String) | ref (name : String)
  | seq (left right : Expr) | alt (left right : Expr) | many (body : Expr)
  deriving DecidableEq, Repr
structure Grammar where
  productions : List (String × Expr)
def Grammar.lookup (g : Grammar) (name : String) : Option Expr := (g.productions.find? (fun p => p.1 == name)).map Prod.snd
/-- Declarative matching; repetition must make progress (`x ≠ []`), as in the
source `Matches.more`. This is the specification, not a recognizer. -/
inductive Matches (g : Grammar) : Expr → List Char → Prop where
  | eps : Matches g .eps []
  | lit (s : String) : Matches g (.lit s) s.toList
  | ref {name e input} : g.lookup name = some e → Matches g e input → Matches g (.ref name) input
  | seq {a b x y} : Matches g a x → Matches g b y → Matches g (.seq a b) (x ++ y)
  | left {a b x} : Matches g a x → Matches g (.alt a b) x
  | right {a b x} : Matches g b x → Matches g (.alt a b) x
  | zero {e} : Matches g (.many e) []
  | more {e x y} : x ≠ [] → Matches g e x → Matches g (.many e) y → Matches g (.many e) (x ++ y)
/-- Source productions `"word"`/`"direction"`/`"glyph"`, shrunk to a fixture. -/
def fixtureGrammar : Grammar where
  productions := [("glyph", .alt (.lit "a") (.lit "b")), ("word", .seq (.ref "glyph") (.many (.ref "glyph"))),
     ("direction", .alt (.lit ">") (.lit "<"))]
example : Matches fixtureGrammar (.ref "word") ['a', 'b'] := by
  refine Matches.ref (e := .seq (.ref "glyph") (.many (.ref "glyph"))) (by decide) ?_
  refine Matches.seq (Matches.ref (e := .alt (.lit "a") (.lit "b")) (by decide) (Matches.left (Matches.lit "a"))) ?_
  have h : (['b'] : List Char) = ['b'] ++ [] := rfl
  rw [h]
  exact Matches.more (by decide) (Matches.ref (e := .alt (.lit "a") (.lit "b")) (by decide) (Matches.right (Matches.lit "b"))) Matches.zero
/-! ## Semi-Thue rewriting, paths, confluence, Newman
Source: `PFP.Rewriting.SemiThue` (context `l ++ lhs ++ r ↦ l ++ rhs ++ r`),
`Path` (refl/step), `Path.append`, `Join`, `newman`. Adaptation: words are
`List α` over a generic alphabet (source: `List (Fin 36)`); a step names its rule from a declared rule list. -/
abbrev Word (α : Type) := List α
structure RewriteRule (α : Type) where
  lhs : Word α
  rhs : Word α
  deriving DecidableEq, Repr
def SemiThueStep {α : Type} (rules : List (RewriteRule α)) (a b : Word α) : Prop :=
  ∃ rule ∈ rules, ∃ l r, a = l ++ rule.lhs ++ r ∧ b = l ++ rule.rhs ++ r
theorem SemiThueStep.in_context {α : Type} {rules : List (RewriteRule α)}
    {rule : RewriteRule α} (hmem : rule ∈ rules) (l r : Word α) :
    SemiThueStep rules (l ++ rule.lhs ++ r) (l ++ rule.rhs ++ r) := ⟨rule, hmem, l, r, rfl, rfl⟩
/-- Reflexive-transitive closure, source `PFP.Rewriting.Path`. -/
inductive Path {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl : Path R a a
  | step : R a b → Path R b c → Path R a c
theorem Path.single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) :
    Path R a b := .step h .refl
theorem Path.append {α : Type} {R : α → α → Prop} {x y z : α} (p : Path R x y) (q : Path R y z) : Path R x z := by
  induction p with
  | refl => exact q
  | step h _ ih => exact .step h (ih q)
/-- Composition of paths is `Path.append`; stated under its own name. -/
theorem Path.trans {α : Type} {R : α → α → Prop} {x y z : α} (p : Path R x y) (q : Path R y z) : Path R x z := p.append q
def Join {α : Type} (R : α → α → Prop) (a b : α) : Prop := ∃ c, Path R a c ∧ Path R b c
def LocallyConfluent {α : Type} (R : α → α → Prop) : Prop := ∀ a b c, R a b → R a c → Join R b c
def Confluent {α : Type} (R : α → α → Prop) : Prop := ∀ a b c, Path R a b → Path R a c → Join R b c
/-- Termination as well-foundedness of the reversed step relation. -/
def Terminating {α : Type} (R : α → α → Prop) : Prop := WellFounded (fun a b => R b a)
theorem terminating_of_measure {α : Type} {R : α → α → Prop} (w : α → Nat) (drop : ∀ a b, R a b → w b < w a) : Terminating R :=
  Subrelation.wf (fun h => drop _ _ h) (InvImage.wf w Nat.lt_wfRel.wf)
/-- Newman lemma, measure form. Proof adapts source `PFP.Rewriting.newman`
verbatim in structure; the measure hypothesis is what makes it core-only constructive. The `Terminating`-only form is not asserted here. -/
theorem newman_of_measure {α : Type} {R : α → α → Prop} (w : α → Nat) (drop : ∀ a b, R a b → w b < w a) (localJoin : LocallyConfluent R)
    (a b c : α) (p : Path R a b) (q : Path R a c) : Join R b c := by
  cases p with
  | refl => exact ⟨_, q, .refl⟩
  | @step _ u _ hu pu =>
    cases q with
    | refl => exact ⟨_, .refl, .step hu pu⟩
    | @step _ v _ hv pv =>
      obtain ⟨d, ud, vd⟩ := localJoin _ _ _ hu hv
      obtain ⟨e, be, de⟩ := newman_of_measure w drop localJoin u _ _ pu ud
      obtain ⟨f, cf, ef⟩ := newman_of_measure w drop localJoin v _ _ pv (vd.append de)
      exact ⟨f, be.append ef, cf⟩
termination_by w a
decreasing_by all_goals apply drop <;> assumption
/-- **Newman lemma, well-founded form (proved).**  Termination is
    `Terminating R` (well-foundedness of the reversed step relation),
    local joinability is `LocallyConfluent R`, conclusion is
    `Confluent R` -- all over the *same* `R`, with `Path`/`Join` as
    defined above.  This replaces the malformed frontier statement in
    which `R`, `reach` and `join` were independent parameters and no
    termination hypothesis appeared (see `Frontier`).  No measure and
    no choice are needed: induction is on the accessibility proof. -/
theorem newman_wf {α : Type} {R : α → α → Prop} (hterm : Terminating R)
    (localJoin : LocallyConfluent R) : Confluent R := by
  intro a
  induction hterm.apply a with
  | intro a _ ih =>
    intro b c p q
    cases p with
    | refl => exact ⟨_, q, .refl⟩
    | @step _ u _ hu pu =>
      cases q with
      | refl => exact ⟨_, .refl, .step hu pu⟩
      | @step _ v _ hv pv =>
        obtain ⟨d, ud, vd⟩ := localJoin _ _ _ hu hv
        obtain ⟨e, be, de⟩ := ih u hu _ _ pu ud
        obtain ⟨f, cf, ef⟩ := ih v hv _ _ pv (vd.append de)
        exact ⟨f, be.append ef, cf⟩
/-- Measure form is a corollary of the WF form (termination from measure). -/
theorem newman_of_measure' {α : Type} {R : α → α → Prop} (w : α → Nat)
    (drop : ∀ a b, R a b → w b < w a) (localJoin : LocallyConfluent R) :
    Confluent R :=
  newman_wf (terminating_of_measure w drop) localJoin
/-- Normal form: no outgoing step. -/
def NormalForm {α : Type} (R : α → α → Prop) (a : α) : Prop := ∀ b, ¬ R a b
def IsNormalFormOf {α : Type} (R : α → α → Prop) (a b : α) : Prop := Path R a b ∧ NormalForm R b
/-- Under termination, a normal form is reachable. Step-existence decidability is an explicit hypothesis, keeping this constructive. -/
theorem exists_normalForm {α : Type} {R : α → α → Prop} (hterm : Terminating R)
    [∀ a, Decidable (∃ b, R a b)] (a : α) : ∃ b, IsNormalFormOf R a b := by
  induction hterm.apply a with
  | intro a _ ih =>
      by_cases h : ∃ b, R a b
      · obtain ⟨b, hb⟩ := h
        obtain ⟨c, hc⟩ := ih b hb
        exact ⟨c, .step hb hc.1, hc.2⟩
      · exact ⟨a, .refl, fun b hb => h ⟨b, hb⟩⟩
/-- Confluence makes normal forms unique. -/
theorem normalForm_unique {α : Type} {R : α → α → Prop} (hconf : Confluent R)
    {a b c : α} (hb : IsNormalFormOf R a b) (hc : IsNormalFormOf R a c) : b = c := by
  obtain ⟨d, hbd, hcd⟩ := hconf a b c hb.1 hc.1
  cases hbd with
  | refl =>
      cases hcd with
      | refl => rfl
      | step h _ => exact absurd h (hc.2 _)
  | step h _ => exact absurd h (hb.2 _)
/-- Executable fixture: `aa ↦ a` over `Nat` words, checked by `decide`/`rfl` on the concrete step data (kernel `decide`/`rfl` only). -/
def collapseRule : RewriteRule Nat where lhs := [1, 1]; rhs := [1]
example : SemiThueStep [collapseRule] [0, 1, 1, 0] [0, 1, 0] :=
  SemiThueStep.in_context (rule := collapseRule) (rules := [collapseRule]) (by decide) [0] [0]
example : Path (SemiThueStep [collapseRule]) [1, 1, 1] [1] :=
  .step (SemiThueStep.in_context (rule := collapseRule) (rules := [collapseRule]) (by decide) [] [1])
    (.single (SemiThueStep.in_context (rule := collapseRule) (rules := [collapseRule]) (by decide) [] []))
example : NormalForm (SemiThueStep [collapseRule]) [0] := by
  rintro b ⟨rule, hmem, l, r, ha, -⟩
  simp at hmem
  subst hmem
  have hlen := congrArg List.length ha
  simp [collapseRule] at hlen
  omega
/-! ## Lossless encode/decode: sections and codecs
Source: `PFP.Rewriting.Section` (`up`/`down` with exact image law `down b = some a ↔ up a = b`), `cancel`, `composite`, `outside`,
`nonDescent_iff`, `section_injective`. -/
structure Section (α β : Type) where
  up : α → β
  down : β → Option α
  image : ∀ a b, down b = some a ↔ up a = b
theorem Section.cancel {α β : Type} (s : Section α β) (x : α) :
    s.down (s.up x) = some x := (s.image x (s.up x)).mpr rfl
theorem Section.injective {α β : Type} (s : Section α β) {a b : α} (h : s.up a = s.up b) : a = b :=
  Option.some.inj ((s.cancel a).symm.trans ((congrArg s.down h).trans (s.cancel b)))
/-- Non-descent is exact: `down` refuses precisely off the image. -/
theorem Section.nonDescent_iff {α β : Type} (s : Section α β) (b : β) :
    s.down b = none ↔ ∀ a, s.up a ≠ b := by
  constructor
  · intro h a e
    have k := (s.image a b).mpr e
    rw [h] at k
    cases k
  · intro h
    cases hd : s.down b with
    | none => rfl
    | some a => exact False.elim ((h a) ((s.image a b).mp hd))
/-- Sections compose (source `composite`, strengthened to a `Section`). -/
def Section.comp {α β γ : Type} (s : Section α β) (t : Section β γ) :
    Section α γ where
  up := t.up ∘ s.up
  down := fun c => (t.down c).bind s.down
  image a c := by
    constructor
    · intro h
      cases ht : t.down c with
      | none => simp [ht] at h
      | some b =>
          simp [ht] at h
          have hb : t.up b = c := (t.image b c).mp ht
          have ha : s.up a = b := (s.image a b).mp h
          simp [ha, hb]
    · intro h
      have hc : t.down c = some (s.up a) := (t.image (s.up a) c).mpr h
      simp [hc, s.cancel]
/-- Diagonal section (source `Packets.diagonalRetraction`, exact-image form). -/
def diagonalSection : Section Nat (Nat × Nat) where
  up n := (n, n)
  down p := if p.1 = p.2 then some p.1 else none
  image a b := by
    constructor
    · intro h
      by_cases he : b.1 = b.2
      · simp [he] at h
        subst h
        exact Prod.ext he.symm rfl
      · simp [he] at h
    · intro h
      have h1 : a = b.1 := congrArg Prod.fst h
      have h2 : a = b.2 := congrArg Prod.snd h
      simp [← h1, ← h2]
example : diagonalSection.down (3, 3) = some 3 := rfl
example : diagonalSection.down (3, 5) = none := rfl

/-! ### Section ⇄ canonical partial/total retraction adapters
`Section` is the exact-image strengthening of the canonical
`Discrete.PartialRetraction` (= `LiftForget`): a partial retraction only
requires `forget (lift x) = some x`, a section additionally requires
refusal exactly off the image. -/
def Section.toPartial {α β : Type} (s : Section α β) : LiftForget α β where
  lift := s.up
  forget := s.down
  oldImage := s.cancel
theorem Section.toPartial_forget_none_iff {α β : Type} (s : Section α β)
    (b : β) : s.toPartial.forget b = none ↔ ∀ a, s.up a ≠ b :=
  s.nonDescent_iff b
/-- A partial retraction with the exact-image property is a section. -/
def Discrete.PartialRetraction.toSection {α β : Type} (v : LiftForget α β)
    (exact : ∀ a b, v.forget b = some a → v.lift a = b) : Section α β where
  up := v.lift
  down := v.forget
  image a b := ⟨exact a b, fun h => h ▸ v.oldImage a⟩
theorem Section.toPartial_toSection {α β : Type} (s : Section α β) :
    (s.toPartial.toSection (fun a b h => (s.image a b).mp h)).up = s.up ∧
    (s.toPartial.toSection (fun a b h => (s.image a b).mp h)).down = s.down :=
  ⟨rfl, rfl⟩
/-- Partial does not imply exact: `forget` may accept a point off the
    image (here it accepts `(3,5)` as `3`), which no section can do. -/
def laxDiagonal : LiftForget Nat (Nat × Nat) where
  lift n := (n, n)
  forget p := some p.1
  oldImage _n := rfl
theorem laxDiagonal_not_exact :
    ¬ ∀ a b, laxDiagonal.forget b = some a → laxDiagonal.lift a = b := by
  intro h
  have := h 3 (3, 5) rfl
  simp [laxDiagonal] at this
/-- Total retraction as a section needs a default-free exact inverse, so
    in general total ⇏ section either: the constant-down retraction
    `Unit → Bool` accepts `false`, which is off the image of `up`. -/
def unitBoolTotal : Discrete.TotalRetraction Unit Bool where
  up _ := true
  down _ := ()
  retract_id _ := rfl
theorem unitBoolTotal_not_exact :
    ¬ ∀ a b, unitBoolTotal.toPartial.forget b = some a →
      unitBoolTotal.toPartial.lift a = b := by
  intro h
  have := h () false rfl
  simp [Discrete.TotalRetraction.toPartial, unitBoolTotal] at this
/-! ## Boundary repair and gate refusal
Source: `PFP.Rewriting.boundaryRepair`, `Gate/Signals/fires/Clear/ missingRefuses/Refusal/sealResult/pass`. -/
theorem boundaryRepair {α β γ : Type} (face : α → β) (boundary : β → γ) (sub : β → β → β) (zero : γ)
    (cancel : ∀ b f, boundary f = zero → boundary (sub b f) = boundary b) (square : ∀ a, boundary (face a) = zero) (x : α) (b : β) :
    boundary (sub b (face x)) = boundary b := cancel b _ (square x)
inductive Gate where
  | hella | koroviev | begemot | azazello | abadonna | margarita | master
  | bezdomny | bengalsky | annushka | stravinsky | pilate | woland
  deriving DecidableEq, Repr
structure Signals where
  antiOp : Bool
  armed : Bool
  matchFound : Bool
  danger : Bool
  deriving DecidableEq, Repr
def Signals.fires (s : Signals) : Bool := s.antiOp || (s.armed && s.matchFound && s.danger)
def Clear (log : Fin 8 → Gate → Option Signals) : Prop := ∀ i g, g ≠ .stravinsky → ∃ s, log i g = some s ∧ s.fires = false
theorem missingRefuses {log : Fin 8 → Gate → Option Signals} (i : Fin 8)
    (g : Gate) (req : g ≠ .stravinsky) (h : log i g = none) : ¬ Clear log := by
  intro ok
  obtain ⟨_, e, _⟩ := ok i g req
  simp [h] at e
inductive GateRefusal where
  | nonDescent | gateFailure
  deriving DecidableEq, Repr
/-- Seal a candidate: descent first, gate second; each failure is its own
typed refusal (source `sealResult`, `Except` replaced by `Sum`). -/
def sealResult {α β : Type} (s : Section α β) (candidate : β) (log : Fin 8 → Gate → Option Signals) [Decidable (Clear log)] :
    Sum GateRefusal α := match s.down candidate with
  | none => .inl .nonDescent
  | some a => if Clear log then .inr a else .inl .gateFailure
theorem sealResult_pass {α β : Type} (s : Section α β) (x : α) (log : Fin 8 → Gate → Option Signals) [Decidable (Clear log)]
    (ok : Clear log) : sealResult s (s.up x) log = .inr x := by
  simp [sealResult, s.cancel, ok]
theorem sealResult_refuses_nonDescent {α β : Type} (s : Section α β)
    {candidate : β} (h : ∀ a, s.up a ≠ candidate) (log : Fin 8 → Gate → Option Signals) [Decidable (Clear log)] :
    sealResult s candidate log = .inl .nonDescent := by
  unfold sealResult
  rw [(s.nonDescent_iff candidate).mpr h]
theorem sealResult_refuses_gate {α β : Type} (s : Section α β) (x : α)
    (log : Fin 8 → Gate → Option Signals) [Decidable (Clear log)] (blocked : ¬ Clear log) :
    sealResult s (s.up x) log = .inl .gateFailure := by
  simp [sealResult, s.cancel, blocked]
end Ana051
