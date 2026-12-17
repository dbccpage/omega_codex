import DiscreteStructures

/-!
# ANA-051 core spine, slice 2, module 1: SymbolGame Lean core only; no imports. Namespace `Ana051`.
Mined source declarations (attachments, cited per section): `SymbolGame.Glyph/glyphUniverse/glyph_universe_count/glyph_universe_nodup/
glyph_universe_complete/glyphChar/parseGlyph/parseGlyph_roundtrip/render/parse/
parse_render/raw_angle_parses_without_balancing`, `SymbolGame.Packets.Packet/
encode`, `SymbolGame.LiftForget/old_image_law/lift_injective`, `SymbolGame.Packets.diagonalRetraction`,
`PFP.Rewriting.Same/forcedLift/quiescent`, `PFP.Rewriting.Refusal`. Adaptations are noted where they occur. AuthorityEffect: None. -/
namespace Ana051
/-! ## G38 alphabet
Source: `SymbolGame.Glyph` (10 digits, 26 capitals, `<`, `>`; no `=` glyph),
`glyphUniverse`, `glyphChar`, `parseGlyph`, `render`, `parse`. -/
inductive Glyph where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9
  | A | B | C | D | E | F | G | H | I | J | K | L | M
  | N | O | P | Q | R | S | T | U | V | W | X | Y | Z
  | leftAngle | rightAngle
  deriving DecidableEq, Repr
abbrev Inscription := List Glyph
def glyphUniverse : List Glyph := [.d0, .d1, .d2, .d3, .d4, .d5, .d6, .d7, .d8, .d9,
   .A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L, .M, .N, .O, .P, .Q, .R, .S, .T, .U, .V, .W, .X, .Y, .Z, .leftAngle, .rightAngle]
theorem glyph_universe_count : glyphUniverse.length = 38 := rfl
theorem glyph_universe_nodup : glyphUniverse.Nodup := by decide
theorem glyph_universe_complete (g : Glyph) : g ∈ glyphUniverse := by
  cases g <;> decide
/-- Glyph classes: payload (digit/letter) versus angle. -/
inductive GlyphClass where | digit | letter | angle
  deriving DecidableEq, Repr
def classify : Glyph → GlyphClass
  | .d0 | .d1 | .d2 | .d3 | .d4 | .d5 | .d6 | .d7 | .d8 | .d9 => .digit
  | .leftAngle | .rightAngle => .angle
  | _ => .letter
theorem classify_cases (g : Glyph) :
    classify g = .digit ∨ classify g = .letter ∨ classify g = .angle := by
  cases g <;> simp [classify]
def glyphChar : Glyph → Char
  | .d0 => '0' | .d1 => '1' | .d2 => '2' | .d3 => '3' | .d4 => '4'
  | .d5 => '5' | .d6 => '6' | .d7 => '7' | .d8 => '8' | .d9 => '9'
  | .A => 'A' | .B => 'B' | .C => 'C' | .D => 'D' | .E => 'E'
  | .F => 'F' | .G => 'G' | .H => 'H' | .I => 'I' | .J => 'J'
  | .K => 'K' | .L => 'L' | .M => 'M' | .N => 'N' | .O => 'O'
  | .P => 'P' | .Q => 'Q' | .R => 'R' | .S => 'S' | .T => 'T'
  | .U => 'U' | .V => 'V' | .W => 'W' | .X => 'X' | .Y => 'Y'
  | .Z => 'Z' | .leftAngle => '<' | .rightAngle => '>'
/-- Decidable G38 membership for raw characters. -/
def isG38Char (c : Char) : Bool := glyphUniverse.any (fun g => glyphChar g == c)
theorem isG38Char_cases :
    isG38Char '0' = true ∧ isG38Char 'Z' = true ∧ isG38Char '<' = true ∧
    isG38Char '>' = true ∧ isG38Char 'a' = false ∧ isG38Char '=' = false := by decide
def parseGlyph (c : Char) : Option Glyph := glyphUniverse.find? (fun g => glyphChar g == c)
theorem parseGlyph_roundtrip (g : Glyph) : parseGlyph (glyphChar g) = some g := by
  cases g <;> decide
theorem parseGlyph_some_isG38 {c : Char} {g : Glyph} (h : parseGlyph c = some g) :
    isG38Char c = true ∧ glyphChar g = c := by
  have hmem : g ∈ glyphUniverse := glyph_universe_complete g
  have hcond : glyphChar g = c := by
    have := List.find?_some h
    simpa using this
  constructor
  · unfold isG38Char
    rw [List.any_eq_true]
    exact ⟨g, hmem, by simp [hcond]⟩
  · exact hcond
def render (w : Inscription) : String := String.ofList (w.map glyphChar)
def parse (wire : String) : Option Inscription := wire.toList.mapM parseGlyph
theorem parse_render (w : Inscription) : parse (render w) = some w := by
  unfold parse render
  rw [String.toList_ofList]
  induction w with
  | nil => rfl
  | cons g rest ih => simp [List.mapM_cons, parseGlyph_roundtrip, ih]
/-! ## Raw strings versus grammatical expressions; typed packets
Source: `SymbolGame.raw_angle_parses_without_balancing` (raw G38 accepts an
unmatched angle) and `SymbolGame.Packets.Packet/encode` (strict packet: `<>`,
nonempty payload, or nonempty child list, wrapped in angles). Adaptation: the
mutual `Packet/Children` is flattened to `app (first) (rest)`; payload glyphs
are glyphs carrying a non-angle class proof instead of `Fin 36` indices. -/
/-- A raw string is uninterpreted wire text; parsing it only checks G38. -/
abbrev RawString := String
mutual
  inductive Packet where
    | ground
    | atom (first : Glyph) (rest : List Glyph) (payload : ∀ g ∈ first :: rest, classify g ≠ .angle)
    | composite (children : Children)
  inductive Children where
    | one (packet : Packet)
    | more (packet : Packet) (rest : Children)
end
mutual
  def Packet.encode : Packet → Inscription
    | .ground => [.leftAngle, .rightAngle]
    | .atom first rest _ => [.leftAngle, first] ++ rest ++ [.rightAngle]
    | .composite children => [.leftAngle] ++ children.encode ++ [.rightAngle]
  def Children.encode : Children → Inscription
    | .one packet => packet.encode
    | .more packet rest => packet.encode ++ rest.encode
end
theorem Packet.encode_length_ge_two (p : Packet) : 2 ≤ p.encode.length := by
  cases p with
  | ground => decide
  | atom first rest _ => simp [Packet.encode]
  | composite children =>
      have h : 1 ≤ children.encode.length := by
        cases children with
        | one q =>
            have := Packet.encode_length_ge_two q
            simp [Children.encode]; omega
        | more q rest =>
            have := Packet.encode_length_ge_two q
            simp [Children.encode]; omega
      simp [Packet.encode]
/-- Grammatical = in the image of packet encoding. Raw G38 alone is weaker. -/
def Grammatical (w : Inscription) : Prop := ∃ p : Packet, p.encode = w
theorem raw_angle_parses_without_balancing : parse "<" = some [.leftAngle] := by decide
theorem raw_angle_not_grammatical : ¬ Grammatical [.leftAngle] := by
  rintro ⟨p, hp⟩
  have h := Packet.encode_length_ge_two p
  rw [hp] at h
  simp at h
example : render Packet.ground.encode = "<>" := rfl
/-- A typed packet: a packet together with the inscription it is claimed to realize, and the checked equality. -/
structure TypedPacket where
  packet : Packet
  inscription : Inscription
  realizes : packet.encode = inscription
theorem TypedPacket.grammatical (t : TypedPacket) : Grammatical t.inscription := ⟨t.packet, t.realizes⟩
/-! ## Admission / refusal sum
Source: `PFP.Rewriting.Refusal` (noCarrier/ambiguous/unresolved/nonDescent/
gateFailure) and the SymbolGame header discipline: a proposal supplies a
candidate, replay checks it. Fence: admission here checks a supplied candidate packet against raw wire text; it is not a packet parser. -/
inductive Refusal where
  | notG38 | notGrammatical | nonDescent | gateFailure
  deriving DecidableEq, Repr
/-- Admission is a sum: admitted value or typed refusal, never a default. -/
inductive Admission (α : Type) where
  | admitted (value : α)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr
/-- Check a candidate packet against raw wire text. -/
def admitCandidate (candidate : Packet) (wire : RawString) : Admission TypedPacket := match parse wire with
  | none => .refused .notG38
  | some w =>
      if hw : candidate.encode = w then .admitted ⟨candidate, w, hw⟩
      else .refused .notGrammatical
theorem admitCandidate_sound {candidate : Packet} {wire : RawString}
    {t : TypedPacket} (h : admitCandidate candidate wire = .admitted t) :
    parse wire = some t.inscription ∧ Grammatical t.inscription := by
  unfold admitCandidate at h
  split at h
  · cases h
  · rename_i w hw
    split at h
    · rename_i henc
      injection h with h
      subst h
      exact ⟨hw, ⟨candidate, henc⟩⟩
    · cases h
theorem admitCandidate_refuses_nonG38 {candidate : Packet} {wire : RawString} (h : parse wire = none) :
    admitCandidate candidate wire = .refused .notG38 := by
  unfold admitCandidate
  rw [h]
example : admitCandidate .ground "<>" = .admitted ⟨.ground, [.leftAngle, .rightAngle], rfl⟩ := rfl
example : admitCandidate .ground "<" = .refused .notGrammatical := rfl
example : admitCandidate .ground "a" = .refused .notG38 := admitCandidate_refuses_nonG38 (by decide)
/-! ## Witnessed distinction and presentation-relative equivalence
Source: `PFP.Rewriting.Same/forcedLift/quiescent`. Sameness is relative to a
declared list of tests (the presentation); a distinction is a named test that separates. -/
def SameUnder {α β : Type} (tests : List (α → β)) (a b : α) : Prop := ∀ f ∈ tests, f a = f b
theorem sameUnder_nil {α β : Type} (a b : α) :
    SameUnder ([] : List (α → β)) a b := fun f hf => by cases hf
theorem sameUnder_refl {α β : Type} (tests : List (α → β)) (a : α) :
    SameUnder tests a a := fun _ _ => rfl
theorem sameUnder_symm {α β : Type} {tests : List (α → β)} {a b : α}
    (h : SameUnder tests a b) : SameUnder tests b a := fun f hf => (h f hf).symm
theorem sameUnder_trans {α β : Type} {tests : List (α → β)} {a b c : α} (h₁ : SameUnder tests a b) (h₂ : SameUnder tests b c) :
    SameUnder tests a c := fun f hf => (h₁ f hf).trans (h₂ f hf)
/-- Adding tests only refines the equivalence. -/
theorem sameUnder_mono {α β : Type} {tests tests' : List (α → β)} {a b : α} (hsub : ∀ f ∈ tests, f ∈ tests') (h : SameUnder tests' a b) :
    SameUnder tests a b := fun f hf => h f (hsub f hf)
/-- A witnessed distinction: two points and a test that separates them. -/
structure Distinction (α β : Type) where
  left : α
  right : α
  test : α → β
  separates : test left ≠ test right
theorem Distinction.points_ne {α β : Type} (d : Distinction α β) :
    d.left ≠ d.right := fun h => d.separates (by rw [h])
theorem Distinction.not_sameUnder {α β : Type} (d : Distinction α β)
    {tests : List (α → β)} (hmem : d.test ∈ tests) : ¬ SameUnder tests d.left d.right := fun h => d.separates (h d.test hmem)
/-- Presentation-relativity, concretely: parity identifies 0 and 2, identity distinguishes them. Neither verdict is presentation-free. -/
example : SameUnder [fun n : Nat => n % 2] 0 2 := by
  intro f hf
  simp at hf
  rw [hf]
example : ¬ SameUnder [fun n : Nat => n] 0 2 := by
  intro h
  have := h (fun n : Nat => n) (by simp)
  simp at this
/-! ## Lift / forget, retraction, non-descent
Source: `SymbolGame.LiftForget/old_image_law/lift_injective`, `SymbolGame.Packets.diagonalRetraction/ExactDown/exact_down_iff_image`,
`SymbolGame.canonical/canonical_idempotent`. -/
/-- Canonical partial retraction / lift-forget: an abbreviation for the
    single owner `Discrete.PartialRetraction`, not a second definition. -/
abbrev LiftForget (Old Extended : Type) := Discrete.PartialRetraction Old Extended
theorem old_image_law {Old Extended : Type} (v : LiftForget Old Extended) (x : Old) : v.forget (v.lift x) = some x := v.oldImage x
theorem lift_injective {Old Extended : Type} (v : LiftForget Old Extended)
    {x y : Old} (h : v.lift x = v.lift y) : x = y :=
  Discrete.PartialRetraction.lift_injective v h
/-- Retraction onto the old image (canonical `PartialRetraction.retract`). -/
def LiftForget.retract {Old Extended : Type} (v : LiftForget Old Extended) (y : Extended) : Option Extended :=
  Discrete.PartialRetraction.retract v y
theorem LiftForget.retract_lift {Old Extended : Type} (v : LiftForget Old Extended) (x : Old) : v.retract (v.lift x) = some (v.lift x) :=
  Discrete.PartialRetraction.retract_lift v x
theorem LiftForget.retract_idempotent {Old Extended : Type} (v : LiftForget Old Extended) (y : Extended) :
    (v.retract y).bind v.retract = v.retract y :=
  Discrete.PartialRetraction.retract_idempotent v y
/-- Source `Packets.diagonalRetraction`: the canonical diagonal partial
    retraction owned by `DiscreteStructures`. -/
def diagonalRetraction : LiftForget Nat (Nat × Nat) := Discrete.diagonalPartial
/-- Non-descent counterexample: `(3, 5)` is not in the diagonal image, and forgetting it refuses (`none`) rather than inventing a value. -/
theorem diagonal_nonDescent :
    diagonalRetraction.forget (3, 5) = none ∧ ∀ n : Nat, diagonalRetraction.lift n ≠ (3, 5) := by
  constructor
  · decide
  · intro n h
    have h1 : n = 3 := congrArg Prod.fst h
    have h2 : n = 5 := congrArg Prod.snd h
    omega
/-- The diagonal is partial, not total: no total retraction adapts to it
    (canonical statement in `DiscreteStructures`). -/
theorem diagonal_not_total :
    ¬ ∃ r : Discrete.TotalRetraction Nat (Nat × Nat), r.toPartial = diagonalRetraction :=
  Discrete.diagonalPartial_not_total
end Ana051
