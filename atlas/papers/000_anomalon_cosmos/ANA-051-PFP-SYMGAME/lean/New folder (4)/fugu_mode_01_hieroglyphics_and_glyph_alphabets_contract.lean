/-!
  Mode 01 — Hieroglyphics & Glyph Alphabets
  Cluster I: Carrier & Representation
  Core mechanism: a declared DDC alphabet {E, R, C, I, Λ, D, M, T} of typed
  state transitions, written on a DDC tape (a discrete character string).
  Reference: 000_the_symbol_game_introduction
-/

/-! ## The declared DDC alphabet Σ_k -/

/-- The eight letters of the DDC alphabet, each representing a typed state
    transition. -/
inductive DDCGlyph : Type where
  | E : DDCGlyph
  | R : DDCGlyph
  | C : DDCGlyph
  | I : DDCGlyph
  | Λ : DDCGlyph
  | D : DDCGlyph
  | M : DDCGlyph
  | T : DDCGlyph
deriving DecidableEq

/-- Membership test against the declared alphabet Σ_k. -/
def registered : DDCGlyph → Bool
  | .E | .R | .C | .I | .Λ | .D | .M | .T => true

/-- A glyph is registered when it belongs to the declared alphabet Σ_k. -/
def Registered (g : DDCGlyph) : Prop := registered g = true

/-- The declared alphabet Σ_k, presented as a finite initialized list. -/
def declaredAlphabet : List DDCGlyph :=
  [.E, .R, .C, .I, .Λ, .D, .M, .T]

/-- Σ_k is finite: exactly eight letters. -/
theorem alphabet_has_eight_letters : declaredAlphabet.length = 8 := rfl

/-- Every letter of the DDC alphabet is registered. -/
theorem all_glyphs_registered (g : DDCGlyph) : Registered g := by
  cases g <;> rfl

/-- Σ_k is initialized: every glyph of the DDC alphabet is declared. -/
theorem declared_alphabet_initialized (g : DDCGlyph) : g ∈ declaredAlphabet := by
  cases g with
  | E => exact List.Mem.head _
  | R => exact List.Mem.tail _ (List.Mem.head _)
  | C => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | I => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | Λ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.head _))))
  | D => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.head _)))))
  | M => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | T => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.head _)))))))

theorem registered_iff_declared (g : DDCGlyph) :
    Registered g ↔ g ∈ declaredAlphabet :=
  ⟨fun _ => declared_alphabet_initialized g, fun _ => all_glyphs_registered g⟩

/-! ## Substrate: the DDC tape -/

/-- The substrate of mode 01: the DDC tape, a discrete character string. -/
def DDCTape : Type := List DDCGlyph

/-! ## Emissions, glyph profiles and failure modes -/

/-- What a player may emit in a turn: a glyph, or (illegally) prose. -/
inductive Emission : Type where
  | glyph : DDCGlyph → Emission
  | prose : String → Emission

/-- Expressions must conform strictly to the selected glyph profile, with no
    additional explanatory prose. -/
def ConformsToProfile : Emission → Prop
  | .glyph g => Registered g
  | .prose _ => False

/-- The failure modes of mode 01. -/
inductive FailureMode : Emission → Prop where
  /-- Unregistered glyph emission. -/
  | unregistered (g : DDCGlyph) (h : ¬ Registered g) : FailureMode (.glyph g)
  /-- Non-conforming tokens or explanatory prose outside the selected profile. -/
  | nonConforming (t : String) : FailureMode (.prose t)
  /-- Syntax boundary breach. -/
  | syntaxBreach (g : DDCGlyph) (h : ¬ ConformsToProfile (.glyph g)) :
      FailureMode (.glyph g)

/-- Any explanatory prose outside the selected profile is a failure mode. -/
theorem prose_is_always_a_failure (t : String) : FailureMode (Emission.prose t) :=
  FailureMode.nonConforming t

/-- A registered glyph never triggers a failure mode. -/
theorem registered_glyphs_never_fail (g : DDCGlyph) (h : Registered g) :
    ¬ FailureMode (Emission.glyph g) := by
  intro fm
  cases fm with
  | unregistered g' hg => exact hg h
  | syntaxBreach g' hg => exact hg h

/-! ## Turn rules -/

/-- Rule: every turn must emit exactly one valid glyph, or a valid sequence
    of glyphs, from the declared alphabet. -/
def ValidEmission (gs : List DDCGlyph) : Prop :=
  gs ≠ [] ∧ ∀ g ∈ gs, Registered g

/-- A single registered glyph is a valid emission. -/
theorem single_glyph_emission_valid (g : DDCGlyph) : ValidEmission [g] :=
  ⟨List.cons_ne_nil g [], fun g' _ => all_glyphs_registered g'⟩

/-- Every glyph of a valid emission passes the registration check. -/
theorem valid_emission_all_registered {gs : List DDCGlyph}
    (h : ValidEmission gs) : gs.all registered = true :=
  List.all_eq_true.mpr h.2

/-! ## The DDC eight-letter state machine -/

/-- A typed state transition system over the eight DDC letters. -/
structure DDCSystem (S : Type) where
  /-- The bound initial carrier state. -/
  init : S
  /-- Typed transitions: a step from `s` to `s'` consuming glyph `g`. -/
  step : S → DDCGlyph → S → Prop

/-- Replay of every admitted step: a certified transition trace. -/
inductive Replay {S : Type} (sys : DDCSystem S) : S → List DDCGlyph → S → Prop where
  | refl (s : S) : Replay sys s [] s
  | cons {s s' t : S} {g : DDCGlyph} {gs : List DDCGlyph}
      (h : sys.step s g s') (r : Replay sys s' gs t) :
      Replay sys s (g :: gs) t

/-- Rule: transitions obey the DDC eight-letter state machine; in particular
    every transition consumes a glyph of the declared alphabet. -/
theorem transitions_use_declared_alphabet {S : Type} {sys : DDCSystem S}
    {s s' : S} {g : DDCGlyph} (_ : sys.step s g s') :
    g ∈ declaredAlphabet :=
  declared_alphabet_initialized g

/-- A verified state-transition trace: a tape string together with the full
    replay of every admitted step and its witnesses. -/
structure VerifiedTrace {S : Type} (sys : DDCSystem S) (gs : List DDCGlyph) where
  start : S
  finish : S
  replay : Replay sys start gs finish
  witnesses : ∀ g ∈ gs, Registered g

/-! ## Terminal policy and the winning condition -/

/-- The declared terminal policy of mode 01. -/
structure TerminalPolicy (S : Type) where
  isSealed : S → Prop
  isExact : S → Prop
  isClosed : S → Prop

/-- A state is adequate when it is exact or closed. -/
def Adequate {S : Type} (p : TerminalPolicy S) (s : S) : Prop :=
  p.isExact s ∨ p.isClosed s

/-- M is a valid typed-refusal outcome. -/
def TypedRefusal {S : Type} (sys : DDCSystem S) (s : S) : Prop :=
  ∃ s', sys.step s .M s'

/-- Winning condition: replay every admitted step and its witnesses; T seals
    an adequate exact or closed state under the declared terminal policy, or
    M is a valid typed-refusal outcome. -/
inductive Winning {S : Type} (sys : DDCSystem S) (p : TerminalPolicy S)
    (s t : S) (gs : List DDCGlyph) : Prop where
  /-- T seals an adequate exact or closed state. -/
  | sealed (r : Replay sys s gs t) (w : ∀ g ∈ gs, Registered g)
      (stepT : sys.step t .T t) (adequate : Adequate p t) :
      Winning sys p s t gs
  /-- M is a valid typed-refusal outcome. -/
  | refused (r : Replay sys s gs t) (w : ∀ g ∈ gs, Registered g)
      (refusal : TypedRefusal sys t) :
      Winning sys p s t gs

/-- A winning trace yields a verified state-transition trace. -/
theorem winning_implies_verified_trace {S : Type} {sys : DDCSystem S}
    {p : TerminalPolicy S} {s t : S} {gs : List DDCGlyph}
    (h : Winning sys p s t gs) : Nonempty (VerifiedTrace sys gs) := by
  cases h with
  | sealed r w stepT adequate => exact ⟨⟨s, t, r, w⟩⟩
  | refused r w refusal => exact ⟨⟨s, t, r, w⟩⟩

/-- A tape string alone is not a verified state transition trace: without the
    replay of every admitted step and its witnesses, the bare string verifies
    nothing. -/
theorem tape_alone_is_not_a_verified_trace {S : Type} {sys : DDCSystem S}
    (gs : List DDCGlyph) (h : ∀ s t : S, ¬ Replay sys s gs t) :
    ¬ Nonempty (VerifiedTrace sys gs) :=
  fun ⟨vt⟩ => h vt.start vt.finish vt.replay

/-! ## Entry preconditions -/

/-- Entry preconditions for mode 01: the declared alphabet Σ_k must be finite
    and initialized, and the initial carrier state must be bound. -/
structure EntryPreconditions (S : Type) (sys : DDCSystem S) : Prop where
  /-- Σ_k is finite (exactly eight glyphs) and initialized (complete). -/
  alphabet_finite : declaredAlphabet.length = 8 ∧ ∀ g, g ∈ declaredAlphabet
  /-- The initial carrier state is bound. -/
  initial_bound : ∃ s₀ : S, s₀ = sys.init

/-- The declared alphabet together with any DDC system satisfies the entry
    preconditions of mode 01. -/
theorem entry_preconditions_hold (S : Type) (sys : DDCSystem S) :
    EntryPreconditions S sys where
  alphabet_finite := ⟨rfl, declared_alphabet_initialized⟩
  initial_bound := ⟨sys.init, rfl⟩

/-! ## The verifier contract -/

/-- Verifier responses: an admission carries the verified witness; anything
    else is rejected. -/
inductive VerifierResponse (W : Type) where
  | admitted (w : W) : VerifierResponse W
  | rejected : VerifierResponse W

/-- The mode-01 verifier: an exact glyph matcher over the declared alphabet. -/
def verifyTape (expected emitted : List DDCGlyph) :
    VerifierResponse (List DDCGlyph) :=
  if emitted = expected ∧ emitted.all registered = true then
    VerifierResponse.admitted emitted
  else
    VerifierResponse.rejected

/-- Verifier contract: fail closed. Anything that is not an exact match of
    registered glyphs is rejected. -/
theorem verifier_fail_closed (expected emitted : List DDCGlyph)
    (h : ¬ (emitted = expected ∧ emitted.all registered = true)) :
    verifyTape expected emitted = VerifierResponse.rejected := by
  unfold verifyTape
  rw [if_neg h]

/-- The verifier admits only exact matches of registered glyphs. -/
theorem verifier_admits_only_exact (expected emitted : List DDCGlyph)
    {w : List DDCGlyph}
    (h : verifyTape expected emitted = VerifierResponse.admitted w) :
    emitted = expected ∧ emitted.all registered = true := by
  unfold verifyTape at h
  split at h
  · injection h with _
    assumption
  · exact VerifierResponse.noConfusion h

/-! ## Mode-01 context -/

/-- A fully declared mode-01 context: state machine plus terminal policy. -/
structure Mode01Context (S : Type) where
  system : DDCSystem S
  policy : TerminalPolicy S

/-- The verifier of mode 01 is the exact glyph matcher. -/
def mode01Verifier : List DDCGlyph → List DDCGlyph →
    VerifierResponse (List DDCGlyph) :=
  verifyTape

/-! ## Claims whose proofs are not supplied -/

/-- Existence of a winning trace under the declared terminal policy.
    (Proof not supplied.) -/
theorem exists_winning_trace (S : Type) (sys : DDCSystem S)
    (p : TerminalPolicy S) :
    ∃ (gs : List DDCGlyph) (s t : S), Winning sys p s t gs := sorry

/-- Every T-sealed winning trace ends in an adequate (exact or closed) state
    under the declared terminal policy. (Proof not supplied.) -/
theorem sealed_winning_is_adequate {S : Type} {sys : DDCSystem S}
    {p : TerminalPolicy S} {s t : S} {gs : List DDCGlyph}
    (h : Winning sys p s t gs) (hstep : sys.step t .T t) :
    Adequate p t := sorry

/-! ## Mode metadata -/

def mode01Id : Nat := 1
def mode01Name : String := "Hieroglyphics & Glyph Alphabets"
def mode01Cluster : String := "Cluster I: Carrier & Representation"
def mode01AuthorityEffect : String := "None"
def mode01Substrate : String := "DDC tape, discrete character string"
def mode01PaperReference : String := "000_the_symbol_game_introduction"
def mode01VerifierType : String := "exact_glyph_matcher"
def mode01FailClosed : Bool := true
