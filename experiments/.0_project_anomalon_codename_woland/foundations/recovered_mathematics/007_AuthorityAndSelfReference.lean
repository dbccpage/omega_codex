import Init

/-!
# 007 — Mathematical authority and self-reference

Recovered from `foundations_v3.1.md`: FL043 (elementary diagonal without
exponentials), FL047 (uncurried Lawvere with weak point-surjectivity,
empty cases, and the converse counterexample CM-L027), FL046 (no
downstream evaluator repairs a fixed-report collision), and
`foundations_v2.md` Investigation 016 (F308: the polarity Galois
connection behind obstruction certificates).

Status: PROVED.  The diagonal core is constructive.

AuthorityEffect: None.
-/

namespace Anomalon.Recovered

/-! ## FL043 — the elementary diagonal -/

/-- **FL043**: for any total `e : A → A → Y` and fixed-point-free `t`,
the diagonal modification `g a = t (e a a)` differs from `e a a` at every
`a`, hence from every row of `e` — no function space needed. -/
theorem fl043_diagonal {A Y : Type} (e : A → A → Y) (t : Y → Y)
    (htff : ∀ y, t y ≠ y) (a : A) : t (e a a) ≠ e a a :=
  htff (e a a)

theorem fl043_not_in_family {A Y : Type} (e : A → A → Y) (t : Y → Y)
    (htff : ∀ y, t y ≠ y) (a : A) :
    ∃ b, t (e b b) ≠ e a b :=
  ⟨a, fl043_diagonal e t htff a⟩

/-! ## FL047 — Lawvere via weak point-surjectivity -/

/-- Weak point-surjectivity: every function `A → Y` is a row of `e`. -/
def WeakPointSurj {A Y : Type} (e : A → A → Y) : Prop :=
  ∀ f : A → Y, ∃ a, ∀ b, e a b = f b

/-- **FL47 (Lawvere, uncurried)**: weakly point-surjective `e` forces
every endomap `t : Y → Y` to have a fixed point. -/
theorem fl047_lawvere {A Y : Type} (e : A → A → Y)
    (hwps : WeakPointSurj e) (t : Y → Y) : ∃ y, t y = y := by
  by_cases htff : ∀ y, t y ≠ y
  · exfalso
    obtain ⟨a, ha⟩ := hwps (fun b => t (e b b))
    exact fl043_diagonal e t htff a (ha a).symm
  · exact Classical.byContradiction fun hno => htff (fun y hy => hno ⟨y, hy⟩)

/-- The pointwise order on `Bool` (`false ≤ true`). -/
def leB (a b : Bool) : Prop := a = false ∨ b = true

/-- Every monotone endomap of the two-point chain has a fixed point. -/
theorem monotone_bool_fixed_point (t : Bool → Bool)
    (hmono : ∀ a b, leB a b → leB (t a) (t b)) : ∃ y, t y = y := by
  by_cases h : t true = true
  · exact ⟨true, h⟩
  · have h1 : t true = false := by
      cases ht : t true with
      | false => rfl
      | true => exact absurd ht h
    have hb : leB (t false) (t true) := hmono false true (Or.inl rfl)
    rw [h1] at hb
    cases hb with
    | inl h2 => exact ⟨false, h2⟩
    | inr h2 => exact Bool.noConfusion h2

/-- **FL47 / CM-L027 (converse fails)**: every monotone endomap of the
two-point chain has a fixed point, yet the evaluation
`e (a) (b) = false` is not weakly point-surjective (it misses
`const true`) — absence of fixed-point-free endomaps does not produce a
diagonal surjection. -/
theorem fl047_converse_fails :
    (∀ t : Bool → Bool, (∀ a b, leB a b → leB (t a) (t b)) → ∃ y, t y = y) ∧
    ¬ WeakPointSurj (fun (_ : Bool) (_ : Bool) => false) := by
  refine ⟨monotone_bool_fixed_point, ?_⟩
  intro hwps
  obtain ⟨a, ha⟩ := hwps (fun _ => true)
  exact Bool.noConfusion (ha a)

/-! ## FL046 — no downstream evaluator repairs a collision -/

/-- **FL046**: any deterministic evaluator reading only the report is
constant on the report's fibers — a fixed-report collision can never be
separated by downstream processing. -/
theorem fl046_no_downstream_repair {X P V : Type} (p : X → P)
    (v : P → V) (x y : X) (h : p x = p y) : v (p x) = v (p y) :=
  congrArg v h

/-! ## F308 — the polarity Galois connection -/

variable {X W : Type}

/-- The polar of an `X`-predicate (witness set). -/
def polar (C : X → W → Prop) (A : X → Prop) : W → Prop :=
  fun w => ∀ x, A x → C x w

/-- The dual of a `W`-predicate. -/
def dual (C : X → W → Prop) (B : W → Prop) : X → Prop :=
  fun x => ∀ w, B w → C x w

/-- **F308 (Galois)**: `B ⊆ Aᵖ` iff `A ⊆ Bᵛ` — constructive (pure
currying). -/
theorem polarity_galois (C : X → W → Prop) (A : X → Prop) (B : W → Prop) :
    (∀ w, B w → polar C A w) ↔ (∀ x, A x → dual C B x) := by
  constructor
  · intro h x hAx w hBw
    exact h w hBw x hAx
  · intro h w hBw x hAx
    exact h x hAx w hBw

/-- **F308 (extensivity, both sides)**: `A ⊆ Aᵖᵛ`. -/
theorem polarity_extensive (C : X → W → Prop) (A : X → Prop) (x : X)
    (hAx : A x) : dual C (polar C A) x :=
  fun w hAw => hAw x hAx

theorem polarity_wextensive (C : X → W → Prop) (B : W → Prop) (w : W)
    (hBw : B w) : polar C (dual C B) w :=
  fun x hDx => hDx w hBw

theorem polarity_antitone (C : X → W → Prop) (A A' : X → Prop)
    (h : ∀ x, A x → A' x) (w : W) : polar C A' w → polar C A w :=
  fun h' x hAx => h' x (h x hAx)

/-- **F308 (idempotence)**: the triple polar equals the polar — `⊥⊥` is
a closure operator on both sides. -/
theorem polarity_triple (C : X → W → Prop) (A : X → Prop) (w : W) :
    polar C (dual C (polar C A)) w ↔ polar C A w := by
  constructor
  · intro h
    exact polarity_antitone C A (dual C (polar C A))
      (polarity_extensive C A) w h
  · intro h
    exact polarity_wextensive C (polar C A) w h

end Anomalon.Recovered

#print axioms Anomalon.Recovered.fl043_diagonal
#print axioms Anomalon.Recovered.fl047_lawvere
#print axioms Anomalon.Recovered.fl047_converse_fails
#print axioms Anomalon.Recovered.fl046_no_downstream_repair
#print axioms Anomalon.Recovered.polarity_galois
#print axioms Anomalon.Recovered.polarity_extensive
#print axioms Anomalon.Recovered.polarity_triple
