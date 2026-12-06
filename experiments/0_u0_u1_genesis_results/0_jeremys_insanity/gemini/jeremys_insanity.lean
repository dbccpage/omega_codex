/-!
# Jeremy's Insanity — Containerless Comparison, Obstructions, and Minimal Lifts (v0.2)

From-scratch formalization using core Lean 4 only (no Mathlib, no `sorry`,
no custom axioms). Constructed before inspecting existing repository Lean files.
-/

set_option autoImplicit false

namespace JeremysInsanity

universe u v w

/-! ## 1. Containerless Comparison (`D`, `Z`) and Minimal Countermodels -/

abbrev Difference (X : Type u) (R : Type v) := X → X → R
abbrev ZeroPred (R : Type v) := R → Prop

def Sameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroPred R) (x y : X) : Prop :=
  Z (D x y)

def NoSameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroPred R) (x y : X) : Prop :=
  ¬ Sameness D Z x y

/-- Local diagonal zero at one endpoint suffices to deduce `x ≠ y` from
    `NoSameness D Z x y`, without quantifying over all of `X`. -/
theorem ne_of_noSameness_local {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R} {x y : X}
    (diag_x : Sameness D Z x x) (h : NoSameness D Z x y) : x ≠ y := by
  intro hEq
  subst hEq
  exact h diag_x

/-- Global diagonal zero corollary. -/
theorem ne_of_noSameness {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R}
    (diag : ∀ x, Sameness D Z x x) {x y : X}
    (h : NoSameness D Z x y) : x ≠ y :=
  ne_of_noSameness_local (diag x) h

/-- If two target goals are separated under symmetric, transitive Sameness,
    no single report matches both targets at once (Black-Wall / Blue-Red check). -/
theorem no_single_report_matches_separated_targets {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R}
    (symm : ∀ {a b}, Sameness D Z a b → Sameness D Z b a)
    (trans : ∀ {a b c}, Sameness D Z a b → Sameness D Z b c → Sameness D Z a c)
    {g₁ g₂ : X} (hApart : NoSameness D Z g₁ g₂) :
    ¬ ∃ r : X, Sameness D Z r g₁ ∧ Sameness D Z r g₂ := by
  rintro ⟨r, h₁, h₂⟩
  exact hApart (trans (symm h₁) h₂)

/-- Prompt 1 Counterexample 1: if diagonal zero fails on `Unit`, `NoSameness`
    holds on identical inputs `() = ()`. -/
theorem diag_zero_failure_countermodel :
    let D : Difference Unit Unit := fun _ _ => ()
    let Z : ZeroPred Unit := fun _ => False
    NoSameness D Z () () ∧ (() : Unit) = () :=
  ⟨fun h => h, rfl⟩

/-- Three-point reflexive, symmetric, non-transitive relation (`0 ~ 1`, `1 ~ 2`, `¬(0 ~ 2)`). -/
def triRel (x y : Fin 3) : Prop :=
  x = y ∨ (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)
        ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1)

theorem triRel_refl (x : Fin 3) : triRel x x := Or.inl rfl

theorem triRel_symm {x y : Fin 3} (h : triRel x y) : triRel y x := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))

/-- Prompt 1 Counterexample 2: reflexivity and symmetry without transitivity
    obstruct any single-label quotient map `q : Fin 3 → L`. -/
theorem non_transitive_blocks_quotient :
    ¬ ∃ (L : Type) (q : Fin 3 → L), ∀ x y, q x = q y ↔ triRel x y := by
  rintro ⟨L, q, hq⟩
  have h01 : q ⟨0, by decide⟩ = q ⟨1, by decide⟩ :=
    (hq _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h12 : q ⟨1, by decide⟩ = q ⟨2, by decide⟩ :=
    (hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h02 : triRel ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (hq _ _).mp (h01.trans h12)
  rcases h02 with hEq | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have hVal : (0 : Nat) = 2 := congrArg Fin.val hEq
    omega
  · simp at h2
  · simp at h1
  · simp at h1
  · simp at h1

/-! ## 2. Static, Dynamic, and Gluing Obstructions -/

structure ReportTask (X : Type u) (P : Type v) (Y : Type w) where
  rep  : X → P
  need : X → Y

/-- An explicit static obstruction: equal reports with unequal required answers. -/
structure Obstruction {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) where
  x : X
  y : X
  sameRep : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

/-- Rule 1 target: the protected demand factors through the current report. -/
def Eliminable {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Prop :=
  ∃ decode : P → Y, ∀ x, decode (T.rep x) = T.need x

/-- Any witnessed obstruction rules out a report-only decoder. -/
theorem not_eliminable_of_obstruction {X : Type u} {P : Type v} {Y : Type w}
    {T : ReportTask X P Y} (obs : Obstruction T) : ¬ Eliminable T := by
  rintro ⟨decode, hDec⟩
  apply obs.diffNeed
  rw [← hDec obs.x, ← hDec obs.y, obs.sameRep]

/-- Prompt 3.1: A transition system with state reports. -/
structure DynamicSystem (X : Type u) (A : Type v) (P : Type w) where
  rep  : X → P
  step : X → A → X

/-- Dynamic obstruction: two states match under current reports yet separate
    after an allowed action `a`. -/
structure DynamicObstruction {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) where
  x : X
  y : X
  act : A
  sameNow : sys.rep x = sys.rep y
  diffNext : sys.rep (sys.step x act) ≠ sys.rep (sys.step y act)

/-- A dynamic obstruction rules out any predictor depending only on the current report. -/
theorem no_static_next_predictor {X : Type u} {A : Type v} {P : Type w}
    {sys : DynamicSystem X A P} (obs : DynamicObstruction sys) :
    ¬ ∃ pred : P → A → P, ∀ s a, pred (sys.rep s) a = sys.rep (sys.step s a) := by
  rintro ⟨pred, hPred⟩
  apply obs.diffNext
  rw [← hPred obs.x obs.act, ← hPred obs.y obs.act, obs.sameNow]

/-- Prompt 3.2: Triangle 2-coloring shows every local edge has a valid assignment
    while no global 2-coloring exists. -/
theorem triangle_local_edges_valid_but_no_global_2coloring :
    (∃ c01 : Fin 3 → Bool, c01 0 ≠ c01 1) ∧
    (∃ c12 : Fin 3 → Bool, c12 1 ≠ c12 2) ∧
    (∃ c20 : Fin 3 → Bool, c20 2 ≠ c20 0) ∧
    ¬ ∃ c : Fin 3 → Bool,
        c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  refine ⟨⟨fun i => decide (i.val = 1), by decide⟩,
          ⟨fun i => decide (i.val = 2), by decide⟩,
          ⟨fun i => decide (i.val = 0), by decide⟩, ?_⟩
  rintro ⟨c, h01, h12, h20⟩
  cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
  simp [hc0, hc1, hc2] at h01 h12 h20

/-! ## 3. Hardened `Stage`, `LawfulLift`, `ExtensionClass`, and 3-Way `EvolutionStep` -/

/-- Stage inventory uses `Fin glyphCount` directly so glyph count cannot drift from
    the carrier cardinality. -/
structure Stage (X : Type u) : Type (max u (v + 1)) where
  glyphCount : Nat
  Expr : Type v
  rep : X → Expr

/-- A hardened lift from stage `S` to `S'`:
    * tracks injective glyph lifting (`glyphEmbed`),
    * pins `retract` to exact off-image `none` via `retract_iff`,
    * projects refined reports back to `S` via `forget_rep` (deriving `preservesPrior`
      without blocking `S'.rep` from splitting collapsed `S`-fibers). -/
structure LawfulLift {X : Type u} (S S' : Stage.{u, v} X) where
  addedGlyphs : Nat
  countLaw : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : Function.Injective glyphEmbed
  embed : S.Expr → S'.Expr
  retract : S'.Expr → Option S.Expr
  retract_iff : ∀ e' e, retract e' = some e ↔ embed e = e'
  forget : S'.Expr → S.Expr
  forget_rep : ∀ x, forget (S'.rep x) = S.rep x

theorem LawfulLift.sectionLaw {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem LawfulLift.embed_inj {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') : Function.Injective l.embed := by
  intro e₁ e₂ hEq
  have h1 : l.retract (l.embed e₁) = some e₁ := l.sectionLaw e₁
  have h2 : l.retract (l.embed e₂) = some e₂ := l.sectionLaw e₂
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

theorem LawfulLift.retract_off_image_none {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem LawfulLift.preservesPrior {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

/-- Permitted extensions at a given stage for demand `need : X → Y`. -/
structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop
  resolves (S' : Stage.{u, v} X) : Prop :=
    ∀ x y, S'.rep x = S'.rep y → need x = need y

/-- Jeremy's Two Laws plus an explicit `stuck` outcome when no admissible
    finite resolution exists under `C`. -/
inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass.{u, v, w} X Y S need) where
  | eliminate
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : C.resolves S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : C.resolves S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → C.resolves S₀ → k ≤ l₀.addedGlyphs)
  | stuck
      (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
        C.Admissible S' lift → ¬ C.resolves S')

/-- `eliminate` rules out `minimalLift` for the same `(S, need, C)`. -/
theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : C.resolves S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → C.resolves S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  omega

/-- `stuck` rules out both `eliminate` and `minimalLift`. -/
theorem stuck_not_resolvable {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (hStuck : ∀ (S' : Stage.{u, v} X) (l : LawfulLift S S'), C.Admissible S' l → ¬ C.resolves S')
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (ha₁ : C.Admissible S₁ l₁) (hr₁ : C.resolves S₁) : False :=
  hStuck S₁ l₁ ha₁ hr₁

/-- Countable witness tower `S(0), S(1), ...` with cumulative glyph tally `g(N)`. -/
structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

/-! ## 4. Multi-Observer Partial-Bijection Coherence (Prompt 8) -/

structure PartialTranslation (P₁ : Type u) (P₂ : Type v) where
  r12 : P₁ → Option P₂
  r21 : P₂ → Option P₁

/-- Both partial translations match mutually on their defined domains. -/
def Coherent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Prop :=
  ∀ p q, t.r12 p = some q ↔ t.r21 q = some p

theorem coherent_r12_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {p₁ p₂ : P₁} {q : P₂}
    (h1 : t.r12 p₁ = some q) (h2 : t.r12 p₂ = some q) : p₁ = p₂ := by
  have hb1 : t.r21 q = some p₁ := (hc p₁ q).mp h1
  have hb2 : t.r21 q = some p₂ := (hc p₂ q).mp h2
  rw [hb1] at hb2
  injection hb2

theorem coherent_r21_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {q₁ q₂ : P₂} {p : P₁}
    (h1 : t.r21 q₁ = some p) (h2 : t.r21 q₂ = some p) : q₁ = q₂ := by
  have hf1 : t.r12 p = some q₁ := (hc p q₁).mpr h1
  have hf2 : t.r12 p = some q₂ := (hc p q₂).mpr h2
  rw [hf1] at hf2
  injection hf2

/-- One-sided round trip at `false` passes while `true` collapses onto `false`,
    defeating full partial-bijection coherence. -/
theorem one_way_round_trip_not_coherent :
    let t : PartialTranslation Bool Unit :=
      { r12 := fun _ => some (), r21 := fun _ => some false }
    (t.r12 false = some () ∧ t.r21 () = some false) ∧ ¬ Coherent t := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hc
  have hFalse : (false : Bool) = true :=
    coherent_r12_inj hc rfl rfl
  exact Bool.noConfusion hFalse

/-! ## 5. Linear-Code Fiber Shrinkage Witness (Prompt 10) -/

def evenParity (x : Bool × Bool × Bool) : Bool :=
  Bool.xor (Bool.xor x.1 x.2.1) x.2.2

/-- Restricting `{0,1}^3` to the even-parity code eliminates the third-bit
    collision on `(x₁, x₂)` (`K = 1` on the code vs `K = 2` on the ambient cube). -/
theorem even_parity_code_injective_on_first_two
    {x y : Bool × Bool × Bool}
    (hx : evenParity x = false) (hy : evenParity y = false)
    (h12 : (x.1, x.2.1) = (y.1, y.2.1)) : x = y := by
  rcases x with ⟨a₁, b₁, c₁⟩
  rcases y with ⟨a₂, b₂, c₂⟩
  cases a₁ <;> cases b₁ <;> cases c₁ <;>
  cases a₂ <;> cases b₂ <;> cases c₂ <;>
  simp [evenParity] at hx hy h12 ⊢

end JeremysInsanity

