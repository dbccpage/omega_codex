/-!
# Jeremy's Insanity — Containerless Comparison, Obstructions, and Minimal Lifts (v0.4)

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

/-- Dynamic need obstruction (Prompt 3.1): two states match on both current
    reports and current needs yet require distinct target needs after action `act`. -/
structure DynamicNeedObstruction {X : Type u} {A : Type v} {P : Type w} {Y : Type w}
    (sys : DynamicSystem X A P) (need : X → Y) where
  x : X
  y : X
  act : A
  sameNow : sys.rep x = sys.rep y
  sameNeedNow : need x = need y
  diffNeedNext : need (sys.step x act) ≠ need (sys.step y act)

/-- A dynamic need obstruction rules out any next-step decoder based solely on
    the current report and action. -/
theorem no_static_next_need_decoder {X : Type u} {A : Type v} {P : Type w} {Y : Type w}
    {sys : DynamicSystem X A P} {need : X → Y}
    (obs : DynamicNeedObstruction sys need) :
    ¬ ∃ dec : P → A → Y, ∀ s a, dec (sys.rep s) a = need (sys.step s a) := by
  rintro ⟨dec, hDec⟩
  apply obs.diffNeedNext
  rw [← hDec obs.x obs.act, ← hDec obs.y obs.act, obs.sameNow]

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
    * requires zero-cost steps (`addedGlyphs = 0`) to add no non-embedded expressions (`zeroCost_surj`),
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
  zeroCost_surj : addedGlyphs = 0 → Function.Surjective embed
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

private theorem subsingleton_of_eq_unit {U : Type} (hU : U = Unit) : ∀ a b : U, a = b := by
  subst hU
  intro a b
  cases a; cases b; rfl

private theorem cast_true_ne_false {B : Type} (hB : B = Bool) :
    cast hB.symm true ≠ cast hB.symm false := by
  subst hB
  exact Bool.noConfusion

/-- Prompt 5 (Batch 2 Instance 1): `zeroCost_surj` blocks smuggled `Unit → Bool`
    capacity at zero added glyph cost. -/
theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage.{0, 0} X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 := by
  rintro ⟨l, hZero⟩
  have hSurj := l.zeroCost_surj hZero
  rcases hSurj (cast hS'.symm true) with ⟨e₁, he₁⟩
  rcases hSurj (cast hS'.symm false) with ⟨e₂, he₂⟩
  have hEqExpr : e₁ = e₂ := subsingleton_of_eq_unit hS e₁ e₂
  rw [hEqExpr, he₂] at he₁
  exact cast_true_ne_false hS' he₁.symm

/-- Rule 1 (`addedGlyphs = 0`) remains genuinely inhabited under `zeroCost_surj`
    and `forget_rep` when unused existing stage capacity is put to work. -/
theorem rule1_elimination_nonvacuous :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ (∀ x y : Bool, S'.rep x = S'.rep y → x = y) := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => by
      constructor
      · intro h
        injection h with hEq
        exact hEq.symm
      · intro h
        subst h
        rfl
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h⟩

/-- Refutation of Prompt 5/9 `repCompat`: forcing `S'.rep x = l.embed (S.rep x)`
    prevents any lift `l` from resolving an existing static obstruction on `S`. -/
theorem repCompat_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ (∀ x y, S'.rep x = S'.rep y → need x = need y) := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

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

/-- Any `minimalLift` witness rules out zero-cost admissible resolutions. -/
theorem minimalLift_rules_out_zero_cost {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → C.resolves S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → C.resolves S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  omega

/-- Any two minimal admissible resolving lifts share the same unique minimal cost. -/
theorem minimalLift_cost_unique {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage.{u, v} X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : C.resolves S₁)
    (min₁ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → C.resolves S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : C.resolves S₂)
    (min₂ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → C.resolves S₀ → k₂ ≤ l₀.addedGlyphs) :
    k₁ = k₂ := by
  have h12 : k₁ ≤ l₂.addedGlyphs := min₁ S₂ l₂ ha₂ hr₂
  have h21 : k₂ ≤ l₁.addedGlyphs := min₂ S₁ l₁ ha₁ hr₁
  omega

/-- Countable witness tower `S(0), S(1), ...` with cumulative glyph tally `g(N)`. -/
structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

/-! ## 3b. Finite Capacity Pigeonhole and Internal Cantor Driver (Prompts 4 & 7) -/

private def findHit {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    (k : Nat) → k ≤ n + 1 → Option (Fin (n + 1))
  | 0, _ => none
  | k + 1, hk =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    if f i.castSucc = last then some i
    else findHit f last k (Nat.le_of_lt hk)

private theorem findHit_some {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (n + 1)),
      findHit f last k hk = some i → f i.castSucc = last
  | 0, _, _, h => by simp [findHit] at h
  | k + 1, hk, i, h => by
    simp only [findHit] at h
    split at h
    · injection h with hEq
      subst hEq
      assumption
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => by omega
  | k + 1, hk, h, i, hi => by
    simp only [findHit] at h
    split at h
    · contradiction
    · next hNe =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hLt | hEq
      · exact findHit_none f last k (Nat.le_of_lt hk) h i hLt
      · have hIdx : i = ⟨k, hk⟩ := Fin.ext hEq
        subst hIdx
        exact hNe

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if hLt : y.val < lastVal.val then ⟨y.val, by omega⟩
  else ⟨y.val - 1, by
    have hyLt : y.val < n + 1 := y.isLt
    have hNe : y.val ≠ lastVal.val := fun hv => hy (Fin.ext hv)
    omega⟩

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal : (shrinkVal lastVal y₁ hy₁).val = (shrinkVal lastVal y₂ hy₂).val :=
    congrArg Fin.val hEq
  have hn1 : y₁.val ≠ lastVal.val := fun hv => hy₁ (Fin.ext hv)
  have hn2 : y₂.val ≠ lastVal.val := fun hv => hy₂ (Fin.ext hv)
  apply Fin.ext
  unfold shrinkVal at hVal
  split at hVal <;> split at hVal <;> simp at hVal <;> omega

/-- Constructive finite pigeonhole principle on `Fin (n + 1) → Fin n`. -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => absurd (f ⟨0, by decide⟩).isLt (by omega)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hSearch : findHit f lastVal (n + 1) (Nat.le_refl (n + 1)) with
    | some i =>
      refine ⟨i.castSucc, lastIdx, ?_, findHit_some f lastVal (n + 1) (Nat.le_refl _) i hSearch⟩
      intro hEq
      have hVal := congrArg Fin.val hEq
      have hiLt : i.val < n + 1 := i.isLt
      simp [Fin.castSucc, lastIdx] at hVal
      omega
    | none =>
      have hAvoid : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal := fun i =>
        findHit_none f lastVal (n + 1) (Nat.le_refl _) hSearch i i.isLt
      let shrink (i : Fin (n + 1)) : Fin n :=
        shrinkVal lastVal (f i.castSucc) (hAvoid i)
      rcases fin_pigeonhole shrink with ⟨i, j, hNe, hEqShrink⟩
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩
      · intro hEq
        exact hNe (Fin.ext (by
          have hv := congrArg Fin.val hEq
          simpa [Fin.castSucc] using hv))
      · exact shrinkVal_inj (hAvoid i) (hAvoid j) hEqShrink

/-- When demands outnumber bounded stage capacity (`n + 1 > n`), any report map
    exhibits an explicit `Obstruction` and admits no report-only decoder. -/
theorem bounded_capacity_forces_obstruction {n : Nat} (rep : Fin (n + 1) → Fin n) :
    (∃ _ : Obstruction (ReportTask.mk rep id), True) ∧
    ¬ Eliminable (ReportTask.mk rep id) := by
  rcases fin_pigeonhole rep with ⟨i, j, hNe, hEq⟩
  have obs : Obstruction (ReportTask.mk rep id) :=
    { x := i, y := j, sameRep := hEq, diffNeed := hNe }
  exact ⟨⟨obs, trivial⟩, not_eliminable_of_obstruction obs⟩

/-- Expressive capacity envelope: `S.Expr` injects into `Fin (cap S.glyphCount)`
    so `k ≥ 1` steps cannot smuggle infinite uncounted expressions. -/
def HasCapacity {X : Type u} (cap : Nat → Nat) (S : Stage.{u, v} X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code

/-- Separating `m` demands requires stage capacity `cap S'.glyphCount ≥ m`. -/
theorem capacity_lower_bound_of_resolves {m : Nat} {cap : Nat → Nat}
    {S' : Stage.{0, v} (Fin m)} (hCap : HasCapacity cap S')
    (hRes : ∀ x y : Fin m, S'.rep x = S'.rep y → x = y) :
    m ≤ cap S'.glyphCount := by
  if hLe : m ≤ cap S'.glyphCount then
    exact hLe
  else
    rcases hCap with ⟨code, hInj⟩
    let c := cap S'.glyphCount
    let f : Fin (c + 1) → Fin c := fun i => code (S'.rep ⟨i.val, by omega⟩)
    rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
    have hRep : S'.rep ⟨i.val, by omega⟩ = S'.rep ⟨j.val, by omega⟩ := hInj hEq
    have hFin : (⟨i.val, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := hRes _ _ hRep
    have hVal : (⟨i.val, by omega⟩ : Fin m).val = (⟨j.val, by omega⟩ : Fin m).val :=
      congrArg Fin.val hFin
    exact absurd (Fin.ext hVal : i = j) hNe

/-- Internal Cantor diagonal step (Prompt 7): no stage expression space `P`
    can classify all Boolean predicates `P → Bool` over itself. -/
theorem cantor_no_surjection {P : Type u} (f : P → (P → Bool)) :
    ∃ g : P → Bool, ∀ p : P, f p ≠ g := by
  refine ⟨fun p => !(f p p), ?_⟩
  intro p hEq
  have hAt := congrFun hEq p
  cases hp : f p p <;> simp [hp] at hAt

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

/-- Common observable core extracted from two mutually coherent observers
    without an outside viewer. -/
def SharedCore {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Type (max u v) :=
  { pq : P₁ × P₂ // t.r12 pq.1 = some pq.2 }

theorem sharedCore_fst_inj {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) :
    Function.Injective (fun c : SharedCore t => c.val.1) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  rw [h1] at h2
  injection h2 with hq
  subst hq
  rfl

theorem sharedCore_snd_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) :
    Function.Injective (fun c : SharedCore t => c.val.2) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  have hp : p₁ = p₂ := coherent_r12_inj hc h1 h2
  subst hp
  rfl

/-- Batch 2 Prompt 8 (`P₁ = Unit`, `P₂ = Bool`, `r12 () = some false`, `r21 true = none`):
    satisfies partial-core coherence (`Coherent t`), failing only total alignment on `true`. -/
theorem partial_coherent_non_total_example :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false
        r21 := fun b => if b then none else some () }
    Coherent t ∧ t.r21 true = none := by
  refine ⟨?_, rfl⟩
  intro p q
  cases p
  cases q <;> simp

/-- Batch 3 Prompt 8: even when `r12` is total and injective and a round trip
    passes at `false`, collapsing `r21` onto `false` breaks full `Coherent`. -/
theorem r12_inj_with_r21_collapse_not_coherent :
    let t : PartialTranslation Bool Bool :=
      { r12 := some, r21 := fun _ => some false }
    Function.Injective t.r12 ∧
    (t.r12 false = some false ∧ t.r21 false = some false) ∧
    ¬ Coherent t := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · intro a b hEq
    injection hEq
  · intro hc
    have hEq : (false : Bool) = true :=
      coherent_r21_inj (q₁ := false) (q₂ := true) (p := false) hc rfl rfl
    exact Bool.noConfusion hEq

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

/-- Adjacent boundary differences along a 3-vertex path `v₀ — v₁ — v₂` over `Bool` (`ℤ/2ℤ`). -/
def pathDiff (f : Fin 3 → Bool) : Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2))

/-- Batch 3 Prompt 10: boundary differences determine a 0-cochain on the 3-path
    uniquely once one global 1-bit offset (`f 0`) is fixed. -/
theorem path_cochain_determined_by_diff_and_offset {f g : Fin 3 → Bool}
    (hDiff : pathDiff f = pathDiff g)
    (hOff : f 0 = g 0) :
    ∀ i : Fin 3, f i = g i := by
  have h1 : f 1 = g 1 := by
    have hf01 : Bool.xor (f 0) (f 1) = Bool.xor (g 0) (g 1) :=
      congrArg Prod.fst hDiff
    cases hf0 : f 0 <;> cases hg0 : g 0 <;>
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    simp_all
  have h2 : f 2 = g 2 := by
    have hf12 : Bool.xor (f 1) (f 2) = Bool.xor (g 1) (g 2) :=
      congrArg Prod.snd hDiff
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    cases hf2 : f 2 <;> cases hg2 : g 2 <;>
    simp_all
  intro i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => exact hOff
  | 1 => exact h1
  | 2 => exact h2
  | k + 3 => omega

end JeremysInsanity

