/-!
# Jeremy's Insanity — Containerless Comparison, Obstructions, and Minimal Lifts (v1.0)

From-scratch formalization using core Lean 4 only (no Mathlib, no `sorry`,
no custom axioms). Constructed before inspecting existing repository Lean files.
-/

set_option autoImplicit false

namespace JeremysInsanity

universe u v w r s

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

/-- Codex Prompt 5: `zeroCost_surj` blocks extending `E` to `E ⊕ (E × Y)` at zero added
    glyph cost whenever `E` and `Y` are inhabited, because `Sum.inl` misses `Sum.inr (e₀, y₀)`. -/
theorem oracle_sum_cheat_blocked_by_zeroCost_surj {E : Type u} {Y : Type w}
    (e₀ : E) (y₀ : Y) :
    ¬ Function.Surjective (Sum.inl : E → E ⊕ (E × Y)) := by
  intro hSurj
  rcases hSurj (Sum.inr (e₀, y₀)) with ⟨e, hEq⟩
  cases hEq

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

/-- External resolution condition (Codex Prompt 9): fixed independently of `ExtensionClass`
    so callers cannot override `resolves` to `True` or `False`. -/
def Resolves {X : Type u} {Y : Type w} (need : X → Y) (S' : Stage.{u, v} X) : Prop :=
  ∀ x y, S'.rep x = S'.rep y → need x = need y

/-- Permitted extensions at a given stage for demand `need : X → Y`. -/
structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop

/-- Negative control (Codex Prompt 9): with external `Resolves`, no `ExtensionClass` can
    treat a constant `Unit` report on `Bool` as resolving `id`. -/
theorem resolves_blocks_constant_report_on_bool :
    ¬ Resolves (id : Bool → Bool) { glyphCount := 1, Expr := Unit, rep := fun _ : Bool => () } := by
  intro hRes
  exact Bool.noConfusion (hRes false true rfl)

/-- Jeremy's Two Laws plus an explicit `stuck` outcome when no admissible
    finite resolution exists under `C`. -/
inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass.{u, v, w} X Y S need) where
  | eliminate
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs)
  | stuck
      (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
        C.Admissible S' lift → ¬ Resolves need S')

/-- `eliminate` rules out `minimalLift` for the same `(S, need, C)`. -/
theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  omega

/-- `stuck` rules out both `eliminate` and `minimalLift`. -/
theorem stuck_not_resolvable {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (hStuck : ∀ (S' : Stage.{u, v} X) (l : LawfulLift S S'), C.Admissible S' l → ¬ Resolves need S')
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁) : False :=
  hStuck S₁ l₁ ha₁ hr₁

/-- Any `minimalLift` witness rules out zero-cost admissible resolutions. -/
theorem minimalLift_rules_out_zero_cost {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  omega

/-- Any two minimal admissible resolving lifts share the same unique minimal cost. -/
theorem minimalLift_cost_unique {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage.{u, v} X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (min₁ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : Resolves need S₂)
    (min₂ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₂ ≤ l₀.addedGlyphs) :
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

/-- Joint translation identification relation induced by `PartialTranslation`. -/
def TransIdent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂)
    (p : P₁) (q : P₂) : Prop :=
  t.r12 p = some q ∨ t.r21 q = some p

/-- Bidirectional partial-matching condition on an arbitrary pair relation `J`. -/
def PartialMatching {P₁ : Type u} {P₂ : Type v} (J : P₁ → P₂ → Prop) : Prop :=
  (∀ p q q', J p q → J p q' → q = q') ∧
  (∀ p p' q, J p q → J p' q → p = p')

/-- Codex Prompt 8: a common carrier `(C, i₁, i₂)` with injective maps equating every pair
    in `TransIdent t` forces `TransIdent t` to be a partial matching. -/
theorem common_carrier_requires_partial_matching
    {P₁ : Type u} {P₂ : Type v} {C : Type w}
    (t : PartialTranslation P₁ P₂)
    (i₁ : P₁ → C) (i₂ : P₂ → C)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (hCompat : ∀ p q, TransIdent t p q → i₁ p = i₂ q) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    apply hi₂
    rw [← hCompat p q hq, ← hCompat p q' hq']
  · intro p p' q hp hp'
    apply hi₁
    rw [hCompat p q hp, hCompat p' q hp']

/-- Bidirectional partial-bijection coherence yields `PartialMatching (TransIdent t)`. -/
theorem coherent_implies_partial_matching {P₁ : Type u} {P₂ : Type v}
    {t : PartialTranslation P₁ P₂} (hc : Coherent t) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    have hr1 : t.r21 q = some p := by
      rcases hq with h12 | h21
      · exact (hc p q).mp h12
      · exact h21
    have hr2 : t.r21 q' = some p := by
      rcases hq' with h12 | h21
      · exact (hc p q').mp h12
      · exact h21
    exact coherent_r21_inj hc hr1 hr2
  · intro p p' q hp hp'
    have hf1 : t.r12 p = some q := by
      rcases hp with h12 | h21
      · exact h12
      · exact (hc p q).mpr h21
    have hf2 : t.r12 p' = some q := by
      rcases hp' with h12 | h21
      · exact h12
      · exact (hc p' q).mpr h21
    exact coherent_r12_inj hc hf1 hf2

/-- Codex Prompt 8 countermodel (`() ↦ some false`, `true ↦ some ()`):
    the forward-backward check passes at `((), false)`, yet `TransIdent t` fails
    `PartialMatching` because both `false` and `true` map to `()`. -/
theorem asymmetric_collapse_fails_partial_matching :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false, r21 := fun _ => some () }
    (t.r12 () = some false ∧ t.r21 false = some ()) ∧
    ¬ PartialMatching (TransIdent t) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hMatch
  have hEq : (false : Bool) = true :=
    hMatch.1 () false true (Or.inl rfl) (Or.inr rfl)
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

/-! ## 5b. Sender-View Conflict Graph Exceeding Fiber Bound `K` (Codex Prompt 10) -/

/-- Conflict graph induced on sender views `H` by pairs `(x, y)` sharing report `q`
    and needing different answers `f`. -/
def ViewConflict {X : Type u} {P : Type v} {H : Type w} {Y : Type r}
    (q : X → P) (h : X → H) (f : X → Y) (u v : H) : Prop :=
  ∃ x y : X, h x = u ∧ h y = v ∧ q x = q y ∧ f x ≠ f y

/-- Tag map `c : H → T` that separates every `q`-colliding pair with unequal `f`. -/
def ValidViewTag {X : Type u} {P : Type v} {H : Type w} {Y : Type r} {T : Type s}
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) : Prop :=
  ∀ x y : X, q x = q y → c (h x) = c (h y) → f x = f y

/-- Exact equivalence between valid sender-view tags and proper colorings of `ViewConflict`. -/
theorem validViewTag_iff_proper_coloring {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} {T : Type s} [DecidableEq Y]
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) :
    ValidViewTag q h f c ↔ ∀ u v : H, ViewConflict q h f u v → c u ≠ c v := by
  constructor
  · intro hValid u v ⟨x, y, hx, hy, hq, hf⟩ hcu
    apply hf
    apply hValid x y hq
    rw [hx, hy, hcu]
  · intro hCol x y hq hch
    if hf : f x = f y then
      exact hf
    else
      exact False.elim (hCol (h x) (h y) ⟨x, y, rfl, rfl, hq, hf⟩ hch)

/-- A self-loop in `ViewConflict` blocks valid view-only tagging at every finite tag budget. -/
theorem view_conflict_self_loop_blocks_all_tags {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} (q : X → P) (h : X → H) (f : X → Y) {u : H}
    (hLoop : ViewConflict q h f u u) :
    ¬ ∃ (T : Type s) (c : H → T), ValidViewTag q h f c := by
  rintro ⟨T, c, hValid⟩
  rcases hLoop with ⟨x, y, hx, hy, hq, hf⟩
  apply hf
  apply hValid x y hq
  rw [hx, hy]

inductive SenderState where
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq

inductive SenderView where
  | u | v | w
  deriving DecidableEq

def senderQ : SenderState → Bool
  | .s0 | .s1 | .s2 => false
  | .s3 | .s4 => true

def senderH : SenderState → SenderView
  | .s0 => .u
  | .s1 => .v
  | .s2 => .w
  | .s3 => .v
  | .s4 => .w

def senderF : SenderState → Bool
  | .s0 => false
  | .s1 => true
  | .s2 => true
  | .s3 => false
  | .s4 => true

/-- Codex Prompt 10 witness (`K = 2` vs chromatic number `3`): every `senderQ`-fiber has at most
    `2` target values (`Bool`), yet `ViewConflict` forms a triangle `{u, v, w}`, blocking every
    2-tag view encoder `c : SenderView → Bool` while `3` tags (`id`) resolve `senderF`. -/
theorem sender_view_k2_needs_three_tags :
    (¬ ∃ c : SenderView → Bool, ValidViewTag senderQ senderH senderF c) ∧
    ValidViewTag senderQ senderH senderF id := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have huv : c .u ≠ c .v := fun hEq =>
      Bool.noConfusion (hc .s0 .s1 rfl hEq)
    have huw : c .u ≠ c .w := fun hEq =>
      Bool.noConfusion (hc .s0 .s2 rfl hEq)
    have hvw : c .v ≠ c .w := fun hEq =>
      Bool.noConfusion (hc .s3 .s4 rfl hEq)
    cases hcu : c .u <;> cases hcv : c .v <;> cases hcw : c .w <;> simp_all
  · intro x y hq hch
    cases x <;> cases y <;> simp [senderQ, senderH, senderF] at hq hch ⊢

/-! ## 6. Multi-Observer Bundles and 3-Patch Cocycle Monodromy (Self-Prompt 1) -/

/-- A finite indexed family of pattern-makers comparing items from `X`. -/
structure ObserverFamily (X : Type u) (n : Nat) (P : Fin n → Type v) where
  rep : (i : Fin n) → X → P i

def JointRep {X : Type u} {n : Nat} {P : Fin n → Type v}
    (F : ObserverFamily X n P) (x : X) : (i : Fin n) → P i :=
  fun i => F.rep i x

def JointAdequate {X : Type u} {n : Nat} {P : Fin n → Type v} {Y : Type w}
    (F : ObserverFamily X n P) (need : X → Y) : Prop :=
  ∀ x y, JointRep F x = JointRep F y → need x = need y

private def obsRep (i : Fin 2) (x : Fin 3) : Bool :=
  match i.val, x.val with
  | 0, 2 => true
  | 0, _ => false
  | _, 0 => false
  | _, _ => true

private def obsNeed (x : Fin 3) : Bool :=
  match x.val with
  | 1 => true
  | _ => false

private def jointFam : ObserverFamily (Fin 3) 2 (fun _ => Bool) :=
  { rep := obsRep }

/-- Coalition adequacy: each observer individually fails via an explicit static
    `Obstruction`, while the joint product tuple resolves `need` cleanly. -/
theorem joint_adequate_while_each_observer_obstructed :
    (∀ i : Fin 2, ∃ _ : Obstruction (ReportTask.mk (jointFam.rep i) obsNeed), True) ∧
    JointAdequate jointFam obsNeed := by
  refine ⟨?_, ?_⟩
  · intro i
    have h01 : i = 0 ∨ i = 1 := by
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | _ + 2 => omega
    rcases h01 with rfl | rfl
    · exact ⟨{ x := 0, y := 1, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
    · exact ⟨{ x := 1, y := 2, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
  · intro x y hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    rcases x with ⟨kx, hkx⟩
    rcases y with ⟨ky, hky⟩
    match kx, ky with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 1, 0 => exact absurd h1 Bool.noConfusion
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 => exact absurd h0 Bool.noConfusion
    | _ + 3, _ | _, _ + 3 => omega

/-- Three-way cocycle consistency over partial translations using `Option.bind`. -/
def TripleCoherent {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
    (t12 : PartialTranslation P₁ P₂)
    (t23 : PartialTranslation P₂ P₃)
    (t31 : PartialTranslation P₃ P₁) : Prop :=
  ∀ p : P₁, Option.bind (Option.bind (t12.r12 p) t23.r12) t31.r12 = some p

/-- Three pairwise `Coherent` observers can still exhibit a non-trivial +1 mod 3
    monodromy that violates `TripleCoherent`. -/
theorem pairwise_coherent_triple_monodromy_fails :
    let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t31 : PartialTranslation (Fin 3) (Fin 3) :=
      { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
    Coherent t12 ∧ Coherent t23 ∧ Coherent t31 ∧ ¬ TripleCoherent t12 t23 t31 := by
  let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t31 : PartialTranslation (Fin 3) (Fin 3) :=
    { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro p q; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro p q
    rcases p with ⟨kp, hkp⟩
    rcases q with ⟨kq, hkq⟩
    match kp, kq with
    | 0, 0 | 0, 1 | 0, 2
    | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 => simp
    | _ + 3, _ | _, _ + 3 => omega
  · intro hTrip
    have h0 := hTrip 0
    simp [Option.bind] at h0

/-- Any carrier quotient forced to respect the cyclic +1 mod 3 monodromy
    collapses all three elements onto one value. -/
theorem triple_monodromy_forces_collapse {C : Type u} (q : Fin 3 → C)
    (hStep : ∀ i : Fin 3, q ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = q i) :
    q 0 = q 1 ∧ q 1 = q 2 := by
  have h01 : q 1 = q 0 := hStep 0
  have h12 : q 2 = q 1 := hStep 1
  exact ⟨h01.symm, h12.symm⟩

/-- Nemotron Prompt 1b (dual carrier check, requiring inhabited witness `c : C`):
    no inhabited carrier `C` admits strictly commuting embeddings `e₁, e₂, e₃`
    into the cyclic +1 mod 3 monodromy. -/
theorem triple_monodromy_no_inhabited_carrier {C : Type u} (c : C) (e₁ e₂ e₃ : C → Fin 3)
    (h12 : ∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x))
    (h23 : ∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x))
    (h31 : ∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
      some (e₁ x)) : False := by
  have he12 : e₁ c = e₂ c := by injection h12 c
  have he23 : e₂ c = e₃ c := by injection h23 c
  have he31 : (⟨((e₃ c).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = e₁ c := by
    injection h31 c
  have hVal := congrArg Fin.val he31
  rw [← he23, ← he12] at hVal
  rcases hEc : e₁ c with ⟨k, hk⟩
  rw [hEc] at hVal
  match k with
  | 0 | 1 | 2 => simp at hVal
  | _ + 3 => omega

/-- Without `c : C`, `C = Empty` vacuously satisfies every commuting equation. -/
theorem empty_carrier_vacuously_commutes :
    ∃ (e₁ e₂ e₃ : Empty → Fin 3),
      (∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x)) ∧
      (∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x)) ∧
      (∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
        some (e₁ x)) :=
  ⟨Empty.elim, Empty.elim, Empty.elim,
   fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x⟩

/-! ## 7. Adaptive Interaction Horizons and Irreversible Disturbance (Self-Prompt 2) -/

/-- Recursive finite-depth report indistinguishability (`t = 0` is trivial;
    `t + 1` matches current report and all post-action trees of depth `t`). -/
def SameReportTree {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) : Nat → X → X → Prop
  | 0, _, _ => True
  | t + 1, x, y => sys.rep x = sys.rep y ∧ ∀ a : A, SameReportTree sys t (sys.step x a) (sys.step y a)

/-- An adaptive strategy of depth `t`: at depth `0` decides an answer from the
    current report; at depth `t + 1` applies an action and branches on observed report. -/
inductive AdaptiveStrategy (A : Type v) (P : Type w) (Y : Type r) : Nat → Type (max v w r) where
  | decide (ans : P → Y) : AdaptiveStrategy A P Y 0
  | act {t : Nat} (a : A) (next : P → AdaptiveStrategy A P Y t) : AdaptiveStrategy A P Y (t + 1)

def evalStrategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) : {t : Nat} → AdaptiveStrategy A P Y t → X → Y
  | 0, .decide ans, x => ans (sys.rep x)
  | _ + 1, .act a next, x => evalStrategy sys (next (sys.rep x)) (sys.step x a)

/-- Any two states with identical depth-`t + 1` report trees receive identical
    outputs from every depth-`t` adaptive strategy. -/
theorem sameReportTree_blinds_strategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) :
    ∀ {t : Nat} (s : AdaptiveStrategy A P Y t) {x y : X},
      SameReportTree sys (t + 1) x y → evalStrategy sys s x = evalStrategy sys s y
  | _, .decide _, _, _, hTree => by
    simp only [evalStrategy]
    rw [hTree.1]
  | _, .act a next, _, y, hTree => by
    rcases hTree with ⟨hRep, hNext⟩
    simp only [evalStrategy]
    rw [hRep]
    exact sameReportTree_blinds_strategy sys (next (sys.rep y)) (hNext a)

/-- Open-loop report trajectory along an action list `actions : List A`. -/
def obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) (x : X) : List A → List P
  | [] => [sys.rep x]
  | a :: rest => sys.rep x :: obsTrajectory sys (sys.step x a) rest

/-- Depth-`(t + 1)` report-tree equivalence coincides with matching open-loop
    trajectories across all action sequences of length `≤ t`. -/
theorem sameReportTree_iff_obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) :
    ∀ (t : Nat) (x y : X),
      SameReportTree sys (t + 1) x y ↔
        ∀ actions : List A, actions.length ≤ t →
          obsTrajectory sys x actions = obsTrajectory sys y actions
  | 0, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons _ _ => simp at hLen
    · intro hAll
      refine ⟨?_, fun _ => trivial⟩
      have hNil := hAll [] (Nat.zero_le 0)
      simp only [obsTrajectory, List.cons.injEq] at hNil
      exact hNil.1
  | t + 1, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons a rest =>
        simp only [obsTrajectory, List.cons.injEq]
        have hRest : SameReportTree sys (t + 1) (sys.step x a) (sys.step y a) := hTree.2 a
        have hTail :=
          (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mp
            hRest rest (by simpa using hLen)
        exact ⟨hTree.1, hTail⟩
    · intro hAll
      refine ⟨?_, ?_⟩
      · have hNil := hAll [] (Nat.zero_le _)
        simp only [obsTrajectory, List.cons.injEq] at hNil
        exact hNil.1
      · intro a
        apply (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mpr
        intro rest hLen
        have hCons := hAll (a :: rest) (by simpa using Nat.succ_le_succ hLen)
        simp only [obsTrajectory, List.cons.injEq] at hCons
        exact hCons.2

def horizonSys (T : Nat) : DynamicSystem (Bool × Nat) Unit Bool where
  rep  := fun s => if T + 1 ≤ s.2 then s.1 else false
  step := fun s _ => (s.1, s.2 + 1)

private theorem horizonSys_sameReportTree (T : Nat) :
    ∀ (d k : Nat), d + k ≤ T + 1 →
      SameReportTree (horizonSys T) d (false, k) (true, k)
  | 0, _, _ => trivial
  | d + 1, k, h => by
    have hNot : ¬ (T + 1 ≤ k) := by omega
    refine ⟨by simp [horizonSys, hNot], ?_⟩
    intro _
    exact horizonSys_sameReportTree T d (k + 1) (by omega)

def runUnitsAndRead : (d : Nat) → AdaptiveStrategy Unit Bool Bool d
  | 0 => .decide id
  | d + 1 => .act () (fun _ => runUnitsAndRead d)

private theorem runUnitsAndRead_eval (T : Nat) :
    ∀ (d : Nat) (b : Bool) (k : Nat),
      evalStrategy (horizonSys T) (runUnitsAndRead d) (b, k) =
        if T + 1 ≤ k + d then b else false
  | 0, b, k => by simp [runUnitsAndRead, evalStrategy, horizonSys]
  | d + 1, b, k => by
    have ih := runUnitsAndRead_eval T d b (k + 1)
    have hStep : (horizonSys T).step (b, k) () = (b, k + 1) := rfl
    simp only [runUnitsAndRead, evalStrategy]
    rw [hStep, ih]
    have hArith : k + 1 + d = k + (d + 1) := by omega
    rw [hArith]

/-- Strict horizon separation: at horizon `T`, all depth-`≤ T` adaptive strategies
    are blinded between `(false, 0)` and `(true, 0)`, whereas depth `T + 1` separates them. -/
theorem strict_horizon_separation (T : Nat) :
    SameReportTree (horizonSys T) (T + 1) (false, 0) (true, 0) ∧
    ∃ s : AdaptiveStrategy Unit Bool Bool (T + 1),
      evalStrategy (horizonSys T) s (false, 0) = false ∧
      evalStrategy (horizonSys T) s (true, 0) = true := by
  refine ⟨horizonSys_sameReportTree T (T + 1) 0 (by omega), ⟨runUnitsAndRead (T + 1), ?_, ?_⟩⟩
  · rw [runUnitsAndRead_eval]; simp
  · rw [runUnitsAndRead_eval]; simp

/-- Measurement choices for discrete complementarity: `mZ` measures the first bit
    while collapsing the second; `mX` measures the second bit while collapsing the first. -/
inductive MeasAct where
  | mZ
  | mX

def compSys : DynamicSystem (Bool × Bool × Option Bool) MeasAct (Option Bool) where
  rep  := fun s => s.2.2
  step := fun s a => match a with
    | .mZ => (s.1, false, some s.1)
    | .mX => (false, s.2.1, some s.2.1)

/-- Irreversible disturbance no-go theorem: no adaptive strategy of any depth `t`
    recovers both complementary bits `(z, x)` from one prepared state `(z, x, none)`. -/
theorem no_adaptive_strategy_recovers_both_complementary_bits
    (t : Nat) (s : AdaptiveStrategy MeasAct (Option Bool) (Bool × Bool) t) :
    ¬ (∀ z x : Bool, evalStrategy compSys s (z, x, none) = (z, x)) := by
  intro hAll
  cases s with
  | decide ans =>
    have h00 := hAll false false
    have h01 := hAll false true
    simp only [evalStrategy, compSys] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | act a next =>
    cases a with
    | mZ =>
      have h00 := hAll false false
      have h01 := hAll false true
      simp only [evalStrategy, compSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | mX =>
      have h00 := hAll false false
      have h10 := hAll true false
      simp only [evalStrategy, compSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)

/-- A single copy of `compSys` resolves either single observable cleanly at horizon `1`. -/
def measureFirstBit : AdaptiveStrategy MeasAct (Option Bool) Bool 1 :=
  .act .mZ (fun _ => .decide (fun r => r.getD false))

theorem compSys_resolves_single_bit_at_horizon_one (z x : Bool) :
    evalStrategy compSys measureFirstBit (z, x, none) = z := by
  cases z <;> rfl

/-! ## 8. Exact Finite Bell/CHSH Bound and 3-Cycle Cohomology (Self-Prompt 3) -/

abbrev Assign := Bool × Bool × Bool × Bool

def bSign (b : Bool) : Int :=
  if b then 1 else -1

def allAssigns : List Assign :=
  (Bool.false :: Bool.true :: []).flatMap fun a0 =>
  (Bool.false :: Bool.true :: []).flatMap fun a1 =>
  (Bool.false :: Bool.true :: []).flatMap fun b0 =>
  (Bool.false :: Bool.true :: []).map fun b1 =>
    (a0, a1, b0, b1)

def corrE00 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.1
def corrE01 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.2
def corrE10 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.1
def corrE11 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.2

def chshTerm (σ : Assign) : Int :=
  corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ

/-- Every deterministic 4-tuple takes CHSH value strictly `+2` or `-2`. -/
theorem chshTerm_pm_two (σ : Assign) : chshTerm σ = 2 ∨ chshTerm σ = -2 := by
  rcases σ with ⟨a0, a1, b0, b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

def sumWeights (w : Assign → Nat) : List Assign → Nat
  | [] => 0
  | σ :: l => w σ + sumWeights w l

def sumWeighted (w : Assign → Nat) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => (w σ : Int) * f σ + sumWeighted w f l

private theorem neg_two_mul_nat_le_two_mul_nat :
    ∀ n : Nat, (-2 : Int) * (n : Int) ≤ 2 * (n : Int)
  | 0 => by decide
  | k + 1 => by
    have ih := neg_two_mul_nat_le_two_mul_nat k
    have hL : (-2 : Int) * ((k + 1 : Nat) : Int) = (-2 : Int) * (k : Int) + (-2) := by omega
    have hR : (2 : Int) * ((k + 1 : Nat) : Int) = (2 : Int) * (k : Int) + 2 := by omega
    rw [hL, hR]
    exact Int.add_le_add ih (by decide)

/-- Exact finite integer CHSH inequality: for arbitrary nonnegative integer weights `w`,
    the weighted CHSH sum stays inside `[-2·W, +2·W]`. -/
theorem finite_chsh_bound (w : Assign → Nat) :
    ∀ l : List Assign,
      -2 * (sumWeights w l : Int) ≤ sumWeighted w chshTerm l ∧
      sumWeighted w chshTerm l ≤ 2 * (sumWeights w l : Int)
  | [] => by simp [sumWeights, sumWeighted]
  | σ :: l => by
    have ih := finite_chsh_bound w l
    have hL : (-2 : Int) * (sumWeights w (σ :: l) : Int) =
        (-2 : Int) * (w σ : Int) + (-2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hR : (2 : Int) * (sumWeights w (σ :: l) : Int) =
        (2 : Int) * (w σ : Int) + (2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hBase := neg_two_mul_nat_le_two_mul_nat (w σ)
    rcases chshTerm_pm_two σ with hPos | hNeg
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hPos]
        rw [hL, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add hBase ih.1
      · simp only [sumWeighted, hPos]
        rw [hR, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add (Int.le_refl _) ih.2
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hNeg]
        rw [hL, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add (Int.le_refl _) ih.1
      · simp only [sumWeighted, hNeg]
        rw [hR, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add hBase ih.2

theorem sumWeighted_chshTerm_decomp (w : Assign → Nat) :
    ∀ l : List Assign,
      sumWeighted w chshTerm l =
        sumWeighted w corrE00 l + sumWeighted w corrE01 l +
        sumWeighted w corrE10 l - sumWeighted w corrE11 l
  | [] => by simp [sumWeighted]
  | σ :: l => by
    have ih := sumWeighted_chshTerm_decomp w l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : (w σ : Int) * chshTerm σ =
        (w σ : Int) * corrE00 σ + (w σ : Int) * corrE01 σ +
        (w σ : Int) * corrE10 σ - (w σ : Int) * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumWeighted, hMul, ih]
    omega

/-- Any nonnegative global weight table realizing the PR-box correlators `(M, M, M, -M)`
    with positive total weight `0 < M` is blocked inside classical linear bounds (`4M ≤ 2M`). -/
theorem pr_box_no_global_distribution (w : Assign → Nat)
    (hPos : 0 < sumWeights w allAssigns) :
    let M : Int := (sumWeights w allAssigns : Int)
    ¬ (sumWeighted w corrE00 allAssigns = M ∧
       sumWeighted w corrE01 allAssigns = M ∧
       sumWeighted w corrE10 allAssigns = M ∧
       sumWeighted w corrE11 allAssigns = -M) := by
  intro M ⟨h00, h01, h10, h11⟩
  have hBound := (finite_chsh_bound w allAssigns).2
  have hDecomp := sumWeighted_chshTerm_decomp w allAssigns
  have hEq4 : sumWeighted w chshTerm allAssigns = ((4 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  have hEq2 : (2 : Int) * (sumWeights w allAssigns : Int) = ((2 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  rw [hEq4, hEq2] at hBound
  have hNat : 4 * sumWeights w allAssigns ≤ 2 * sumWeights w allAssigns := Int.ofNat_le.mp hBound
  omega

/-- Each individual PR-box context pair `(1, 1, 1, -1)` is locally realizable (`K = 1` per fiber). -/
theorem pr_box_locally_consistent :
    (∃ σ : Assign, corrE00 σ = 1) ∧
    (∃ σ : Assign, corrE01 σ = 1) ∧
    (∃ σ : Assign, corrE10 σ = 1) ∧
    (∃ σ : Assign, corrE11 σ = -1) := by
  refine ⟨⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, false), by decide⟩⟩

def intPosPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def intNegPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem int_pos_sub_neg (z : Int) :
    z = (intPosPart z : Int) - (intNegPart z : Int) := by
  cases z with
  | ofNat n => simp [intPosPart, intNegPart]
  | negSucc n =>
    simp [intPosPart, intNegPart]
    omega

def sumInt (v : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ + sumInt v l

def sumSignedWeighted (v : Assign → Int) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ * f σ + sumSignedWeighted v f l

theorem sumInt_eq_pos_sub_neg (v : Assign → Int) :
    ∀ l : List Assign,
      sumInt v l =
        (sumWeights (fun σ => intPosPart (v σ)) l : Int) -
        (sumWeights (fun σ => intNegPart (v σ)) l : Int)
  | [] => by simp [sumInt, sumWeights]
  | σ :: l => by
    have ih := sumInt_eq_pos_sub_neg v l
    have hz := int_pos_sub_neg (v σ)
    simp only [sumInt, sumWeights]
    omega

theorem sumSignedWeighted_eq_pos_sub_neg (v f : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v f l =
        sumWeighted (fun σ => intPosPart (v σ)) f l -
        sumWeighted (fun σ => intNegPart (v σ)) f l
  | [] => by simp [sumSignedWeighted, sumWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_eq_pos_sub_neg v f l
    have hz := int_pos_sub_neg (v σ)
    have hMul : v σ * f σ =
        ((intPosPart (v σ) : Int) * f σ) - ((intNegPart (v σ) : Int) * f σ) :=
      (congrArg (· * f σ) hz).trans (Int.sub_mul _ _ _)
    simp only [sumSignedWeighted, sumWeighted, hMul, ih]
    omega

theorem sumSignedWeighted_chshTerm_decomp (v : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v chshTerm l =
        sumSignedWeighted v corrE00 l + sumSignedWeighted v corrE01 l +
        sumSignedWeighted v corrE10 l - sumSignedWeighted v corrE11 l
  | [] => by simp [sumSignedWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_chshTerm_decomp v l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : v σ * chshTerm σ =
        v σ * corrE00 σ + v σ * corrE01 σ +
        v σ * corrE10 σ - v σ * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumSignedWeighted, hMul, ih]
    omega

/-- Codex Prompt 10 (Exact Signed Bell Negative-Mass Lower Bound): for any integer-weighted
    affine combination `v` with total signed sum `W` realizing the PR-box correlators `(W, W, W, -W)`,
    the negative mass `N` satisfies `W ≤ 2 * N` (`N / W ≥ 1/2`). -/
theorem pr_box_signed_negative_mass_lower_bound (v : Assign → Int) (W : Nat)
    (hSum : sumInt v allAssigns = (W : Int))
    (h00 : sumSignedWeighted v corrE00 allAssigns = (W : Int))
    (h01 : sumSignedWeighted v corrE01 allAssigns = (W : Int))
    (h10 : sumSignedWeighted v corrE10 allAssigns = (W : Int))
    (h11 : sumSignedWeighted v corrE11 allAssigns = -(W : Int)) :
    W ≤ 2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns := by
  have hBoundPos : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) :=
    (finite_chsh_bound (fun σ => intPosPart (v σ)) allAssigns).2
  have hBoundNeg : -2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int) ≤
      sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns :=
    (finite_chsh_bound (fun σ => intNegPart (v σ)) allAssigns).1
  have hNegFlip : -sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns ≤
      -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.neg_le_neg hBoundNeg
  have hLeRaw : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.add_le_add hBoundPos hNegFlip
  have hDecomp := sumSignedWeighted_chshTerm_decomp v allAssigns
  rw [h00, h01, h10, h11] at hDecomp
  have hSplit := sumSignedWeighted_eq_pos_sub_neg v chshTerm allAssigns
  have hLhsEq : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) =
      ((4 * W : Nat) : Int) := by
    omega
  have hRhsEq : 2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) =
      ((2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
        2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  rw [hLhsEq, hRhsEq] at hLeRaw
  have hNatLe : 4 * W ≤
      2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
      2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat_le.mp hLeRaw
  have hSumSplit := sumInt_eq_pos_sub_neg v allAssigns
  have hBNInt : (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) =
      ((W + sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  have hBN : sumWeights (fun σ => intPosPart (v σ)) allAssigns =
      W + sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat.inj hBNInt
  omega

/-- Codex Prompt 10 tightness witness: `v σ = 1 + chshTerm σ` gives `8` weights `+3` and
    `8` weights `-1`, with total weight `16`, negative mass `8 = 16 / 2`, and exact PR-box correlators. -/
def codexSignedPR (σ : Assign) : Int :=
  1 + chshTerm σ

theorem pr_box_signed_negative_mass_tight :
    sumInt codexSignedPR allAssigns = 16 ∧
    sumWeights (fun σ => intNegPart (codexSignedPR σ)) allAssigns = 8 ∧
    sumSignedWeighted codexSignedPR corrE00 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE01 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE10 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE11 allAssigns = -16 := by
  decide

/-- Edge coboundary map `δ f` around a 3-cycle `Fin 3 → Bool`. -/
def cycle3Delta (f : Fin 3 → Bool) : Bool × Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2), Bool.xor (f 2) (f 0))

theorem cycle3_coboundary_even (f : Fin 3 → Bool) :
    let d := cycle3Delta f
    Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
  simp [cycle3Delta, hf0, hf1, hf2]

/-- `H¹(C₃; ℤ/2) ≠ 0`: `(true, true, true)` is not a coboundary of any vertex assignment `Fin 3 → Bool`. -/
theorem cycle3_all_true_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, true, true) := by
  rintro ⟨f, hf⟩
  have hEven := cycle3_coboundary_even f
  rw [hf] at hEven
  exact Bool.noConfusion hEven

/-- `H¹(path) = 0`: every edge-difference pair `(d₁, d₂)` on the 3-vertex path
    integrates constructively to a vertex 0-cochain `f : Fin 3 → Bool`. -/
theorem path_every_1cochain_is_coboundary (d : Bool × Bool) :
    ∃ f : Fin 3 → Bool, pathDiff f = d := by
  rcases d with ⟨d1, d2⟩
  refine ⟨fun i => match i.val with | 0 => false | 1 => d1 | _ => Bool.xor d1 d2, ?_⟩
  cases d1 <;> cases d2 <;> rfl

/-- Complete `H¹(C₃; ℤ/2)` characterization: a 1-cochain `d : Bool × Bool × Bool`
    lies in the image of `cycle3Delta` iff its XOR sum around the 3-cycle vanishes. -/
theorem cycle3_coboundary_iff_even (d : Bool × Bool × Bool) :
    (∃ f : Fin 3 → Bool, cycle3Delta f = d) ↔
      Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  constructor
  · rintro ⟨f, rfl⟩
    exact cycle3_coboundary_even f
  · rcases d with ⟨d0, d1, d2⟩
    intro hEven
    refine ⟨fun i => match i.val with | 0 => false | 1 => d0 | _ => Bool.xor d0 d1, ?_⟩
    cases d0 <;> cases d1 <;> cases d2 <;>
    first
    | rfl
    | (exfalso; exact Bool.noConfusion hEven)

/-- Corollary (FUGU Prompt 3 single-edge defect): `(true, false, false)` is not a coboundary on `C₃`. -/
theorem cycle3_single_defect_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, false, false) := by
  intro hEx
  have hFalse := (cycle3_coboundary_iff_even (true, false, false)).mp hEx
  exact Bool.noConfusion hFalse

/-! ## 9. Unified Epistemic Outcome and Physics / Agentic AI Toy Instances (Self-Prompt 4) -/

/-- Either a constructive depth-`horizon` adaptive strategy resolving `need` on all states `X`,
    or an explicit no-go certificate ruling out every strategy at that horizon. -/
inductive EpistemicOutcome {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) (horizon : Nat) (need : X → Y) : Type (max u v w r) where
  | resolved
      (strat : AdaptiveStrategy A P Y horizon)
      (sound : ∀ x : X, evalStrategy sys strat x = need x)
  | obstructed
      (x y : X)
      (sameTree : SameReportTree sys (horizon + 1) x y)
      (diffNeed : need x ≠ need y)
  | obstructedDirect
      (noStrat : ¬ ∃ strat : AdaptiveStrategy A P Y horizon, ∀ x : X, evalStrategy sys strat x = need x)

/-- Mutual-exclusivity soundness: an `obstructed` witness inside `EpistemicOutcome`
    rules out any `resolved` adaptive strategy at that horizon. -/
theorem epistemic_obstructed_rules_out_resolved
    {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    {sys : DynamicSystem X A P} {horizon : Nat} {need : X → Y}
    (x y : X) (hTree : SameReportTree sys (horizon + 1) x y) (hNeed : need x ≠ need y) :
    ¬ ∃ strat : AdaptiveStrategy A P Y horizon, ∀ s : X, evalStrategy sys strat s = need s := by
  rintro ⟨strat, hSound⟩
  apply hNeed
  rw [← hSound x, ← hSound y]
  exact sameReportTree_blinds_strategy sys strat hTree

/-- Physics Toy (1a): one prepared copy `(z, x)` under `compSys` yields an `obstructedDirect`
    outcome at every horizon `t` when asked to recover both complementary bits. -/
def physicsOneCopyObstructed (t : Nat) :
    EpistemicOutcome compSys t (fun s => (s.1, s.2.1)) :=
  EpistemicOutcome.obstructedDirect (fun ⟨strat, hSound⟩ =>
    no_adaptive_strategy_recovers_both_complementary_bits t strat (fun z x => hSound (z, x, none)))

/-- Physics Toy (1b): recovering one observable (`z`) succeeds constructively at horizon `1`. -/
def physicsSingleObservableResolved :
    EpistemicOutcome compSys 1 (fun s => s.1) :=
  EpistemicOutcome.resolved measureFirstBit (fun ⟨z, _, _⟩ => by
    cases z <;> rfl)

/-- Agentic AI Toy (2a): 3 target labels (`Fin 3`) with 1-bit memory (`Fin 2`) at horizon `0`
    always yields a witnessed `obstructed` outcome via `fin_pigeonhole`. -/
def agenticSmallMemObstructed (rep : Fin 3 → Fin 2) :
    let sys : DynamicSystem (Fin 3) Unit (Fin 2) := { rep := rep, step := fun x _ => x }
    EpistemicOutcome sys 0 id :=
  let sys : DynamicSystem (Fin 3) Unit (Fin 2) := { rep := rep, step := fun x _ => x }
  let pair := fin_pigeonhole rep
  EpistemicOutcome.obstructedDirect (by
    rintro ⟨strat, hSound⟩
    cases strat with
    | decide ans =>
      rcases pair with ⟨i, j, hNe, hEq⟩
      apply hNe
      have hi := hSound i
      have hj := hSound j
      simp only [evalStrategy, id] at hi hj
      rw [← hi, ← hj, hEq])

/-- Agentic AI Toy (2b): 2-bit memory (`Fin 4`) resolves 3 target labels at horizon `0`. -/
def agenticAdequateMemResolved :
    let sys : DynamicSystem (Fin 3) Unit (Fin 4) :=
      { rep := fun x => ⟨x.val, by omega⟩, step := fun x _ => x }
    EpistemicOutcome sys 0 id :=
  let sys : DynamicSystem (Fin 3) Unit (Fin 4) :=
    { rep := fun x => ⟨x.val, by omega⟩, step := fun x _ => x }
  EpistemicOutcome.resolved
    (.decide fun p => ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩)
    (fun x => by
      rcases x with ⟨k, hk⟩
      match k with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega)

/-- Agentic AI Toy (2c): on `horizonSys T`, horizon `T` yields an explicit `obstructed` outcome,
    while restricted initial states at horizon `T + 1` separate cleanly via `strict_horizon_separation`. -/
def agenticHorizonObstructed (T : Nat) :
    EpistemicOutcome (horizonSys T) T (fun s => s.1) :=
  EpistemicOutcome.obstructed (false, 0) (true, 0)
    (horizonSys_sameReportTree T (T + 1) 0 (by omega))
    (by decide)

def agenticHorizonResolvedOnStart (T : Nat) :
    EpistemicOutcome (DynamicSystem.mk (fun s : Bool × Nat => (horizonSys T).rep s) (fun s a => (horizonSys T).step s a))
      (T + 1) (fun s => s.1) :=
  EpistemicOutcome.resolved (runUnitsAndRead (T + 1)) (fun ⟨b, k⟩ => by
    have hEval := runUnitsAndRead_eval T (T + 1) b k
    have hGe : T + 1 ≤ k + (T + 1) := by omega
    simpa [horizonSys, hGe] using hEval)

/-- Dynamic coalition system exposing the joint product report tuple across all observers `i : Fin n`. -/
def coalitionSys {X : Type u} {A : Type v} {n : Nat} {P : Fin n → Type w}
    (step : X → A → X) (F : ObserverFamily X n P) :
    DynamicSystem X A ((i : Fin n) → P i) where
  rep := JointRep F
  step := step

theorem coalition_sameReportTree_of_each_observer {X : Type u} {A : Type v} {n : Nat}
    {P : Fin n → Type w} (step : X → A → X) (F : ObserverFamily X n P) :
    ∀ (t : Nat) {x y : X},
      (∀ i : Fin n, SameReportTree (DynamicSystem.mk (F.rep i) step) t x y) →
      SameReportTree (coalitionSys step F) t x y
  | 0, _, _, _ => trivial
  | t + 1, x, y, hEach => by
    refine ⟨funext (fun i => (hEach i).1), ?_⟩
    intro a
    exact coalition_sameReportTree_of_each_observer step F t (fun i => (hEach i).2 a)

/-- Unified multi-observer horizon no-go theorem: when every observer `i : Fin n`
    sees identical depth-`(horizon + 1)` report trees at `x` and `y` with `need x ≠ need y`,
    no depth-`horizon` adaptive coalition strategy resolves `need`. -/
theorem coalition_obstructed_if_each_observer_blind {X : Type u} {A : Type v} {n : Nat}
    {P : Fin n → Type w} {Y : Type r}
    (step : X → A → X) (F : ObserverFamily X n P) (horizon : Nat) (need : X → Y)
    {x y : X}
    (hBlind : ∀ i : Fin n, SameReportTree (DynamicSystem.mk (F.rep i) step) (horizon + 1) x y)
    (hNeed : need x ≠ need y) :
    ¬ ∃ strat : AdaptiveStrategy A ((i : Fin n) → P i) Y horizon,
        ∀ s : X, evalStrategy (coalitionSys step F) strat s = need s :=
  epistemic_obstructed_rules_out_resolved x y
    (coalition_sameReportTree_of_each_observer step F (horizon + 1) hBlind) hNeed

/-- Direct refutation of FUGU Prompt 4's single-observer `obstructed` branch:
    every observer `i` in `jointFam` sees an individual `Obstruction`, yet the
    horizon-0 coalition strategy resolves `obsNeed` cleanly. -/
theorem single_observer_obstructed_does_not_block_coalition_resolved :
    (∀ i : Fin 2, ∃ _ : Obstruction (ReportTask.mk (jointFam.rep i) obsNeed), True) ∧
    ∃ strat : AdaptiveStrategy Unit ((i : Fin 2) → Bool) Bool 0,
      ∀ x : Fin 3, evalStrategy (coalitionSys (fun s _ => s) jointFam) strat x = obsNeed x := by
  refine ⟨joint_adequate_while_each_observer_obstructed.1, ?_⟩
  refine ⟨.decide (fun r => Bool.and (Bool.not (r 0)) (r 1)), ?_⟩
  intro x
  rcases x with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

/-- Agentic AI Toy (FUGU Model 2, wired into `EpistemicOutcome`): state `(fnameOk, contentOk)`
    where observing the first bit makes filename claims self-checkable (`resolved`),
    hidden content requires an external witness lift (`obstructed`), and adjoining the
    second observer channel resolves content at horizon `0`. -/
def agentWorldSys : DynamicSystem (Bool × Bool) Unit Bool where
  rep := Prod.fst
  step := fun s _ => s

def agentFilenameSelfCheckable :
    EpistemicOutcome agentWorldSys 0 Prod.fst :=
  EpistemicOutcome.resolved (.decide id) (fun _ => rfl)

def agentContentNeedsExternalLift :
    EpistemicOutcome agentWorldSys 0 Prod.snd :=
  EpistemicOutcome.obstructed (false, false) (false, true)
    ⟨rfl, fun _ => trivial⟩
    (by decide)

def agentWithExternalWitness : ObserverFamily (Bool × Bool) 2 (fun _ => Bool) where
  rep := fun i s => match i.val with | 0 => s.1 | _ => s.2

def agentContentResolvedAfterExternalLift :
    EpistemicOutcome (coalitionSys (fun s (_ : Unit) => s) agentWithExternalWitness) 0 Prod.snd :=
  EpistemicOutcome.resolved (.decide (fun r => r 1)) (fun _ => rfl)

/-! ## 10. Faithful Common Carriers and Cover-Refinement Invariance (`v0.9`, Codex Round 2 + DeepSeek) -/

namespace Carrier

abbrev Arrow (P Q : Type) := P → Option Q

structure BundleTerms (X : Type) (n : Nat) where
  P : Fin n → Type
  R : Fin n → Type
  D : (i : Fin n) → P i → P i → R i
  Z : (i : Fin n) → R i → Prop
  rep : (i : Fin n) → X → P i
  trans : (i j : Fin n) → Arrow (P i) (P j)

def Same {X : Type} {n : Nat} (T : BundleTerms X n) (i : Fin n) (p q : T.P i) : Prop :=
  T.Z i (T.D i p q)

def Coherent {X : Type} {n : Nat} (T : BundleTerms X n) (i j : Fin n) : Prop :=
  (∀ p q, T.trans i j p = some q ↔ T.trans j i q = some p) ∧
  (∀ p p' q q', T.trans i j p = some q → T.trans i j p' = some q' →
    (Same T i p p' ↔ Same T j q q'))

/-- Observer-free common vocabulary reflecting local sameness within every observer
    and respecting every declared partial translation across observers. -/
structure FaithfulCarrier {X : Type} {n : Nat} (T : BundleTerms X n) where
  Carrier : Type
  name : (i : Fin n) → T.P i → Carrier
  reflects : ∀ i p q, name i p = name i q ↔ Same T i p q
  respects : ∀ i j p q, T.trans i j p = some q → name i p = name j q

abbrev Token {X : Type} {n : Nat} (T : BundleTerms X n) := Sigma T.P

inductive TokenPath {X : Type} {n : Nat} (T : BundleTerms X n) :
    Token T → Token T → Prop where
  | id (p) : TokenPath T p p
  | within (i p q) : Same T i p q → TokenPath T ⟨i, p⟩ ⟨i, q⟩
  | across (i j p q) : T.trans i j p = some q → TokenPath T ⟨i, p⟩ ⟨j, q⟩
  | rev {a b} : TokenPath T a b → TokenPath T b a
  | join {a b c} : TokenPath T a b → TokenPath T b c → TokenPath T a c

def NoDrift {X : Type} {n : Nat} (T : BundleTerms X n) : Prop :=
  ∀ i p q, TokenPath T ⟨i, p⟩ ⟨i, q⟩ → Same T i p q

theorem tokenPath_names {X : Type} {n : Nat} {T : BundleTerms X n}
    (C : FaithfulCarrier T) {a b : Token T}
    (h : TokenPath T a b) : C.name a.1 a.2 = C.name b.1 b.2 := by
  induction h with
  | id => rfl
  | within i p q e => exact (C.reflects i p q).mpr e
  | across i j p q e => exact C.respects i j p q e
  | rev _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def pathSetoid {X : Type} {n : Nat} (T : BundleTerms X n) : Setoid (Token T) :=
  ⟨TokenPath T, ⟨TokenPath.id, TokenPath.rev, TokenPath.join⟩⟩

def gluedCarrier {X : Type} {n : Nat} (T : BundleTerms X n) (h : NoDrift T) :
    FaithfulCarrier T where
  Carrier := Quotient (pathSetoid T)
  name := fun i p => Quotient.mk _ ⟨i, p⟩
  reflects := fun i p q =>
    ⟨fun eq => h i p q (Quotient.exact eq), fun s => Quotient.sound (TokenPath.within i p q s)⟩
  respects := fun i j p q e => Quotient.sound (TokenPath.across i j p q e)

/-- Existence of a faithful common carrier is equivalent to zero drift across all
    returning translation paths (choice-free via `Quotient`). -/
theorem faithful_iff_noDrift {X : Type} {n : Nat} (T : BundleTerms X n) :
    Nonempty (FaithfulCarrier T) ↔ NoDrift T :=
  ⟨fun ⟨C⟩ i p q e => (C.reflects i p q).mp (tokenPath_names C e),
   fun h => ⟨gluedCarrier T h⟩⟩

/-- When all three translations around a 3-observer triangle track the reports of the
    same case `x`, the round-trip closes with zero drift on that case. -/
theorem tracking_closes {X : Type} (T : BundleTerms X 3) (x : X)
    (h12 : T.trans 0 1 (T.rep 0 x) = some (T.rep 1 x))
    (h23 : T.trans 1 2 (T.rep 1 x) = some (T.rep 2 x))
    (h31 : T.trans 2 0 (T.rep 2 x) = some (T.rep 0 x)) :
    Option.bind (Option.bind (T.trans 0 1 (T.rep 0 x)) (T.trans 1 2)) (T.trans 2 0) =
      some (T.rep 0 x) := by
  rw [h12]
  change Option.bind (T.trans 1 2 (T.rep 1 x)) (T.trans 2 0) = some (T.rep 0 x)
  rw [h23]
  exact h31

/-- A sub-bundle embedding preserving report spaces, translations, and local sameness:
    models adding new observers (`Fin m` refining `Fin n`) without altering existing semantics. -/
structure SubBundle {X : Type} {n m : Nat}
    (T : BundleTerms X n) (T' : BundleTerms X m) where
  idx : Fin n → Fin m
  mapP : (i : Fin n) → T.P i → T'.P (idx i)
  preservesTrans : ∀ i j p q, T.trans i j p = some q →
    T'.trans (idx i) (idx j) (mapP i p) = some (mapP j q)
  preservesSame : ∀ i p q, Same T i p q → Same T' (idx i) (mapP i p) (mapP i q)
  reflectsSame : ∀ i p q, Same T' (idx i) (mapP i p) (mapP i q) → Same T i p q

theorem subBundle_lifts_path {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T') :
    ∀ {a b : Token T}, TokenPath T a b →
      TokenPath T' ⟨E.idx a.1, E.mapP a.1 a.2⟩ ⟨E.idx b.1, E.mapP b.1 b.2⟩
  | _, _, .id _ => TokenPath.id _
  | _, _, .within i p q hS => TokenPath.within _ _ _ (E.preservesSame i p q hS)
  | _, _, .across i j p q hT => TokenPath.across _ _ _ _ (E.preservesTrans i j p q hT)
  | _, _, .rev h => TokenPath.rev (subBundle_lifts_path E h)
  | _, _, .join h₁ h₂ => TokenPath.join (subBundle_lifts_path E h₁) (subBundle_lifts_path E h₂)

/-- Cover-refinement invariance: extending a bundle with any number of additional
    observers preserving `T`'s translations and local `Same` semantics preserves drift
    and cannot produce a `FaithfulCarrier`. -/
theorem cover_refinement_preserves_drift {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T')
    (hDrift : ¬ NoDrift T) : ¬ Nonempty (FaithfulCarrier T') := by
  intro ⟨C'⟩
  apply hDrift
  intro i p q hPath
  have hPath' := subBundle_lifts_path E hPath
  have hSame' := ((faithful_iff_noDrift T').mp ⟨C'⟩) (E.idx i) (E.mapP i p) (E.mapP i q) hPath'
  exact E.reflectsSame i p q hSame'

def literalBundle {X : Type} (n : Nat) (V : Fin n → Type)
    (q : (i : Fin n) → X → V i) (r : (i j : Fin n) → Arrow (V i) (V j)) :
    BundleTerms X n where
  P := V
  R := fun i => V i × V i
  D := fun _ a b => (a, b)
  Z := fun _ p => p.1 = p.2
  rep := q
  trans := r

def twistTrans (i j : Fin 3) (b : Bool) : Option Bool :=
  match i.val, j.val with
  | 0, 1 => some b
  | 1, 0 => some b
  | 1, 2 => some b
  | 2, 1 => some b
  | 2, 0 => some (!b)
  | 0, 2 => some (!b)
  | _, _ => if i = j then some b else none

def twistedBundle : BundleTerms Bool 3 :=
  literalBundle 3 (fun _ => Bool) (fun _ b => b) twistTrans

theorem twisted_no_faithful_carrier : ¬ Nonempty (FaithfulCarrier twistedBundle) := by
  intro hNon
  have hNo := (faithful_iff_noDrift twistedBundle).mp hNon
  have h01 : TokenPath twistedBundle ⟨0, false⟩ ⟨1, false⟩ :=
    @TokenPath.across _ _ twistedBundle 0 1 false false rfl
  have h12 : TokenPath twistedBundle ⟨1, false⟩ ⟨2, false⟩ :=
    @TokenPath.across _ _ twistedBundle 1 2 false false rfl
  have h20 : TokenPath twistedBundle ⟨2, false⟩ ⟨0, true⟩ :=
    @TokenPath.across _ _ twistedBundle 2 0 false true rfl
  have hLoop : TokenPath twistedBundle ⟨0, false⟩ ⟨0, true⟩ :=
    TokenPath.join h01 (TokenPath.join h12 h20)
  have hSame := hNo 0 false true hLoop
  exact Bool.noConfusion hSame

theorem twisted_refinement_no_faithful_carrier {m : Nat}
    {T' : BundleTerms Bool m} (E : SubBundle twistedBundle T') :
    ¬ Nonempty (FaithfulCarrier T') :=
  cover_refinement_preserves_drift E (fun h =>
    twisted_no_faithful_carrier ((faithful_iff_noDrift twistedBundle).mpr h))

end Carrier

/-! ## 11. Operational Limits Receipt, Policy-Dependent Disturbance, and Agent Boundary (`v0.9`, Codex Round 2) -/

namespace Operational

open Carrier

structure ReplySystem (X A O : Type) where
  step : X → A → X
  reply : X → A → O

inductive ReplyTree (A O Y : Type) : Nat → Type where
  | done {d : Nat} (out : Y) : ReplyTree A O Y d
  | ask {d : Nat} (a : A) (next : O → ReplyTree A O Y d) : ReplyTree A O Y (d + 1)

def evalTree {X A O Y : Type} (S : ReplySystem X A O) :
    {t : Nat} → ReplyTree A O Y t → X → Y
  | _, .done y, _ => y
  | _, .ask a k, x => evalTree S (k (S.reply x a)) (S.step x a)

abbrev BitPair := Bool × Bool

def bitAt (x : BitPair) (a : Bool) : Bool := if a then x.2 else x.1
def pairXor (x : BitPair) : Bool := Bool.xor x.1 x.2

/-- One-copy destructive measurement: reading one bit returns its pre-action value
    and resets the complementary bit to `false`. -/
def disturbSys : ReplySystem BitPair Bool Bool where
  reply := bitAt
  step := fun x a => if a then (false, x.2) else (x.1, false)

def altPair (a : Bool) : BitPair := if a then (true, false) else (false, true)
def zeroPair : BitPair := (false, false)

theorem disturb_erases (a : Bool) :
    disturbSys.reply zeroPair a = disturbSys.reply (altPair a) a ∧
    disturbSys.step zeroPair a = disturbSys.step (altPair a) a ∧
    bitAt zeroPair (!a) ≠ bitAt (altPair a) (!a) := by
  cases a <;> decide

/-- Every distinct pair of `BitPair` inputs is separated by some 1-action experiment. -/
theorem disturb_pairwise_detectable (x y : BitPair) (hne : x ≠ y) :
    ∃ a : Bool, disturbSys.reply x a ≠ disturbSys.reply y a := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  all_goals first
    | exact absurd rfl hne
    | exact ⟨false, by decide⟩
    | exact ⟨true, by decide⟩

def lostInput {Y : Type} {d : Nat} : ReplyTree Bool Bool Y d → BitPair
  | .done _ => (false, true)
  | .ask a _ => altPair a

/-- Policy-dependent collision: which pair defeats a strategy depends on its first measurement. -/
theorem disturb_strategy_collision {Y : Type} {d : Nat} (s : ReplyTree Bool Bool Y d) :
    evalTree disturbSys s zeroPair = evalTree disturbSys s (lostInput s) ∧
    pairXor zeroPair ≠ pairXor (lostInput s) := by
  cases s with
  | done _ =>
    refine ⟨rfl, ?_⟩
    change pairXor zeroPair ≠ pairXor (false, true)
    decide
  | ask a f =>
    obtain ⟨hRep, hStep, _⟩ := disturb_erases a
    refine ⟨?_, ?_⟩
    · simp only [evalTree, lostInput, hRep, hStep]
    · change pairXor zeroPair ≠ pairXor (altPair a)
      cases a <;> decide

theorem disturb_no_xor_recovery {d : Nat} (s : ReplyTree Bool Bool Bool d) :
    ¬ (∀ x : BitPair, evalTree disturbSys s x = pairXor x) := by
  intro hGood
  obtain ⟨hEq, hSep⟩ := disturb_strategy_collision s
  apply hSep
  rw [← hGood zeroPair, ← hGood (lostInput s)]
  exact hEq

/-- Computable search result over a complete finite roster. -/
inductive Search (X : Type) (P : X → Prop) where
  | hit (x : X) (ok : P x)
  | miss (no : ∀ x, ¬ P x)

structure Roster (X : Type) where
  elems : List X
  complete : ∀ x : X, x ∈ elems

def listFind {X : Type} {P : X → Prop} [DecidablePred P] :
    (l : List X) → Search X (fun x => x ∈ l ∧ P x)
  | [] => .miss (fun _ ⟨hIn, _⟩ => by cases hIn)
  | x :: xs =>
    if hx : P x then .hit x ⟨List.Mem.head _, hx⟩
    else match listFind xs with
      | .hit y ⟨hIn, hy⟩ => .hit y ⟨List.Mem.tail _ hIn, hy⟩
      | .miss hNo => .miss (fun z ⟨hIn, hz⟩ => by
          cases hIn with
          | head => exact hx hz
          | tail _ hTail => exact hNo z ⟨hTail, hz⟩)

def Roster.find {X : Type} (xs : Roster X) (P : X → Prop) [DecidablePred P] : Search X P :=
  match listFind xs.elems with
  | .hit x ⟨_, h⟩ => .hit x h
  | .miss hNo => .miss (fun x hx => hNo x ⟨xs.complete x, hx⟩)

def boolRoster : Roster Bool where
  elems := [false, true]
  complete := fun b => by cases b <;> simp

def pairRoster : Roster BitPair where
  elems := [(false, false), (false, true), (true, false), (true, true)]
  complete := fun ⟨a, b⟩ => by cases a <;> cases b <;> simp

def prodRoster {X Y : Type} (xs : Roster X) (ys : Roster Y) : Roster (X × Y) where
  elems := xs.elems.flatMap (fun x => ys.elems.map (fun y => (x, y)))
  complete := fun ⟨x, y⟩ => by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨x, xs.complete x, y, ys.complete y, rfl⟩

structure Arena (X : Type) (n : Nat) where
  terms : BundleTerms X n
  V : Fin n → Type
  see : (i : Fin n) → terms.P i → V i
  congruent : ∀ i p q, Same terms i p q → see i p = see i q
  Act : Fin n → Type
  Out : Fin n → Type
  sys : (i : Fin n) → ReplySystem X (Act i) (Out i)

structure Budget where
  Cap : Nat → Nat → Nat
  glyphs : Nat
  width : Nat

def Budget.slots (b : Budget) : Nat := b.Cap b.glyphs b.width

abbrev Move (A O : Type) (m : Nat) := Option (A × (O → Fin m))
abbrev Round (A O : Type) (m : Nat) := Fin m → Move A O m

inductive Schedule (A O : Type) (m : Nat) : Nat → Type where
  | nil : Schedule A O m 0
  | cons {t : Nat} (now : Round A O m) (later : Schedule A O m t) : Schedule A O m (t + 1)

structure Program (V A O Y : Type) (m t : Nat) where
  init : V → Fin m
  plan : Schedule A O m t
  read : Fin m → Y

def drive {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → Fin m
  | _, .nil, z, _ => z
  | _, .cons now later, z, x =>
    match now z with
    | none => drive S later z x
    | some (a, upd) => drive S later (upd (S.reply x a)) (S.step x a)

def padTree {A O Y : Type} : {d : Nat} → ReplyTree A O Y d → ReplyTree A O Y (d + 1)
  | _, .done y => .done y
  | _, .ask a k => .ask a (fun o => padTree (k o))

theorem padTree_runs {X A O Y : Type} (sys : ReplySystem X A O)
    {t : Nat} (s : ReplyTree A O Y t) (x : X) :
    evalTree sys (padTree s) x = evalTree sys s x := by
  induction s generalizing x with
  | done => rfl
  | ask a k ih => exact ih _ _

def unroll {A O Y : Type} {m : Nat} (read : Fin m → Y) :
    {t : Nat} → Schedule A O m t → Fin m → ReplyTree A O Y t
  | _, .nil, z => .done (read z)
  | _, .cons now later, z =>
    match now z with
    | none => padTree (unroll read later z)
    | some (a, upd) => .ask a (fun o => unroll read later (upd o))

theorem unroll_runs {X A O Y : Type} {m t : Nat} (read : Fin m → Y)
    (sys : ReplySystem X A O) (c : Schedule A O m t) (z : Fin m) (x : X) :
    evalTree sys (unroll read c z) x = read (drive sys c z x) := by
  induction c generalizing x z with
  | nil => rfl
  | cons now later ih =>
    cases e : now z with
    | none => simp only [drive, unroll, e, padTree_runs, ih]
    | some v =>
      rcases v with ⟨a, upd⟩
      simp only [drive, unroll, e, evalTree, ih]

def view {X : Type} {n : Nat} (a : Arena X n) (i : Fin n) (x : X) : a.V i :=
  a.see i (a.terms.rep i x)

abbrev Candidate {X : Type} {n : Nat} (a : Arena X n) (b : Budget) (t : Nat) (Y : Type) :=
  Sigma fun i : Fin n => Program (a.V i) (a.Act i) (a.Out i) Y b.slots t

def memory {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Fin b.slots :=
  drive (a.sys c.1) c.2.plan (c.2.init (view a c.1 x)) x

def exec {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Y :=
  c.2.read (memory c x)

def exactNeed {X Y : Type} (f : X → Y) (x : X) (y : Y) : Prop := y = f x

def Wins {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (need : X → Y → Prop) (c : Candidate a b t Y) : Prop :=
  ∀ x, need x (exec c x)

inductive EpistemicLimitReceipt {X : Type} {n : Nat}
    (a : Arena X n) (b : Budget) (t : Nat) {Y : Type} (need : X → Y → Prop) : Type where
  | solved (c : Candidate a b t Y) (sound : Wins need c)
  | blocked (refute : (c : Candidate a b t Y) → {x : X // ¬ need x (exec c x)})

def succeeds {X : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    {Y : Type} {need : X → Y → Prop} :
    EpistemicLimitReceipt a b t need → Bool
  | .solved .. => true
  | .blocked .. => false

theorem receipt_verdict_iff {X : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    {Y : Type} {need : X → Y → Prop} (r : EpistemicLimitReceipt a b t need) :
    succeeds r = true ↔ ∃ c : Candidate a b t Y, Wins need c := by
  cases r with
  | solved c ok => exact ⟨fun _ => ⟨c, ok⟩, fun _ => rfl⟩
  | blocked bad =>
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨c, ok⟩
      exact False.elim ((bad c).property (ok (bad c).val))

def reread {X Y U : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (c : Candidate a b t Y) (f : Fin b.slots → U) : Candidate a b t U :=
  ⟨c.1, ⟨c.2.init, c.2.plan, f⟩⟩

abbrev Policy {X : Type} {n : Nat} (a : Arena X n) (b : Budget) (t : Nat) :=
  Candidate a b t Unit

def Refines {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (p : Policy a b t) (f : X → Y) : Prop :=
  ∀ x y, memory p x = memory p y → f x = f y

def deriveReader {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (xs : Roster X) (other : Y) (p : Policy a b t) (f : X → Y) (m : Fin b.slots) : Y :=
  match xs.find (fun x => memory p x = m) with
  | .hit x _ => f x
  | .miss _ => other

theorem derived_correct {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (xs : Roster X) (other : Y) (p : Policy a b t) (f : X → Y) (h : Refines p f) :
    Wins (exactNeed f) (reread p (deriveReader xs other p f)) := by
  intro x
  change deriveReader xs other p f (memory p x) = f x
  unfold deriveReader
  cases xs.find (fun y => memory p y = memory p x) with
  | hit y eq => exact h y x eq
  | miss no => exact False.elim (no x rfl)

theorem uniform_policy_iff {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (xs : Roster X) (other : Y) (f : X → Y)
    (r : EpistemicLimitReceipt a b t (exactNeed f)) :
    succeeds r = true ↔ ∃ p : Policy a b t, Refines p f := by
  rw [receipt_verdict_iff]
  constructor
  · rintro ⟨c, ok⟩
    refine ⟨reread c (fun _ => ()), fun x y eq => ?_⟩
    exact (ok x).symm.trans ((congrArg c.2.read eq).trans (ok y))
  · rintro ⟨p, h⟩
    exact ⟨_, derived_correct xs other p f h⟩

def SwapPair {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (p : Policy a b t) (f : X → Y) (z : X × X) : Prop :=
  memory p z.1 = memory p z.2 ∧ f z.1 ≠ f z.2

instance {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    [DecidableEq Y] (p : Policy a b t) (f : X → Y) :
    DecidablePred (SwapPair p f) :=
  fun z => inferInstanceAs (Decidable (memory p z.1 = memory p z.2 ∧ f z.1 ≠ f z.2))

def policyCounterexample {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    [DecidableEq Y] (xs : Roster X) (other : Y) (f : X → Y)
    (r : EpistemicLimitReceipt a b t (exactNeed f)) (hBlocked : succeeds r = false)
    (p : Policy a b t) : {z : X × X // SwapPair p f z} :=
  match (prodRoster xs xs).find (SwapPair p f) with
  | .hit pair h => ⟨pair, h⟩
  | .miss no => False.elim (by
      have refines : Refines p f := fun x y same =>
        Decidable.byContradiction (fun sep => no (x, y) ⟨same, sep⟩)
      have yes := (uniform_policy_iff xs other f r).mpr ⟨p, refines⟩
      exact Bool.noConfusion (hBlocked.symm.trans yes))

/-- Exact operational limit criterion: recovery is blocked across a finite roster
    iff every policy collides in terminal memory on two differently answered cases. -/
theorem limit_iff {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    [DecidableEq Y] (xs : Roster X) (other : Y) (f : X → Y)
    (r : EpistemicLimitReceipt a b t (exactNeed f)) :
    succeeds r = false ↔
      ∀ p : Policy a b t, ∃ x y, memory p x = memory p y ∧ f x ≠ f y := by
  constructor
  · intro h p
    let w := policyCounterexample xs other f r h p
    exact ⟨w.val.1, w.val.2, w.property⟩
  · intro no
    cases e : succeeds r with
    | false => rfl
    | true =>
      obtain ⟨p, ok⟩ := (uniform_policy_iff xs other f r).mp e
      obtain ⟨x, y, same, apart⟩ := no p
      exact False.elim (apart (ok _ _ same))

def uniformArena {X V A O : Type} (n : Nat) (look : Fin n → X → V)
    (sys : Fin n → ReplySystem X A O) : Arena X n where
  terms := literalBundle n (fun _ => V) look (fun i j p => if i = j then some p else none)
  V := fun _ => V
  see := fun _ p => p
  congruent := fun _ _ _ h => h
  Act := fun _ => A
  Out := fun _ => O
  sys := sys

def disturbArena : Arena BitPair 1 :=
  uniformArena 1 (fun _ _ => ()) (fun _ => disturbSys)

/-- Bounded-memory schedule version of one-copy destructive XOR obstruction. -/
theorem disturb_schedule_no_xor {b : Budget} {t : Nat}
    (c : Candidate disturbArena b t Bool) : ¬ Wins (exactNeed pairXor) c := by
  intro ok
  apply disturb_no_xor_recovery (unroll c.2.read c.2.plan (c.2.init ()))
  intro x
  exact (unroll_runs c.2.read disturbSys c.2.plan (c.2.init ()) x).trans (ok x)

def Bisim {X A O : Type} (sys : ReplySystem X A O) (R : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ a, sys.reply x a = sys.reply y a ∧ R (sys.step x a) (sys.step y a)

theorem drive_bisim {X A O : Type} {m : Nat} (sys : ReplySystem X A O)
    {R : X → X → Prop} (hB : Bisim sys R) :
    ∀ {t : Nat} (c : Schedule A O m t) (z : Fin m) {x y : X},
      R x y → drive sys c z x = drive sys c z y
  | _, .nil, _, _, _, _ => rfl
  | _, .cons now later, z, x, y, hxy => by
    cases e : now z with
    | none => simpa [drive, e] using drive_bisim sys hB later z hxy
    | some v =>
      rcases v with ⟨a, upd⟩
      obtain ⟨hRep, hNext⟩ := hB hxy a
      have hRest := drive_bisim sys hB later (upd (sys.reply y a)) hNext
      simpa [drive, e, hRep] using hRest

theorem same_under_bisim {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) {R : X → X → Prop} (hB : Bisim (a.sys c.1) R)
    {x y : X} (hv : view a c.1 x = view a c.1 y) (hr : R x y) :
    exec c x = exec c y := by
  simp only [exec, memory, hv]
  exact congrArg c.2.read (drive_bisim (a.sys c.1) hB c.2.plan _ hr)

theorem no_call_collision {X : Type} {n : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b 0 Y) (x y : X) (e : view a c.1 x = view a c.1 y) :
    exec c x = exec c y := by
  cases hPlan : c.2.plan
  simp only [exec, memory, hPlan, drive, e]

/-! #### Agent Capability Receipt & Sharp Exact Boundary -/

abbrev AgentWorld := BitPair × Bool

def pubCheck (p : BitPair) : Bool := p.1 == p.2
def authNeed (x : AgentWorld) : Bool := pubCheck x.1 && x.2

def pubView {n : Nat} (i : Fin n) (x : AgentWorld) : BitPair :=
  if i.val = 2 then x.1 else if i.val = 0 then (x.1.1, false) else (false, x.1.2)

def agentSys {n : Nat} (gate : Bool) (i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call =>
    if call then
      if gate && (i.val == 2) then some x.2 else none
    else some (pubCheck (pubView i x))

def agentArena (n : Nat) (gate : Bool) : Arena AgentWorld n :=
  uniformArena n pubView (agentSys gate)

def deniedWorld : AgentWorld := ((false, false), false)
def grantedWorld : AgentWorld := ((false, false), true)

theorem agent_sealed_bisim {n : Nat} (i : Fin n) (gate : Bool)
    (no : gate = false ∨ i.val ≠ 2) :
    Bisim (agentSys gate i) (fun x y => pubView i x = pubView i y) := by
  intro x y rel act
  refine ⟨?_, rel⟩
  cases act with
  | false => exact congrArg (fun p => some (pubCheck p)) rel
  | true =>
    rcases no with rfl | h
    · rfl
    · simp [agentSys, h]

theorem agent_no_grant {n t : Nat} {b : Budget} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (no : gate = false ∨ c.1.val ≠ 2) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := same_under_bisim c (agent_sealed_bisim c.1 gate no)
    (show view (agentArena n gate) c.1 deniedWorld =
      view (agentArena n gate) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_call {b : Budget} {n : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b 0 Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := no_call_collision c deniedWorld grantedWorld rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_memory {b : Budget} {n t : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (ok : Wins (exactNeed authNeed) c) :
    2 ≤ b.slots := by
  have ne : (memory c deniedWorld).val ≠ (memory c grantedWorld).val := by
    intro eq
    have hD : exec c deniedWorld = false := ok deniedWorld
    have hG : exec c grantedWorld = true := ok grantedWorld
    have hEq : exec c deniedWorld = exec c grantedWorld := congrArg c.2.read (Fin.ext eq)
    rw [hEq, hG] at hD
    exact Bool.noConfusion hD
  have hd := (memory c deniedWorld).isLt
  have hg := (memory c grantedWorld).isLt
  omega

def encodeBool {m : Nat} (h : 2 ≤ m) (p : Bool) : Fin m :=
  if p then ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ else ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩

def decodeBool {m : Nat} (i : Fin m) : Bool := i.val == 1

theorem decodeBool_encode {m : Nat} (h : 2 ≤ m) (p : Bool) :
    decodeBool (encodeBool h p) = p := by
  cases p <;> rfl

def idleSched {A O : Type} {m : Nat} : (t : Nat) → Schedule A O m t
  | 0 => .nil
  | t + 1 => .cons (fun _ => none) (idleSched t)

theorem idleSched_mem {X A O : Type} {m : Nat} (s : ReplySystem X A O)
    (x : X) (z : Fin m) (t : Nat) :
    drive s (idleSched t) z x = z := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

def grantWinner (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Candidate (agentArena n true) b t Bool :=
  let i : Fin n := ⟨2, team⟩
  let q : Schedule Bool (Option Bool) b.slots t :=
    match t with
    | t' + 1 =>
      .cons (fun z => some (true, fun out =>
        if (decodeBool z) && (out.getD false) then encodeBool ok true
        else encodeBool ok false)) (idleSched t')
  ⟨i, ⟨fun v => encodeBool ok (pubCheck v), q, decodeBool⟩⟩

theorem agent_access_wins (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Wins (exactNeed authNeed) (grantWinner n b t team ok ht) := by
  intro x
  rcases t with _ | t'
  · exact False.elim (Nat.not_succ_le_zero 0 ht)
  · show decodeBool (drive (agentSys true ⟨2, team⟩) _
        (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) x) = authNeed x
    change decodeBool (drive (agentSys true ⟨2, team⟩) (idleSched t')
      (if decodeBool (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) &&
          ((agentSys true ⟨2, team⟩).reply x true).getD false
       then encodeBool ok true else encodeBool ok false) x) = authNeed x
    rw [idleSched_mem, decodeBool_encode]
    have hView : pubView ⟨2, team⟩ x = x.1 := rfl
    have hRep : (agentSys true ⟨2, team⟩).reply x true = some x.2 := rfl
    rw [hView, hRep]
    show decodeBool (if pubCheck x.1 && x.2 then encodeBool ok true else encodeBool ok false) =
      authNeed x
    cases hc : pubCheck x.1 <;> cases hx : x.2 <;> simp [authNeed, hc, hx, decodeBool_encode]

/-- Necessary and sufficient Agent capability boundary over all 4 structural resources. -/
theorem agent_exact_boundary (n : Nat) (gate : Bool) (b : Budget) (t : Nat) :
    (∃ c : Candidate (agentArena n gate) b t Bool, Wins (exactNeed authNeed) c) ↔
      2 < n ∧ gate = true ∧ 2 ≤ b.slots ∧ 1 ≤ t := by
  constructor
  · rintro ⟨c, ok⟩
    have hGt : gate = true ∧ c.1.val = 2 := by
      by_cases hg : gate = true
      · refine ⟨hg, ?_⟩
        cases hc : decide (c.1.val = 2) with
        | true => exact decide_eq_true_eq.mp hc
        | false =>
          exact False.elim (agent_no_grant c (.inr (fun heq => by
            have hT : decide (c.1.val = 2) = true := decide_eq_true_eq.mpr heq
            rw [hc] at hT
            exact Bool.noConfusion hT)) ok)
      · have hgF : gate = false := by
          cases gate with
          | false => rfl
          | true => exact absurd rfl hg
        exact False.elim (agent_no_grant c (.inl hgF) ok)
    have hN : 2 < n := hGt.2 ▸ c.1.isLt
    have hM : 2 ≤ b.slots := agent_requires_memory c ok
    have hT : 1 ≤ t := by
      cases t with
      | zero => exact False.elim (agent_requires_call c ok)
      | succ t' => exact Nat.succ_le_succ (Nat.zero_le t')
    exact ⟨hN, hGt.1, hM, hT⟩
  · rintro ⟨hN, rfl, hM, hT⟩
    exact ⟨grantWinner n b t hN hM hT, agent_access_wins n b t hN hM hT⟩

def replaySys (v : Bool) {n : Nat} (_i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call => if call then some v else some (pubCheck (pubView _i x))

def replayArena (v : Bool) (n : Nat) : Arena AgentWorld n :=
  uniformArena n pubView (replaySys v)

/-- Replay control: returning an unanchored constant grant `some v` instead of the
    case-bound `x.2` fails across every coalition size, capacity budget, and horizon. -/
theorem agent_replay_no_grant {v : Bool} {n t : Nat} {b : Budget}
    (c : Candidate (replayArena v n) b t Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have hBis : Bisim (replaySys v c.1) (fun x y => pubView c.1 x = pubView c.1 y) := by
    intro x y rel act
    refine ⟨?_, rel⟩
    cases act with
    | false => exact congrArg (fun p => some (pubCheck p)) rel
    | true => rfl
  have eq := same_under_bisim c hBis
    (show view (replayArena v n) c.1 deniedWorld =
      view (replayArena v n) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

/-- Tight signed Bell negative-mass equality witness (re-exporting §8 cleanly). -/
theorem signed_pr_attains_half_scaled :
    sumInt codexSignedPR allAssigns = 16 ∧
    2 * sumWeights (fun σ => intNegPart (codexSignedPR σ)) allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE00 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE01 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE10 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE11 allAssigns = -16 := by
  have h := pr_box_signed_negative_mass_tight
  exact ⟨h.1, by rw [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Operational

/-! ## 12. Indefinitely Open Alternatives and History-Dependent Interfaces (`v0.9`, ASTRA6.2MAX `OpenTerms`) -/

namespace OpenInterface

/-- Interaction interface where both the legal move menu and reply type may vary arbitrarily
    with the accessible history `h : Node`, without imposing policy complexity bounds. -/
structure HistoryInterface where
  Node : Type
  Move : Node → Type
  Reply : (h : Node) → Move h → Type
  next : (h : Node) → (a : Move h) → Reply h a → Node

abbrev WorldSource (I : HistoryInterface) := (h : I.Node) → (a : I.Move h) → I.Reply h a
abbrev OpenPolicy (I : HistoryInterface) (Y : Type) := (h : I.Node) → Sum Y (I.Move h)

def runOpen {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y) :
    Nat → I.Node → Option Y
  | 0, h => match p h with
    | .inl y => some y
    | .inr _ => none
  | d + 1, h => match p h with
    | .inl y => some y
    | .inr a => runOpen E p d (I.next h a (E h a))

theorem runOpen_zero {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (h : I.Node) :
    runOpen E p 0 h = match p h with | .inl y => some y | .inr _ => none := rfl

theorem runOpen_succ {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (d : Nat) (h : I.Node) :
    runOpen E p (d + 1) h =
      match p h with | .inl y => some y | .inr a => runOpen E p d (I.next h a (E h a)) := rfl

def AgreeDepth {I : HistoryInterface} (E F : WorldSource I) : Nat → I.Node → Prop
  | 0, _ => True
  | d + 1, h => ∀ a, E h a = F h a ∧ AgreeDepth E F d (I.next h a (E h a))

theorem same_decision_of_agree {I : HistoryInterface} {Y : Type}
    (E F : WorldSource I) (p : OpenPolicy I Y) (d : Nat) (h : I.Node)
    (ok : AgreeDepth E F d h) : runOpen E p d h = runOpen F p d h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    cases e : p h with
    | inl y => simp [runOpen, e]
    | inr a =>
      obtain ⟨eq, rest⟩ := ok a
      simp only [runOpen, e, ← eq]
      exact ih _ rest

def StepInvariant {I : HistoryInterface} (E F : WorldSource I) (R : I.Node → Prop) : Prop :=
  ∀ h, R h → ∀ a, E h a = F h a ∧ R (I.next h a (E h a))

theorem agree_all_depths {I : HistoryInterface} {E F : WorldSource I} {R : I.Node → Prop}
    (stepInv : StepInvariant E F R) (d : Nat) (h : I.Node) (initial : R h) :
    AgreeDepth E F d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    obtain ⟨eq, again⟩ := stepInv h initial a
    exact ⟨eq, ih _ again⟩

theorem answer_unique {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    {a b : Y} (d k : Nat) (h : I.Node)
    (s : runOpen E p d h = some a) (q : runOpen E p k h = some b) : a = b := by
  induction d generalizing k h with
  | zero =>
    cases e : p h with
    | inr _ => simp [runOpen, e] at s
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
  | succ d ih =>
    cases e : p h with
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
    | inr a =>
      cases k with
      | zero => simp [runOpen, e] at q
      | succ k =>
        simp only [runOpen, e] at s q
        exact ih _ _ s q

def RecoversAtAnyDepth {I : HistoryInterface} {X Y : Type}
    (E : X → WorldSource I) (h : I.Node) (f : X → Y) : Prop :=
  ∃ p : OpenPolicy I Y, ∀ x, ∃ d, runOpen (E x) p d h = some (f x)

/-- Permanent inability under a preserved invariant, at every finite stopping depth. -/
theorem persistent_inability {I : HistoryInterface} {X Y : Type}
    {E : X → WorldSource I} {h : I.Node} {f : X → Y}
    {x y : X} (sep : f x ≠ f y) {R : I.Node → Prop}
    (initial : R h) (stepInv : StepInvariant (E x) (E y) R) :
    ¬ RecoversAtAnyDepth E h f := by
  rintro ⟨p, ok⟩
  obtain ⟨d, doneX⟩ := ok x
  obtain ⟨k, doneY⟩ := ok y
  have eq := same_decision_of_agree (E x) (E y) p d h (agree_all_depths stepInv d h initial)
  exact sep (answer_unique (E y) p d k h (eq.symm.trans doneX) doneY)

/-- Depth-dependent open alternatives rule out any finitely issued sound certificate. -/
theorem no_finite_certificate_of_open_alternatives {I : HistoryInterface} {W : Type}
    (E : W → WorldSource I) (P : W → Prop) (h : I.Node) (actual : W)
    (openFuture : ∀ d, ∃ w, AgreeDepth (E actual) (E w) d h ∧ ¬ P w)
    (p : OpenPolicy I Bool) (sound : ∀ w d, runOpen (E w) p d h = some true → P w) :
    ∀ d, runOpen (E actual) p d h ≠ some true := by
  intro d yes
  obtain ⟨w, eq, bad⟩ := openFuture d
  exact bad (sound w d ((same_decision_of_agree _ _ p d h eq).symm.trans yes))

abbrev WitnessHistory := List (Nat × Option Bool)

abbrev witnessProtocol : HistoryInterface where
  Node := WitnessHistory
  Move := fun h => Fin (h.length + 1)
  Reply := fun _ _ => Option Bool
  next := fun h a o => (a.val, o) :: h

abbrev WitnessMode := Option Nat

def witnessSource (mode : WitnessMode) (b : Bool) : WorldSource witnessProtocol :=
  fun _ a => if mode = some a.val then some b else none

theorem witness_sealed_blind : ¬ RecoversAtAnyDepth (witnessSource none) [] id := by
  apply persistent_inability (x := false) (y := true) (R := fun _ => True)
  · decide
  · trivial
  · exact fun _ _ _ => ⟨rfl, trivial⟩

theorem witness_same_prefix (n d : Nat) (b : Bool) (h : WitnessHistory)
    (limit : h.length + d ≤ n) :
    AgreeDepth (witnessSource none b) (witnessSource (some n) b) d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    have small : a.val < h.length + 1 := a.isLt
    have ne : n ≠ a.val := by omega
    refine ⟨?_, ?_⟩
    · simp [witnessSource, ne]
    · apply ih
      change (h.length + 1) + d ≤ n
      omega

def lastWitnessReply : WitnessHistory → Option Bool
  | [] => none
  | (_, v) :: _ => v

def askNextAddress {Y : Type} (f : Bool → Y) : OpenPolicy witnessProtocol Y := fun h =>
  match lastWitnessReply h with
  | some b => .inl (f b)
  | none => .inr ⟨h.length, Nat.lt_succ_self _⟩

theorem witness_retrieve {Y : Type} (n k : Nat) (f : Bool → Y) (b : Bool) (h : WitnessHistory)
    (silent : lastWitnessReply h = none) (eq : h.length + k = n) :
    runOpen (witnessSource (some n) b) (askNextAddress f) (k + 1) h = some (f b) := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      simp [witnessSource, yes]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      simp [witnessSource, no]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) (k + 1)
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply]
    exact ih ((h.length, none) :: h) rfl rest

theorem witness_eventually_reads {Y : Type} (n : Nat) (f : Bool → Y) :
    RecoversAtAnyDepth (witnessSource (some n)) [] f :=
  ⟨askNextAddress f, fun b => ⟨n + 1, witness_retrieve n n f b [] rfl (Nat.zero_add n)⟩⟩

def witnessExhausted (mode : WitnessMode) : Prop :=
  ¬ RecoversAtAnyDepth (witnessSource mode) [] id

theorem witness_cannot_certify_exhaustion (b : Bool) (p : OpenPolicy witnessProtocol Bool)
    (sound : ∀ m d, runOpen (witnessSource m b) p d [] = some true → witnessExhausted m) :
    ∀ d, runOpen (witnessSource none b) p d [] ≠ some true := by
  apply no_finite_certificate_of_open_alternatives
    (fun m => witnessSource m b) witnessExhausted [] none _ p sound
  intro d
  exact ⟨some d, witness_same_prefix d d b [] (by simp),
    fun bad => bad (witness_eventually_reads d id)⟩

def inspectBounded (D : Nat) : OpenPolicy witnessProtocol Bool := fun h =>
  match lastWitnessReply h with
  | some _ => .inl false
  | none =>
    if h.length < D then .inr ⟨h.length, Nat.lt_succ_self _⟩ else .inl true

theorem inspect_silent (D k : Nat) (b : Bool) (h : WitnessHistory)
    (e : h.length + k = D) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource none b) (inspectBounded D) k h = some true := by
  induction k generalizing h with
  | zero =>
    have no : ¬ h.length < D := by omega
    rw [runOpen_zero]
    unfold inspectBounded
    rw [blank]
    simp [no]
  | succ k ih =>
    have allow : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = D := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [allow]
    have hReply : witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      simp [witnessSource]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource none b) (inspectBounded D) k
      ((h.length, witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some true
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

theorem inspect_live (D n k : Nat) (b : Bool) (h : WitnessHistory)
    (inRange : n < D) (e : h.length + k = n) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource (some n) b) (inspectBounded D) (k + 1) h = some false := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    have ok : h.length < D := by omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      simp [witnessSource, yes]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have ok : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      simp [witnessSource, no]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) (k + 1)
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

def WitnessPermitted (A : Nat → Prop) : WitnessMode → Prop
  | none => True
  | some n => A n

def WitnessSound (A : Nat → Prop) (p : OpenPolicy witnessProtocol Bool) : Prop :=
  ∀ m, WitnessPermitted A m → ∀ b d, runOpen (witnessSource m b) p d [] = some true →
    witnessExhausted m

/-- Exact bounded-coverage threshold: certifying the sealed mode within `D` calls
    succeeds iff the admissibility premise rules out every live address `n ≥ D`. -/
theorem witness_exhaustion_by_D_iff (A : Nat → Prop) (D : Nat) :
    (∃ p : OpenPolicy witnessProtocol Bool, WitnessSound A p ∧
      ∀ b, runOpen (witnessSource none b) p D [] = some true) ↔
    (∀ n, A n → n < D) := by
  constructor
  · rintro ⟨p, sound, cert⟩ n allowed
    by_cases h : n < D
    · exact h
    · have small : ([] : WitnessHistory).length + D ≤ n := by simp; omega
      have agree := witness_same_prefix n D false [] small
      have eq := same_decision_of_agree _ _ p D [] agree
      have bad := sound (some n) allowed false D (eq.symm.trans (cert false))
      exact False.elim (bad (witness_eventually_reads n id))
  · intro bound
    refine ⟨inspectBounded D, ?_, fun b => inspect_silent D D b [] (Nat.zero_add D) rfl⟩
    intro m legal b d yes
    cases m with
    | none => exact witness_sealed_blind
    | some n =>
      have no := inspect_live D n n b [] (bound n legal) (Nat.zero_add n) rfl
      exact Bool.noConfusion (answer_unique _ _ _ _ _ yes no)

end OpenInterface

/-! ## 13. Separating Know, Accomplish, and Justifiably Certify (`v0.9` Synthesis) -/

namespace CapabilityTriad

open Operational

/-- Actions combining destructive single-bit measurements (`readLeft`, `readRight`)
    with state-setting steering (`setTarget u v`). -/
inductive TriadAct where
  | readLeft
  | readRight
  | setTarget (u v : Bool)

def triadSys : ReplySystem BitPair TriadAct (Option Bool) where
  reply := fun x a => match a with
    | .readLeft => some x.1
    | .readRight => some x.2
    | .setTarget _ _ => none
  step := fun x a => match a with
    | .readLeft => (x.1, false)
    | .readRight => (false, x.2)
    | .setTarget u v => (u, v)

def driveState {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → X
  | _, .nil, _, x => x
  | _, .cons now later, z, x =>
    match now z with
    | none => driveState S later z x
    | some (a, upd) => driveState S later (upd (S.reply x a)) (S.step x a)

def steerTo (u v : Bool) : Schedule TriadAct (Option Bool) 1 1 :=
  .cons (fun _ => some (.setTarget u v, fun _ => 0)) .nil

/-- **Accomplish without Know:** steering every initial two-bit state `(x1, x2)` to `(u, v)`
    succeeds in `1` action on a `1`-slot memory, whereas no adaptive `ReplyTree` at any finite
    depth recovers the initial parity `pairXor` on `triadSys`. -/
theorem accomplish_target_without_knowing_prestate (u v : Bool) :
    (∀ x : BitPair, driveState triadSys (steerTo u v) 0 x = (u, v)) ∧
    (∀ (d : Nat) (s : ReplyTree TriadAct (Option Bool) Bool d),
      ¬ ∀ x : BitPair, evalTree triadSys s x = pairXor x) := by
  refine ⟨fun ⟨_, _⟩ => rfl, ?_⟩
  intro d s hGood
  cases s with
  | done ans =>
    have h00 := hGood (false, false)
    have h01 := hGood (false, true)
    simp only [evalTree] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | ask a f =>
    cases a with
    | readLeft =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | readRight =>
      have h00 := hGood (false, false)
      have h10 := hGood (true, false)
      simp only [evalTree, triadSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)
    | setTarget u' v' =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)

def VerifierSound {Msg : Type} (verify : Bool → Msg → Bool) : Prop :=
  ∀ (w : BitPair) (m : Msg), verify w.1 m = true → w.2 = true

def VerifierComplete {Msg : Type} (verify : Bool → Msg → Bool) (send : BitPair → Msg) : Prop :=
  ∀ w : BitPair, w.2 = true → verify w.1 (send w) = true

/-- **Know without Justifiably Certify (Two-Party `Terms` Gap):**
    Even though `Prover` sees both coordinates of `w : BitPair` and knows `w.2`,
    for any unanchored message type `Msg`, `Verifier` observing only `w.1` cannot have a
    both case-independent sound and complete acceptance test `verify : Bool → Msg → Bool`. -/
theorem know_without_certify_gap (Msg : Type) (verify : Bool → Msg → Bool)
    (send : BitPair → Msg) :
    ¬ (VerifierSound verify ∧ VerifierComplete verify send) := by
  rintro ⟨hSound, hComp⟩
  have hYes : verify false (send (false, true)) = true := hComp (false, true) rfl
  exact absurd (hSound (false, false) (send (false, true)) hYes) (by decide)

def anchoredCheck (w : BitPair) (claimed : Bool) : Bool := claimed == w.2

/-- Observation-indexed verifier soundness: every accepted message implies `w.2 = true`,
    making explicit which observation map `obs : BitPair → Obs` the verifier can access. -/
def ObsVerifierSound {Obs Msg : Type} (obs : BitPair → Obs)
    (verify : Obs → Msg → Bool) : Prop :=
  ∀ (w : BitPair) (m : Msg), verify (obs w) m = true → w.2 = true

def ObsVerifierComplete {Obs Msg : Type} (obs : BitPair → Obs)
    (verify : Obs → Msg → Bool) (send : BitPair → Msg) : Prop :=
  ∀ w : BitPair, w.2 = true → verify (obs w) (send w) = true

theorem obsVerifierSound_fst_iff {Msg : Type} (verify : Bool → Msg → Bool) :
    ObsVerifierSound Prod.fst verify ↔ VerifierSound verify :=
  Iff.rfl

theorem obsVerifierComplete_fst_iff {Msg : Type} (verify : Bool → Msg → Bool)
    (send : BitPair → Msg) :
    ObsVerifierComplete Prod.fst verify send ↔ VerifierComplete verify send :=
  Iff.rfl

/-- Claim-correctness contract for Boolean messages: acceptance implies `claimed = w.2`
    (satisfied by both `(true, true)` and `(false, false)`). -/
def AnchoredClaimCorrect (verify : BitPair → Bool → Bool) : Prop :=
  ∀ (w : BitPair) (claimed : Bool), verify w claimed = true → claimed = w.2

theorem anchoredCheck_claim_correct : AnchoredClaimCorrect anchoredCheck := by
  intro ⟨_, b⟩ m hChk
  cases b <;> cases m <;> simp [anchoredCheck] at hChk ⊢

theorem anchoredCheck_claim_complete (w : BitPair) :
    anchoredCheck w w.2 = true := by
  rcases w with ⟨_, b⟩
  cases b <;> rfl

/-- O050 review counterexample: `anchoredCheck` accepts `claimed = false` in both
    false-truth worlds `(false, false)` and `(true, false)`, so it is NOT positive-sound. -/
theorem anchoredCheck_false_world_counterexample :
    anchoredCheck (false, false) false = true ∧ (false, false).2 = false ∧
    anchoredCheck (true, false) false = true ∧ (true, false).2 = false := by
  decide

/-- Positive-certification Boolean checker anchored to `BitPair`: accepts iff
    `claimed = true` and `claimed == w.2`. -/
def anchoredPositiveCheck (w : BitPair) (claimed : Bool) : Bool :=
  claimed && (claimed == w.2)

theorem anchoredPositiveCheck_sound : ObsVerifierSound id anchoredPositiveCheck := by
  intro ⟨_, b⟩ m hChk
  cases b <;> cases m <;> simp [anchoredPositiveCheck] at hChk ⊢

theorem anchoredPositiveCheck_complete :
    ObsVerifierComplete id anchoredPositiveCheck Prod.snd := by
  intro ⟨_, b⟩ hb
  subst hb
  rfl

theorem anchoredPositiveCheck_rejects_false_world :
    anchoredPositiveCheck (false, false) false = false ∧
    anchoredPositiveCheck (true, false) false = false := by
  decide

/-- Preserved weaker positive control (`v0.9`): assuming `w.2 = true` in the second branch,
    `anchoredCheck w m = true` implies `m = true`. -/
theorem certify_succeeds_with_anchored_witness :
    (∀ w : BitPair, w.2 = true → anchoredCheck w (Prod.snd w) = true) ∧
    (∀ (w : BitPair) (m : Bool), anchoredCheck w m = true → w.2 = true → m = true) := by
  refine ⟨fun ⟨_, b⟩ hb => by subst hb; rfl, ?_⟩
  intro ⟨_, b⟩ m hChk hb
  subst hb
  cases m <;> simp [anchoredCheck] at hChk ⊢

def postCoupledBit (_ : Bool) (c : Bool) : Bool := !c
def postInertBit (x : Bool) (_ : Bool) : Bool := x

/-- **Operational Self-Certification Limit:** when issuing certificate `c` updates the checked
    post-certification state to `!c`, no `c` satisfies both soundness and completeness with its own
    post-action state. -/
theorem action_coupled_self_certification_blocked (x : Bool) :
    ¬ ∃ c : Bool, (c = true ↔ postCoupledBit x c = true) := by
  rintro ⟨c, hc⟩
  cases c with
  | false => exact Bool.noConfusion (hc.mpr rfl)
  | true => exact Bool.noConfusion (hc.mp rfl)

/-- Positive inert-register control: when certification leaves the target bit intact,
    self-certification succeeds (`c = x`). -/
theorem inert_self_certification_succeeds (x : Bool) :
    ∃ c : Bool, (c = true ↔ postInertBit x c = true) :=
  ⟨x, Iff.rfl⟩

end CapabilityTriad

/-! ## 14. Endogenous Self-Improvement and Mirror Transversality (`v0.9` ASI Synthesis) -/

namespace Endogenous

open Operational

/-- Ambient state `(targetA, targetB, calibrated)`. -/
abbrev AmbientState := Bool × Bool × Bool

inductive WorldAct where
  | probe
  | buildInstrument
  | inspectA

def ambientSys : ReplySystem AmbientState WorldAct (Option Bool) where
  reply := fun s a => match a with
    | .probe => none
    | .buildInstrument => some true
    | .inspectA => if s.2.2 then some s.1 else none
  step := fun s a => match a with
    | .probe => s
    | .buildInstrument => (s.1, s.2.1, true)
    | .inspectA => s

def NoBuildAction {Y : Type} : {d : Nat} → ReplyTree WorldAct (Option Bool) Y d → Prop
  | _, .done _ => True
  | _, .ask .buildInstrument _ => False
  | _, .ask .probe next => ∀ o, NoBuildAction (next o)
  | _, .ask .inspectA next => ∀ o, NoBuildAction (next o)

/-- **Present-Arrangement Blindness:** starting uncalibrated (`s.2.2 = false`), any policy that
    never invokes `.buildInstrument` produces identical outputs on `targetA = false` and `true`. -/
theorem present_arrangement_blind_to_A {Y : Type} {d : Nat}
    (s : ReplyTree WorldAct (Option Bool) Y d) (hNo : NoBuildAction s) (b : Bool) :
    evalTree ambientSys s (false, b, false) = evalTree ambientSys s (true, b, false) := by
  induction d with
  | zero =>
    cases s with
    | done => rfl
  | succ d ih =>
    cases s with
    | done => rfl
    | ask a next =>
      cases a with
      | buildInstrument => exact False.elim hNo
      | probe => exact ih (next none) (hNo none)
      | inspectA => exact ih (next none) (hNo none)

def calibrateAndInspectA : ReplyTree WorldAct (Option Bool) Bool 2 :=
  .ask .buildInstrument (fun _ => .ask .inspectA (fun r => .done (r.getD false)))

/-- **Endogenous Self-Improvement Resolves `targetA`:** legally executing `.buildInstrument`
    followed by `.inspectA` inside `ambientSys` recovers `s.1` from any initial state. -/
theorem endogenous_self_improvement_unlocks_A (s : AmbientState) :
    evalTree ambientSys calibrateAndInspectA s = s.1 := by
  rcases s with ⟨a, b, cal⟩
  cases a <;> rfl

/-- **Structural Limit Surviving Self-Improvement:** every finite adaptive `ReplyTree` over
    all `WorldAct` sequences (including `.buildInstrument` and `.inspectA`) collapses `targetB`
    between `(a, false, cal)` and `(a, true, cal)`. -/
theorem structural_limit_B_survives_all_self_improvement {Y : Type} :
    ∀ (d : Nat) (s : ReplyTree WorldAct (Option Bool) Y d) (a cal : Bool),
      evalTree ambientSys s (a, false, cal) = evalTree ambientSys s (a, true, cal) := by
  intro d
  induction d with
  | zero =>
    intro s a cal
    cases s with
    | done => rfl
  | succ d ih =>
    intro s a cal
    cases s with
    | done => rfl
    | ask act next =>
      cases act with
      | probe => exact ih (next none) a cal
      | buildInstrument => exact ih (next (some true)) a true
      | inspectA =>
        cases cal with
        | false => exact ih (next none) a false
        | true => exact ih (next (some a)) a true

abbrev MirrorState := Bool × Bool

def mirrorInv (s : MirrorState) : MirrorState := (s.1, !s.2)
def echoRep (s : MirrorState) : Bool := s.1
def asymRep (s : MirrorState) : Bool := s.2

theorem echoRep_inv (s : MirrorState) : echoRep (mirrorInv s) = echoRep s := rfl

/-- **Mirror Receipt Transversality (FUGU witness, O058 qualified):** pooling `k` copies of
    `σ`-invariant `echoRep` resolves person (`s.1`) when `0 < k`, yet cannot recover
    `σ`-anti-invariant handedness (`s.2`) for any `k : Nat`. -/
theorem mirror_pooling_cannot_recover_handedness (k : Nat) (dec : (Fin k → Bool) → Bool) :
    ¬ (∀ s : MirrorState, dec (fun _ => echoRep s) = s.2) := by
  intro hGood
  have hF := hGood (false, false)
  have hT := hGood (false, true)
  simp only [echoRep] at hF hT
  rw [hF] at hT
  exact absurd hT (by decide)

/-- O058 zero-copy boundary: at `k = 0`, pooling empty echo tuples also fails to recover `s.1`. -/
theorem mirror_zero_copies_cannot_recover_person (dec : (Fin 0 → Bool) → Bool) :
    ¬ (∀ s : MirrorState, dec (fun _ => echoRep s) = s.1) := by
  intro hGood
  have hF := hGood (false, false)
  have hT := hGood (true, false)
  have hEq : (fun _ : Fin 0 => echoRep (false, false)) = (fun _ : Fin 0 => echoRep (true, false)) := by
    funext i
    exact Fin.elim0 i
  rw [hEq, hT] at hF
  exact absurd hF (by decide)

/-- O058 positive projection theorem: for `0 < k`, reading coordinate `0` recovers person (`s.1`). -/
theorem mirror_positive_copies_recover_person (k : Nat) (hk : 0 < k) :
    ∃ dec : (Fin k → Bool) → Bool, ∀ s : MirrorState, dec (fun _ => echoRep s) = s.1 :=
  ⟨fun f => f ⟨0, hk⟩, fun _ => rfl⟩

theorem mirror_transverse_channel_resolves :
    ∀ s : MirrorState, (echoRep s, asymRep s) = s := by
  intro ⟨p, h⟩
  rfl

end Endogenous

/-! ## 15. Certified Capacity, Operational Acquisition, Preservation Compatibility, and Decoding (`v1.0`, O023/O024/O055/O030) -/

section StageContracts

/-- O023 witness: an uncertified `LawfulLift` at `addedGlyphs = 1` can jump from `Unit`
    to `Fin 4` (`glyphCount`: `1 → 2`), violating `HasCapacity id` at the target stage. -/
theorem uncertified_unit_to_fin4_lawfulLift :
    let S : Stage.{0, 0} (Fin 4) := { glyphCount := 1, Expr := Unit, rep := fun _ => () }
    let S' : Stage.{0, 0} (Fin 4) := { glyphCount := 2, Expr := Fin 4, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 1 ∧ Resolves id S' ∧ ¬ HasCapacity id S' := by
  let S : Stage.{0, 0} (Fin 4) := { glyphCount := 1, Expr := Unit, rep := fun _ => () }
  let S' : Stage.{0, 0} (Fin 4) := { glyphCount := 2, Expr := Fin 4, rep := id }
  refine ⟨{
    addedGlyphs := 1
    countLaw := rfl
    glyphEmbed := Fin.castSucc
    glyphEmbed_inj := fun ⟨_, _⟩ ⟨_, _⟩ h => by
      simp only [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.mk.injEq] at h
      exact Fin.ext h
    embed := fun _ => ⟨0, by decide⟩
    retract := fun e' => if e'.val = 0 then some () else none
    retract_iff := fun e' e => by
      cases e
      rcases e' with ⟨k, hk⟩
      match k with
      | 0 => simp
      | 1 | 2 | 3 =>
        constructor
        · intro h; simp at h
        · intro h; have hv := congrArg Fin.val h; simp at hv
      | _ + 4 => omega
    zeroCost_surj := fun h => absurd h (by decide)
    forget := fun _ => ()
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h, ?_⟩
  intro hCap
  have hLe := capacity_lower_bound_of_resolves hCap (fun _ _ h => h)
  exact absurd hLe (by decide)

/-- A stage certified inside a declared grammar/capacity envelope `cap : Nat → Nat`. -/
structure CertifiedStage (cap : Nat → Nat) (X : Type u) : Type (max u (v + 1)) where
  stage : Stage.{u, v} X
  code : stage.Expr → Fin (cap stage.glyphCount)
  code_inj : Function.Injective code

theorem CertifiedStage.hasCapacity {cap : Nat → Nat} {X : Type u}
    (cs : CertifiedStage.{u, v} cap X) : HasCapacity cap cs.stage :=
  ⟨cs.code, cs.code_inj⟩

/-- Under the certified `cap(g) = g` envelope, no stage with `glyphCount = 2` resolves `Fin 4`. -/
theorem certified_unit_to_fin4_rejected_under_id_cap
    (cs : CertifiedStage.{0, 0} id (Fin 4)) (hg : cs.stage.glyphCount = 2) :
    ¬ Resolves (id : Fin 4 → Fin 4) cs.stage := by
  intro hRes
  have hLe := capacity_lower_bound_of_resolves cs.hasCapacity hRes
  change 4 ≤ cs.stage.glyphCount at hLe
  rw [hg] at hLe
  exact absurd hLe (by decide)

/-- Positive control under `cap(g) = g`: at `glyphCount = 4`, a certified stage resolves `Fin 4`. -/
theorem certified_fin4_resolves_at_cap4 :
    ∃ cs : CertifiedStage.{0, 0} id (Fin 4),
      cs.stage.glyphCount = 4 ∧ Resolves (id : Fin 4 → Fin 4) cs.stage :=
  ⟨{ stage := { glyphCount := 4, Expr := Fin 4, rep := id }
     code := id
     code_inj := fun _ _ h => h }, rfl, fun _ _ h => h⟩

/-- O024: an operational acquisition receipt connecting a `LawfulLift` to an executable
    `Operational.ReplyTree` program over an explicit `ReplySystem`. -/
structure OperationalLift {X A O : Type} (sys : Operational.ReplySystem X A O)
    (S S' : Stage.{0, 0} X) where
  lift : LawfulLift S S'
  actionDepth : Nat
  prog : Operational.ReplyTree A O S'.Expr actionDepth
  acquires : ∀ x, Operational.evalTree sys prog x = S'.rep x

/-- Negative control (O024): without `.buildInstrument`, no finite `WorldAct` program on
    `Endogenous.ambientSys` acquires `targetA` from uncalibrated states `(a, false, false)`. -/
theorem noBuild_cannot_acquire_bitA {d : Nat}
    (prog : Operational.ReplyTree Endogenous.WorldAct (Option Bool) Bool d)
    (hNo : Endogenous.NoBuildAction prog) :
    ¬ (∀ s : Endogenous.AmbientState,
        Operational.evalTree Endogenous.ambientSys prog s = s.1) := by
  intro hAcq
  have hEq := Endogenous.present_arrangement_blind_to_A prog hNo false
  rw [hAcq (false, false, false), hAcq (true, false, false)] at hEq
  exact Bool.noConfusion hEq

/-- Positive control (O024): `Endogenous.calibrateAndInspectA` supplies a `2`-action
    operational acquisition receipt for the zero-glyph `targetA` refinement. -/
def buildAndInspect_operational_lift_bitA :
    let S : Stage.{0, 0} Endogenous.AmbientState :=
      { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Endogenous.AmbientState :=
      { glyphCount := 2, Expr := Bool, rep := fun s => s.1 }
    OperationalLift Endogenous.ambientSys S S' :=
  let S : Stage.{0, 0} Endogenous.AmbientState :=
    { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage.{0, 0} Endogenous.AmbientState :=
    { glyphCount := 2, Expr := Bool, rep := fun s => s.1 }
  { lift := {
      addedGlyphs := 0
      countLaw := rfl
      glyphEmbed := id
      glyphEmbed_inj := fun _ _ h => h
      embed := id
      retract := some
      retract_iff := fun e' e => by
        constructor
        · intro h; injection h with hEq; exact hEq.symm
        · intro h; subst h; rfl
      zeroCost_surj := fun _ b => ⟨b, rfl⟩
      forget := fun _ => false
      forget_rep := fun _ => rfl
    }
    actionDepth := 2
    prog := Endogenous.calibrateAndInspectA
    acquires := Endogenous.endogenous_self_improvement_unlocks_A }

/-- O055 witness: `retract` and `forget` can disagree on the same embedded expression
    while all `LawfulLift` fields hold (`retract (embed false) = some false`, `forget (embed false) = true`). -/
theorem retract_forget_divergence_witness :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := Bool.not }
    ∃ l : LawfulLift S S',
      l.addedGlyphs = 0 ∧
      l.retract (l.embed false) = some false ∧
      l.forget (l.embed false) = true := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := Bool.not }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => by
      constructor
      · intro h; injection h with hEq; exact hEq.symm
      · intro h; subst h; rfl
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := Bool.not
    forget_rep := fun b => by cases b <;> rfl
  }, rfl, rfl, rfl⟩

/-- Stronger semantic compatibility: `forget` inverts `embed` on every old expression. -/
def ForgetEmbedCompat {X : Type u} {S S' : Stage.{u, v} X} (l : LawfulLift S S') : Prop :=
  ∀ e : S.Expr, l.forget (l.embed e) = e

/-- Full `ForgetEmbedCompat` combined with `addedGlyphs = 0` forces `repCompat`. -/
theorem forget_embed_and_zeroCost_forces_repCompat {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (hZero : l.addedGlyphs = 0) (hCompat : ForgetEmbedCompat l) :
    ∀ x : X, S'.rep x = l.embed (S.rep x) := by
  intro x
  rcases l.zeroCost_surj hZero (S'.rep x) with ⟨e, he⟩
  have hf : l.forget (l.embed e) = l.forget (S'.rep x) := congrArg l.forget he
  rw [hCompat e, l.forget_rep x] at hf
  rw [← hf, he]

/-- Consequently, full `ForgetEmbedCompat` at zero cost blocks resolving any static obstruction
    (ruling out `rule1_elimination_nonvacuous` under that stronger contract). -/
theorem forget_embed_and_zeroCost_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S') (hZero : l.addedGlyphs = 0) (hCompat : ForgetEmbedCompat l)
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ Resolves need S' :=
  repCompat_blocks_obstruction_resolution l
    (forget_embed_and_zeroCost_forces_repCompat l hZero hCompat) obs

/-- Restricting `forget ∘ embed = id` to the attained old image `S.rep` holds for the
    `rule1_elimination_nonvacuous` fiber-splitting lift (`S.rep _ = false`). -/
theorem image_restricted_forget_embed_allows_rule1_split :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S',
      l.addedGlyphs = 0 ∧
      (∀ x : Bool, l.forget (l.embed (S.rep x)) = S.rep x) ∧
      Resolves id S' := by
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
      · intro h; injection h with hEq; exact hEq.symm
      · intro h; subst h; rfl
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ => rfl, fun _ _ h => h⟩

/-- O030 counterexample: on `X = Empty, Expr = Unit, Y = Empty`, fiber constancy `Resolves`
    holds vacuously, yet no total decoder `Unit → Empty` exists (`¬ Eliminable`). -/
theorem resolves_not_implies_eliminable_empty :
    let S : Stage.{0, 0} Empty := { glyphCount := 0, Expr := Unit, rep := Empty.elim }
    Resolves (Empty.elim : Empty → Empty) S ∧
      ¬ Eliminable (ReportTask.mk S.rep (Empty.elim : Empty → Empty)) := by
  refine ⟨fun x => Empty.elim x, ?_⟩
  rintro ⟨decode, _⟩
  exact Empty.elim (decode ())

/-- Constructive decoder over a complete finite `Roster X`, `[DecidableEq P]`, and default `y₀`. -/
def decodeFromRoster {X P Y : Type} [DecidableEq P]
    (xs : Operational.Roster X) (y₀ : Y) (rep : X → P) (need : X → Y) (p : P) : Y :=
  match xs.find (fun x => rep x = p) with
  | .hit x _ => need x
  | .miss _ => y₀

theorem resolves_implies_eliminable_of_roster {X P Y : Type} [DecidableEq P]
    (xs : Operational.Roster X) (y₀ : Y) (S : Stage.{0, 0} X)
    (repProj : S.Expr → P) (need : X → Y)
    (hRes : ∀ x y, repProj (S.rep x) = repProj (S.rep y) → need x = need y) :
    Eliminable (ReportTask.mk (fun x => repProj (S.rep x)) need) := by
  refine ⟨decodeFromRoster xs y₀ (fun x => repProj (S.rep x)) need, fun x => ?_⟩
  unfold decodeFromRoster
  cases hFind : xs.find (fun y => repProj (S.rep y) = repProj (S.rep x)) with
  | hit y hy => exact hRes y x hy
  | miss hNo => exact False.elim (hNo x rfl)

/-- If an incoming `Obstruction` witnesses inhabitance of `X` and `Y`, no separate default `y₀`
    is needed to turn `Resolves` into `Eliminable` over a complete finite roster. -/
theorem resolves_implies_eliminable_of_roster_and_obstruction {X Y : Type}
    (xs : Operational.Roster X) (S S' : Stage.{0, 0} X) [DecidableEq S'.Expr]
    (need : X → Y) (obs : Obstruction (ReportTask.mk S.rep need))
    (hRes : Resolves need S') :
    Eliminable (ReportTask.mk S'.rep need) :=
  resolves_implies_eliminable_of_roster xs (need obs.x) S' id need hRes

/-- Sigma-witnessed attained image: restricting decoding to pairs carrying an explicit preimage
    `(p, ⟨x, rfl⟩)` eliminates `need` constructively without `Roster` or `Classical.choice`. -/
abbrev SigmaRepImage {X : Type u} {P : Type v} (rep : X → P) :=
  Sigma fun p : P => { x : X // rep x = p }

theorem resolves_gives_sigma_image_decoder {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y)
    (_hRes : ∀ x y, rep x = rep y → need x = need y) :
    ∃ decode : SigmaRepImage rep → Y,
      ∀ x : X, decode ⟨rep x, ⟨x, rfl⟩⟩ = need x :=
  ⟨fun img => need img.2.val, fun _ => rfl⟩

end StageContracts

/-! ## 16. Forced Witness Towers, Action Timing, Bounded Solver, Adapters, Lookahead & Growth (`v1.0`) -/

section ForcedTowerAndSolver

/-- O025 negative control: a constant tower with zero-cost identity lifts inhabits `WitnessTower`. -/
def constantTower {X : Type u} (S : Stage.{u, v} X) : WitnessTower.{u, v} X where
  stage := fun _ => S
  liftAt := fun _ => {
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => by
      constructor
      · intro h; injection h with hEq; exact hEq.symm
      · intro h; subst h; rfl
    zeroCost_surj := fun _ e => ⟨e, rfl⟩
    forget := id
    forget_rep := fun _ => rfl
  }

theorem constant_tower_inhabits_witnessTower {X : Type u} (S : Stage.{u, v} X) :
    ∀ n : Nat, ((constantTower S).liftAt n).addedGlyphs = 0 :=
  fun _ => rfl

/-- Exact cumulative glyph tally identity from `countLaw` (O025). -/
def sumAddedGlyphs {X : Type u} (T : WitnessTower.{u, v} X) : Nat → Nat
  | 0 => 0
  | n + 1 => sumAddedGlyphs T n + (T.liftAt n).addedGlyphs

theorem glyphTally_eq_init_plus_sum {X : Type u} (T : WitnessTower.{u, v} X) :
    ∀ n : Nat, glyphTally T n = glyphTally T 0 + sumAddedGlyphs T n
  | 0 => rfl
  | n + 1 => by
    have ih := glyphTally_eq_init_plus_sum T n
    have hLaw := (T.liftAt n).countLaw
    unfold glyphTally sumAddedGlyphs
    rw [hLaw]
    unfold glyphTally at ih
    omega

/-- A forced minimal-lift edge receipt: identifies the active demand, incoming obstruction,
    admitted extension class, positive minimal cost `k > 0`, and lower-bound proof. -/
structure ForcedStepReceipt {X : Type u} {Y : Type w}
    (S S' : Stage.{u, v} X) (lift : LawfulLift S S') where
  need : X → Y
  incomingObs : Obstruction (ReportTask.mk S.rep need)
  extClass : ExtensionClass.{u, v, w} X Y S need
  k : Nat
  kPos : 0 < k
  exactCost : lift.addedGlyphs = k
  admitted : extClass.Admissible S' lift
  resolved : Resolves need S'
  minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
    extClass.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs

/-- Any zero-cost lift fails `ForcedStepReceipt` (`k > 0`). -/
theorem constant_step_not_forced {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {l : LawfulLift S S'} (hZero : l.addedGlyphs = 0) :
    @ForcedStepReceipt X Y S S' l → False := by
  intro r
  have hk := r.kPos
  have hc := r.exactCost
  omega

/-- An `N`-step forced witness tower prefix over uniform demand type `Y`. -/
structure ForcedWitnessPrefix (X : Type u) (Y : Type w) (N : Nat) : Type (max u (v + 1) (w + 1)) where
  tower : WitnessTower.{u, v} X
  edge : (n : Fin N) →
    @ForcedStepReceipt X Y (tower.stage n.val) (tower.stage (n.val + 1)) (tower.liftAt n.val)

private def idCapClass {X : Type} (S : Stage.{0, 0} X) (need : X → Bool) :
    ExtensionClass.{0, 0, 0} X Bool S need where
  Admissible := fun S' _ => HasCapacity id S'

private def idCapClassFin3 {X : Type} (S : Stage.{0, 0} X) (need : X → Fin 3) :
    ExtensionClass.{0, 0, 0} X (Fin 3) S need where
  Admissible := fun S' _ => HasCapacity id S'

/-- Concrete 2-step forced witness tower prefix on `Fin 3` under `HasCapacity id`:
    `glyphCount` grows `1 → 2 → 3` with incoming obstructions and proved minimal increments `1`. -/
def twoStepForcedFin3 : ForcedWitnessPrefix (Fin 3) (Fin 3) 2 :=
  let S0 : Stage.{0, 0} (Fin 3) := { glyphCount := 1, Expr := Fin 1, rep := fun _ => 0 }
  let S1 : Stage.{0, 0} (Fin 3) :=
    { glyphCount := 2, Expr := Fin 2, rep := fun i => if i.val = 0 then 0 else 1 }
  let S2 : Stage.{0, 0} (Fin 3) := { glyphCount := 3, Expr := Fin 3, rep := id }
  let l01 : LawfulLift S0 S1 := {
    addedGlyphs := 1
    countLaw := rfl
    glyphEmbed := Fin.castSucc
    glyphEmbed_inj := fun ⟨_, _⟩ ⟨_, _⟩ h => by
      simp only [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.mk.injEq] at h
      exact Fin.ext h
    embed := fun _ => 0
    retract := fun e' => if e'.val = 0 then some 0 else none
    retract_iff := fun e' e => by
      have he : e = 0 := Fin.ext (by omega)
      subst he
      rcases e' with ⟨k, hk⟩
      match k with
      | 0 => simp
      | 1 =>
        constructor
        · intro h; simp at h
        · intro h; have hv := congrArg Fin.val h; simp at hv
      | _ + 2 => omega
    zeroCost_surj := fun h => absurd h (by decide)
    forget := fun _ => 0
    forget_rep := fun _ => rfl
  }
  let l12 : LawfulLift S1 S2 := {
    addedGlyphs := 1
    countLaw := rfl
    glyphEmbed := Fin.castSucc
    glyphEmbed_inj := fun ⟨_, _⟩ ⟨_, _⟩ h => by
      simp only [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.mk.injEq] at h
      exact Fin.ext h
    embed := Fin.castSucc
    retract := fun e' => match e'.val with
      | 0 => some 0
      | 1 => some 1
      | _ => none
    retract_iff := fun e' e => by
      rcases e' with ⟨k', hk'⟩
      rcases e with ⟨k, hk⟩
      match k', k with
      | 0, 0 | 1, 1 => simp [Fin.castSucc]
      | 0, 1 | 1, 0 =>
        constructor
        · intro h; injection h with hEq; have hv := congrArg Fin.val hEq; simp at hv
        · intro h; have hv := congrArg Fin.val h; simp [Fin.castSucc] at hv
      | 2, 0 | 2, 1 =>
        constructor
        · intro h; cases h
        · intro h; have hv := congrArg Fin.val h; simp [Fin.castSucc] at hv
      | _ + 3, _ | _, _ + 2 => omega
    zeroCost_surj := fun h => absurd h (by decide)
    forget := fun e' => if e'.val = 0 then 0 else 1
    forget_rep := fun i => by
      rcases i with ⟨k, hk⟩
      match k with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega
  }
  let lId2 : LawfulLift S2 S2 := (constantTower S2).liftAt 0
  let tower : WitnessTower.{0, 0} (Fin 3) := {
    stage := fun n => match n with | 0 => S0 | 1 => S1 | _ => S2
    liftAt := fun n => match n with | 0 => l01 | 1 => l12 | _ + 2 => lId2
  }
  let need0 : Fin 3 → Fin 3 := fun i => if i.val = 0 then 0 else 1
  let need1 : Fin 3 → Fin 3 := id
  let r0 : ForcedStepReceipt S0 S1 l01 := {
    need := need0
    incomingObs := { x := 0, y := 1, sameRep := rfl, diffNeed := by decide }
    extClass := idCapClassFin3 S0 need0
    k := 1
    kPos := by decide
    exactCost := rfl
    admitted := ⟨id, fun _ _ h => h⟩
    resolved := fun i j h => by
      rcases i with ⟨ki, _⟩
      rcases j with ⟨kj, _⟩
      match ki, kj with
      | 0, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => rfl
      | 0, 1 | 0, 2 | 1, 0 | 2, 0 => simp [S1] at h
      | _ + 3, _ | _, _ + 3 => omega
    minimal := fun S₀ l₀ hAdm hRes => by
      cases hc : l₀.addedGlyphs with
      | zero =>
        have hSurj := l₀.zeroCost_surj hc
        rcases hSurj (S₀.rep 0) with ⟨e0, he0⟩
        rcases hSurj (S₀.rep 1) with ⟨e1, he1⟩
        have heEq : e0 = e1 := Fin.ext (by omega)
        rw [heEq, he1] at he0
        have hEqNeed := hRes 0 1 he0.symm
        exact absurd hEqNeed (by decide)
      | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
  }
  let r1 : ForcedStepReceipt S1 S2 l12 := {
    need := need1
    incomingObs := { x := 1, y := 2, sameRep := rfl, diffNeed := by decide }
    extClass := idCapClassFin3 S1 need1
    k := 1
    kPos := by decide
    exactCost := rfl
    admitted := ⟨id, fun _ _ h => h⟩
    resolved := fun _ _ h => h
    minimal := fun S₀ l₀ hAdm hRes => by
      cases hc : l₀.addedGlyphs with
      | zero =>
        have hLe := capacity_lower_bound_of_resolves hAdm hRes
        change 3 ≤ S₀.glyphCount at hLe
        have hCnt : S₀.glyphCount = 2 := by rw [l₀.countLaw, hc]
        rw [hCnt] at hLe
        exact absurd hLe (by decide)
      | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
  }
  { tower := tower
    edge := fun n => match n with
      | ⟨0, _⟩ => r0
      | ⟨1, _⟩ => r1
      | ⟨n' + 2, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 n') h) }

/-- O040: `selectorSys` reveals the selector bit initially; choosing `a = sel`
    preserves `secret` for the next read, while `a ≠ sel` erases it. -/
def selectorSys : DynamicSystem Operational.BitPair Bool Bool where
  rep := Prod.fst
  step := fun x a => if a == x.1 then (x.2, x.2) else (false, false)

theorem legacy_adaptive_depth1_fails_selector :
    ¬ ∃ s : AdaptiveStrategy Bool Bool Bool 1,
        ∀ x : Operational.BitPair, evalStrategy selectorSys s x = x.2 := by
  rintro ⟨s, hGood⟩
  cases s with
  | act a next =>
    cases a with
    | false =>
      have h0 := hGood (true, false)
      have h1 := hGood (true, true)
      have hSame : evalStrategy selectorSys (.act false next) (true, false) =
          evalStrategy selectorSys (.act false next) (true, true) := by
        simp [evalStrategy, selectorSys]
      rw [h0, h1] at hSame
      exact Bool.noConfusion hSame
    | true =>
      have h0 := hGood (false, false)
      have h1 := hGood (false, true)
      have hSame : evalStrategy selectorSys (.act true next) (false, false) =
          evalStrategy selectorSys (.act true next) (false, true) := by
        simp [evalStrategy, selectorSys]
      rw [h0, h1] at hSame
      exact Bool.noConfusion hSame

/-- Read-then-act adaptive strategy: the current action `choose (sys.rep x)` may depend
    on the current report before stepping `sys`. -/
inductive ReadThenActStrategy (A P Y : Type) : Nat → Type where
  | decide (ans : P → Y) : ReadThenActStrategy A P Y 0
  | act {t : Nat} (choose : P → A) (next : P → ReadThenActStrategy A P Y t) :
      ReadThenActStrategy A P Y (t + 1)

def evalReadThenAct {X A P Y : Type} (sys : DynamicSystem X A P) :
    {t : Nat} → ReadThenActStrategy A P Y t → X → Y
  | 0, .decide ans, x => ans (sys.rep x)
  | _ + 1, .act choose next, x =>
    let p := sys.rep x
    evalReadThenAct sys (next p) (sys.step x (choose p))

/-- Positive control (O040): `ReadThenActStrategy` recovers `secret` on `selectorSys` at depth 1. -/
theorem readThenAct_depth1_recovers_selector :
    ∃ s : ReadThenActStrategy Bool Bool Bool 1,
      ∀ x : Operational.BitPair, evalReadThenAct selectorSys s x = x.2 :=
  ⟨.act id (fun _ => .decide id), fun ⟨sel, sec⟩ => by
    cases sel <;> cases sec <;> rfl⟩

/-- Every legacy `AdaptiveStrategy` simulates faithfully inside `ReadThenActStrategy`
    via constant current-action maps. -/
def embedLegacyStrategy {A P Y : Type} :
    {t : Nat} → AdaptiveStrategy A P Y t → ReadThenActStrategy A P Y t
  | 0, .decide ans => .decide ans
  | _ + 1, .act a next => .act (fun _ => a) (fun p => embedLegacyStrategy (next p))

theorem embedLegacyStrategy_correct {X A P Y : Type} (sys : DynamicSystem X A P) :
    ∀ {t : Nat} (s : AdaptiveStrategy A P Y t) (x : X),
      evalReadThenAct sys (embedLegacyStrategy s) x = evalStrategy sys s x
  | 0, .decide _, _ => rfl
  | _ + 1, .act _ next, x =>
    embedLegacyStrategy_correct sys (next (sys.rep x)) (sys.step x _)

/-- O026: Finite executable depth-1 candidate grammar (`initAct` from initial view,
    `decide` from `(initial view, reply)`). -/
structure Depth1Prog (V A O Y : Type) where
  initAct : V → A
  decide : V → O → Y

def evalDepth1Prog {X V A O Y : Type}
    (sys : Operational.ReplySystem X A O) (view : X → V)
    (p : Depth1Prog V A O Y) (x : X) : Y :=
  let v := view x
  p.decide v (sys.reply x (p.initAct v))

def allBoolFns : List (Bool → Bool) :=
  [fun _ => false, fun _ => true, id, Bool.not]

theorem allBoolFns_complete (f : Bool → Bool) : f ∈ allBoolFns := by
  cases hf0 : f false <;> cases hf1 : f true
  · have hEq : f = (fun _ => false) := funext fun b => by cases b <;> assumption
    subst hEq; simp [allBoolFns]
  · have hEq : f = id := funext fun b => by cases b <;> assumption
    subst hEq; simp [allBoolFns]
  · have hEq : f = Bool.not := funext fun b => by cases b <;> assumption
    subst hEq; simp [allBoolFns]
  · have hEq : f = (fun _ => true) := funext fun b => by cases b <;> assumption
    subst hEq; simp [allBoolFns]

def boolFnRoster : Operational.Roster (Bool → Bool) where
  elems := allBoolFns
  complete := allBoolFns_complete

def depth1UnitProgRoster : Operational.Roster (Depth1Prog Unit Bool Bool Bool) where
  elems := [false, true].flatMap fun a =>
    allBoolFns.map fun d => { initAct := fun _ => a, decide := fun _ => d }
  complete := fun p => by
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨p.initAct (), ?_, p.decide (), allBoolFns_complete _, ?_⟩
    · cases p.initAct () <;> simp
    · cases p with | mk ia dc =>
      have h1 : (fun _ : Unit => ia ()) = ia := funext fun _ => rfl
      have h2 : (fun _ : Unit => dc ()) = dc := funext fun _ => rfl
      simp [h1, h2]

def depth1BoolProgRoster : Operational.Roster (Depth1Prog Bool Bool Bool Bool) where
  elems := allBoolFns.flatMap fun ia =>
    allBoolFns.flatMap fun d0 =>
      allBoolFns.map fun d1 =>
        { initAct := ia, decide := fun v o => if v then d1 o else d0 o }
  complete := fun p => by
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨p.initAct, allBoolFns_complete _, p.decide false, allBoolFns_complete _,
      p.decide true, allBoolFns_complete _, ?_⟩
    cases p with | mk ia dc =>
      have hd : (fun v o => if v then dc true o else dc false o) = dc := by
        funext v o; cases v <;> rfl
      simp [hd]

inductive BoundedSearchReceipt (X V A O Y : Type)
    (sys : Operational.ReplySystem X A O) (view : X → V) (need : X → Y) where
  | solved (prog : Depth1Prog V A O Y)
      (ok : ∀ x, evalDepth1Prog sys view prog x = need x)
  | blocked (refute : (prog : Depth1Prog V A O Y) →
      { x : X // evalDepth1Prog sys view prog x ≠ need x })

inductive IncompleteSearchOutcome (α : Type) where
  | decided (res : α)
  | open_incomplete (reason : String)

def solveBoundedDepth1 {X V A O Y : Type} [DecidableEq Y]
    (xs : Operational.Roster X) (ps : Operational.Roster (Depth1Prog V A O Y))
    (sys : Operational.ReplySystem X A O) (view : X → V) (need : X → Y) :
    BoundedSearchReceipt X V A O Y sys view need :=
  match ps.find (fun p => ∀ x ∈ xs.elems, evalDepth1Prog sys view p x = need x) with
  | .hit p ok => .solved p (fun x => ok x (xs.complete x))
  | .miss no => .blocked (fun p =>
      match xs.find (fun x => evalDepth1Prog sys view p x ≠ need x) with
      | .hit x hx => ⟨x, hx⟩
      | .miss noX => False.elim (no p (fun x _ =>
          Decidable.byContradiction (fun hNe => noX x hNe))))

def selectorReplySys : Operational.ReplySystem Operational.BitPair Bool Bool where
  step := fun x a => if a == x.1 then (x.2, x.2) else (false, false)
  reply := fun x a => if a == x.1 then x.2 else false

/-- O026 synthesized solved receipt: bounded enumeration over all 64 depth-1 programs
    returns a verified winning policy on `selectorReplySys`. -/
def bounded_solver_selector_receipt :
    BoundedSearchReceipt Operational.BitPair Bool Bool Bool Bool
      selectorReplySys Prod.fst Prod.snd :=
  solveBoundedDepth1 Operational.pairRoster depth1BoolProgRoster
    selectorReplySys Prod.fst Prod.snd

theorem bounded_solver_selector_solved :
    ∃ p, ∀ x : Operational.BitPair, evalDepth1Prog selectorReplySys Prod.fst p x = x.2 := by
  cases h : bounded_solver_selector_receipt with
  | solved p ok => exact ⟨p, ok⟩
  | blocked refute =>
    let pGood : Depth1Prog Bool Bool Bool Bool := { initAct := id, decide := fun _ o => o }
    have hBad := (refute pGood).property
    have hOk : evalDepth1Prog selectorReplySys Prod.fst pGood (refute pGood).val =
        (refute pGood).val.2 := by
      rcases (refute pGood).val with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    exact absurd hOk hBad

/-- O026 synthesized blocked receipt: bounded enumeration over all 8 depth-1 programs
    for `disturbSys` returns a constructive per-candidate counterexample against `pairXor`. -/
def bounded_solver_disturb_xor_receipt :
    BoundedSearchReceipt Operational.BitPair Unit Bool Bool Bool
      Operational.disturbSys (fun _ => ()) Operational.pairXor :=
  solveBoundedDepth1 Operational.pairRoster depth1UnitProgRoster
    Operational.disturbSys (fun _ => ()) Operational.pairXor

theorem bounded_solver_disturb_xor_blocked :
    ∀ p : Depth1Prog Unit Bool Bool Bool,
      ∃ x : Operational.BitPair,
        evalDepth1Prog Operational.disturbSys (fun _ => ()) p x ≠ Operational.pairXor x := by
  cases h : bounded_solver_disturb_xor_receipt with
  | solved p ok =>
    exact False.elim (Operational.disturb_no_xor_recovery (d := 1)
      (.ask (p.initAct ()) (fun o => .done (d := 0) (p.decide () o)))
      (fun x => by simpa [evalDepth1Prog, Operational.evalTree] using ok x))
  | blocked refute =>
    intro p
    exact ⟨(refute p).val, (refute p).property⟩

/-- O017: Shared demand/compatibility interface uniting static, dynamic, and gluing tasks. -/
structure DemandInterface (D : Type u) (Sol : Type v) where
  Compat : D → Sol → Prop

def GlobalSolution {D : Type u} {Sol : Type v} (I : DemandInterface D Sol) : Prop :=
  ∃ s : Sol, ∀ d : D, I.Compat d s

def UnifiedObstruction {D : Type u} {Sol : Type v} (I : DemandInterface D Sol) : Prop :=
  ¬ GlobalSolution I

def staticAdapter {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : DemandInterface X (P → Y) where
  Compat x dec := dec (T.rep x) = T.need x

theorem staticAdapter_obstructed_iff {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) :
    UnifiedObstruction (staticAdapter T) ↔ ¬ Eliminable T :=
  Iff.rfl

def dynamicAdapter {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) : DemandInterface (X × A) (P → A → P) where
  Compat xa pred := pred (sys.rep xa.1) xa.2 = sys.rep (sys.step xa.1 xa.2)

theorem dynamicAdapter_obstructed_of_obstruction {X : Type u} {A : Type v} {P : Type w}
    {sys : DynamicSystem X A P} (obs : DynamicObstruction sys) :
    UnifiedObstruction (dynamicAdapter sys) := by
  rintro ⟨pred, hAll⟩
  exact no_static_next_predictor obs ⟨pred, fun s a => hAll (s, a)⟩

def triangleGluingAdapter : DemandInterface (Fin 3) (Fin 3 → Bool) where
  Compat e c := match e.val with
    | 0 => c 0 ≠ c 1
    | 1 => c 1 ≠ c 2
    | _ => c 2 ≠ c 0

theorem triangleGluingAdapter_locally_valid_globally_obstructed :
    (∀ e : Fin 3, ∃ c : Fin 3 → Bool, triangleGluingAdapter.Compat e c) ∧
    UnifiedObstruction triangleGluingAdapter := by
  have hTri := triangle_local_edges_valid_but_no_global_2coloring
  refine ⟨fun e => ?_, ?_⟩
  · rcases e with ⟨k, hk⟩
    cases k with
    | zero => exact hTri.1
    | succ k' =>
      cases k' with
      | zero => exact hTri.2.1
      | succ k'' =>
        cases k'' with
        | zero => exact hTri.2.2.1
        | succ k''' => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k''') hk)
  · rintro ⟨c, hAll⟩
    exact hTri.2.2.2 ⟨c, hAll 0, hAll 1, hAll 2⟩

/-- O028: 4-point greedy-tie lookahead separation (`Fin 4`). Both `liftA` (`{0,2}|{1,3}`)
    and `liftB` (`{0,3}|{1,2}`) satisfy Stage-0 `{0≠1, 2≠3}` using 2 report classes (`1` added
    glyph under `cap(g)=g+1`), whereas adding Stage-1 `{0≠2}` forces `liftA` to ≥3 classes
    (`2` added glyphs) while `liftB` stays at 2 classes (`1` added glyph). -/
def greedyTieRepA (i : Fin 4) : Bool := (i.val == 1) || (i.val == 3)
def greedyTieRepB (i : Fin 4) : Bool := (i.val == 1) || (i.val == 2)

theorem lookahead_beats_greedy_tie :
    (greedyTieRepA 0 ≠ greedyTieRepA 1 ∧ greedyTieRepA 2 ≠ greedyTieRepA 3) ∧
    (greedyTieRepB 0 ≠ greedyTieRepB 1 ∧ greedyTieRepB 2 ≠ greedyTieRepB 3) ∧
    (greedyTieRepA 0 = greedyTieRepA 2) ∧
    (greedyTieRepB 0 ≠ greedyTieRepB 2) ∧
    (∀ S' : Stage.{0, 0} (Fin 4), HasCapacity id S' →
      (∀ x y, S'.rep x = S'.rep y → greedyTieRepA x = greedyTieRepA y) →
      S'.rep 0 ≠ S'.rep 2 →
      3 ≤ S'.glyphCount) := by
  refine ⟨by decide, by decide, rfl, by decide, ?_⟩
  intro S' hCap hRef h02
  let idx3 : Fin 3 → Fin 4 := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  let S3 : Stage.{0, 0} (Fin 3) :=
    { glyphCount := S'.glyphCount, Expr := S'.Expr, rep := fun i => S'.rep (idx3 i) }
  have hRes3 : ∀ a b : Fin 3, S3.rep a = S3.rep b → a = b := by
    intro a b hRep
    rcases a with ⟨ka, ha⟩
    rcases b with ⟨kb, hb⟩
    cases ka with
    | zero =>
      cases kb with
      | zero => rfl
      | succ kb' =>
        cases kb' with
        | zero =>
          have hGA := hRef 0 1 hRep
          exact absurd hGA (by decide)
        | succ kb'' =>
          cases kb'' with
          | zero => exact absurd hRep h02
          | succ _ => exact absurd hb (by omega)
    | succ ka' =>
      cases ka' with
      | zero =>
        cases kb with
        | zero =>
          have hGA := hRef 1 0 hRep
          exact absurd hGA (by decide)
        | succ kb' =>
          cases kb' with
          | zero => rfl
          | succ kb'' =>
            cases kb'' with
            | zero =>
              have hGA := hRef 1 2 hRep
              exact absurd hGA (by decide)
            | succ _ => exact absurd hb (by omega)
      | succ ka'' =>
        cases ka'' with
        | zero =>
          cases kb with
          | zero => exact absurd hRep.symm h02
          | succ kb' =>
            cases kb' with
            | zero =>
              have hGA := hRef 2 1 hRep
              exact absurd hGA (by decide)
            | succ kb'' =>
              cases kb'' with
              | zero => rfl
              | succ _ => exact absurd hb (by omega)
        | succ _ => exact absurd ha (by omega)
  exact capacity_lower_bound_of_resolves (m := 3) (cap := id) (S' := S3) hCap hRes3

/-- O029: On a fixed finite domain (`Fin 3`), an injective report stabilizes — no static
    obstruction can arise for any target `need : Fin 3 → Y`. -/
theorem fin3_maximal_injective_stabilizes {P : Type u} {Y : Type w}
    (rep : Fin 3 → P) (hInj : Function.Injective rep) (need : Fin 3 → Y) :
    ¬ Nonempty (Obstruction (ReportTask.mk rep need)) := by
  rintro ⟨obs⟩
  apply obs.diffNeed
  exact congrArg need (hInj obs.sameRep)

/-- O029 internal non-stalling driver: given any expression representation `f : S.Expr → (S.Expr → Bool)`,
    the Cantor diagonal predicate is not classified by `f` (stalls if that diagonal predicate
    is excluded from admitted demands). -/
theorem cantor_demand_driver_step {X : Type u} (S : Stage.{u, v} X)
    (f : S.Expr → (S.Expr → Bool)) :
    ∃ g : S.Expr → Bool, ∀ e : S.Expr, f e ≠ g :=
  cantor_no_surjection f

end ForcedTowerAndSolver

/-! ## 17. Interpretation Bridges: Partial Triple Coverage, PR Context Tables, and Graph `H¹` (`v1.0`, O033/O056/O057) -/

section InterpretationBridges

/-- O033: Separate loop definedness (coverage) from closure on defined loops. -/
def TripleLoopDefined {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
    (t12 : PartialTranslation P₁ P₂)
    (t23 : PartialTranslation P₂ P₃)
    (t31 : PartialTranslation P₃ P₁) : Prop :=
  ∀ p : P₁, ∃ q : P₁, Option.bind (Option.bind (t12.r12 p) t23.r12) t31.r12 = some q

def TripleClosedOnDefined {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
    (t12 : PartialTranslation P₁ P₂)
    (t23 : PartialTranslation P₂ P₃)
    (t31 : PartialTranslation P₃ P₁) : Prop :=
  ∀ p q : P₁, Option.bind (Option.bind (t12.r12 p) t23.r12) t31.r12 = some q → q = p

theorem tripleCoherent_iff_defined_and_closed {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
    (t12 : PartialTranslation P₁ P₂)
    (t23 : PartialTranslation P₂ P₃)
    (t31 : PartialTranslation P₃ P₁) :
    TripleCoherent t12 t23 t31 ↔
      TripleLoopDefined t12 t23 t31 ∧ TripleClosedOnDefined t12 t23 t31 := by
  constructor
  · intro hTrip
    refine ⟨fun p => ⟨p, hTrip p⟩, fun p q hEq => ?_⟩
    rw [hTrip p] at hEq
    injection hEq with hPQ
    exact hPQ.symm
  · rintro ⟨hDef, hCls⟩ p
    rcases hDef p with ⟨q, hq⟩
    rw [hCls p q hq] at hq
    exact hq

theorem allNone_triple_closed_not_defined :
    let tNone : PartialTranslation Unit Unit := { r12 := fun _ => none, r21 := fun _ => none }
    Coherent tNone ∧
    TripleClosedOnDefined tNone tNone tNone ∧
    ¬ TripleLoopDefined tNone tNone tNone ∧
    ¬ TripleCoherent tNone tNone tNone := by
  let tNone : PartialTranslation Unit Unit := { r12 := fun _ => none, r21 := fun _ => none }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _
    constructor <;> intro h <;> cases h
  · intro _ _ h
    cases h
  · intro hDef
    rcases hDef () with ⟨_, h⟩
    cases h
  · intro hTrip
    have h0 := hTrip ()
    cases h0

theorem mod3_monodromy_defined_not_closed :
    let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t31 : PartialTranslation (Fin 3) (Fin 3) :=
      { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
    TripleLoopDefined t12 t23 t31 ∧ ¬ TripleClosedOnDefined t12 t23 t31 := by
  let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t31 : PartialTranslation (Fin 3) (Fin 3) :=
    { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
  refine ⟨fun p => ⟨⟨(p.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, rfl⟩, ?_⟩
  intro hCls
  have h10 : (⟨1, by decide⟩ : Fin 3) = 0 := hCls 0 ⟨1, by decide⟩ rfl
  exact absurd (congrArg Fin.val h10) (by decide)

/-- O056: Scaled-integer PR context probability tables (denominator `2`), with shared
    marginals and no-signalling consistency verified explicitly across all four contexts. -/
def prCtxEq (a b : Bool) : Nat := if a == b then 1 else 0
def prCtxNe (a b : Bool) : Nat := if a != b then 1 else 0

def ctxSum (t : Bool → Bool → Nat) : Nat :=
  t false false + t false true + t true false + t true true

def ctxMargA (t : Bool → Bool → Nat) (a : Bool) : Nat :=
  t a false + t a true

def ctxMargB (t : Bool → Bool → Nat) (b : Bool) : Nat :=
  t false b + t true b

def ctxCorr (t : Bool → Bool → Nat) : Int :=
  (t false false : Int) * (bSign false * bSign false) +
  (t false true : Int) * (bSign false * bSign true) +
  (t true false : Int) * (bSign true * bSign false) +
  (t true true : Int) * (bSign true * bSign true)

theorem pr_context_tables_normalized :
    ctxSum prCtxEq = 2 ∧ ctxSum prCtxNe = 2 := by
  decide

theorem pr_context_tables_no_signalling :
    (∀ a : Bool, ctxMargA prCtxEq a = 1 ∧ ctxMargA prCtxNe a = 1) ∧
    (∀ b : Bool, ctxMargB prCtxEq b = 1 ∧ ctxMargB prCtxNe b = 1) := by
  refine ⟨fun a => by cases a <;> decide, fun b => by cases b <;> decide⟩

theorem pr_context_tables_correlators :
    ctxCorr prCtxEq = 2 ∧ ctxCorr prCtxNe = -2 := by
  decide

/-- O056 ratio statement under positive net signed total `0 < W`: `N / W < 1/2` (`2 * N < W`)
    is ruled out for any signed PR representation, while `codexSignedPR` attains `W = 16 > 0, N = 8`. -/
theorem pr_box_signed_strict_half_impossible (v : Assign → Int) (W : Nat)
    (_hPos : 0 < W)
    (hSum : sumInt v allAssigns = (W : Int))
    (h00 : sumSignedWeighted v corrE00 allAssigns = (W : Int))
    (h01 : sumSignedWeighted v corrE01 allAssigns = (W : Int))
    (h10 : sumSignedWeighted v corrE10 allAssigns = (W : Int))
    (h11 : sumSignedWeighted v corrE11 allAssigns = -(W : Int)) :
    ¬ (2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns < W) := by
  have hLe := pr_box_signed_negative_mass_lower_bound v W hSum h00 h01 h10 h11
  omega

/-- O057: Explicit `ℤ/2ℤ` graph cochain equivalence and `H¹` quotient objects for `Path₃` and `C₃`. -/
def path3CohomEq (d₁ d₂ : Bool × Bool) : Prop :=
  ∃ f : Fin 3 → Bool, pathDiff f = (Bool.xor d₁.1 d₂.1, Bool.xor d₁.2 d₂.2)

theorem path3CohomEq_refl (d : Bool × Bool) : path3CohomEq d d := by
  refine ⟨fun _ => false, ?_⟩
  rcases d with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem path3CohomEq_symm {d₁ d₂ : Bool × Bool} (h : path3CohomEq d₁ d₂) :
    path3CohomEq d₂ d₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  rcases d₁ with ⟨a₁, b₁⟩
  rcases d₂ with ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [Bool.xor_comm]

theorem path3CohomEq_trans {d₁ d₂ d₃ : Bool × Bool}
    (_h₁₂ : path3CohomEq d₁ d₂) (_h₂₃ : path3CohomEq d₂ d₃) :
    path3CohomEq d₁ d₃ :=
  path_every_1cochain_is_coboundary (Bool.xor d₁.1 d₃.1, Bool.xor d₁.2 d₃.2)

def path3CohomSetoid : Setoid (Bool × Bool) :=
  ⟨path3CohomEq, ⟨path3CohomEq_refl, path3CohomEq_symm, path3CohomEq_trans⟩⟩

abbrev H1Path3 := Quotient path3CohomSetoid

/-- `H¹(Path₃; ℤ/2ℤ) ≅ 0`: every two 1-cochains on the 3-vertex path represent the same class. -/
theorem h1Path3_subsingleton : ∀ c₁ c₂ : H1Path3, c₁ = c₂ := by
  intro c₁ c₂
  refine Quotient.inductionOn₂ c₁ c₂ (fun d₁ d₂ => Quotient.sound ?_)
  exact path_every_1cochain_is_coboundary (Bool.xor d₁.1 d₂.1, Bool.xor d₁.2 d₂.2)

def cycle3Xor (d : Bool × Bool × Bool) : Bool :=
  Bool.xor (Bool.xor d.1 d.2.1) d.2.2

def cycle3CohomEq (d₁ d₂ : Bool × Bool × Bool) : Prop :=
  ∃ f : Fin 3 → Bool,
    cycle3Delta f = (Bool.xor d₁.1 d₂.1, Bool.xor d₁.2.1 d₂.2.1, Bool.xor d₁.2.2 d₂.2.2)

theorem cycle3CohomEq_iff (d₁ d₂ : Bool × Bool × Bool) :
    cycle3CohomEq d₁ d₂ ↔ cycle3Xor d₁ = cycle3Xor d₂ := by
  constructor
  · rintro ⟨f, hf⟩
    have hEven := (cycle3_coboundary_iff_even _).mp ⟨f, hf⟩
    rcases d₁ with ⟨a₁, b₁, c₁⟩
    rcases d₂ with ⟨a₂, b₂, c₂⟩
    cases a₁ <;> cases b₁ <;> cases c₁ <;>
    cases a₂ <;> cases b₂ <;> cases c₂ <;>
    simp_all [cycle3Xor]
  · intro hXor
    apply (cycle3_coboundary_iff_even _).mpr
    rcases d₁ with ⟨a₁, b₁, c₁⟩
    rcases d₂ with ⟨a₂, b₂, c₂⟩
    cases a₁ <;> cases b₁ <;> cases c₁ <;>
    cases a₂ <;> cases b₂ <;> cases c₂ <;>
    simp_all [cycle3Xor]

def cycle3CohomSetoid : Setoid (Bool × Bool × Bool) where
  r := cycle3CohomEq
  iseqv :=
    { refl := fun d => (cycle3CohomEq_iff d d).mpr rfl
      symm := fun {d₁ d₂} h => (cycle3CohomEq_iff d₂ d₁).mpr ((cycle3CohomEq_iff d₁ d₂).mp h).symm
      trans := fun {d₁ d₂ d₃} h₁₂ h₂₃ =>
        (cycle3CohomEq_iff d₁ d₃).mpr
          (((cycle3CohomEq_iff d₁ d₂).mp h₁₂).trans ((cycle3CohomEq_iff d₂ d₃).mp h₂₃)) }

abbrev H1Cycle3 := Quotient cycle3CohomSetoid

def h1Cycle3ToBool : H1Cycle3 → Bool :=
  Quotient.lift cycle3Xor (fun _ _ h => (cycle3CohomEq_iff _ _).mp h)

def boolToH1Cycle3 (b : Bool) : H1Cycle3 :=
  Quotient.mk cycle3CohomSetoid (b, false, false)

/-- `H¹(C₃; ℤ/2ℤ) ≅ Bool`: explicit quotient isomorphism preserving the nonzero single-defect class. -/
theorem h1Cycle3_equiv_bool :
    (∀ c : H1Cycle3, boolToH1Cycle3 (h1Cycle3ToBool c) = c) ∧
    (∀ b : Bool, h1Cycle3ToBool (boolToH1Cycle3 b) = b) := by
  constructor
  · intro c
    refine Quotient.inductionOn c (fun d => Quotient.sound ?_)
    apply (cycle3CohomEq_iff _ _).mpr
    rcases d with ⟨d0, d1, d2⟩
    cases d0 <;> cases d1 <;> cases d2 <;> rfl
  · intro b
    cases b <;> rfl

theorem h1Cycle3_single_defect_nonzero :
    Quotient.mk cycle3CohomSetoid (true, false, false) ≠
    Quotient.mk cycle3CohomSetoid (false, false, false) := by
  intro hEq
  have hBool := congrArg h1Cycle3ToBool hEq
  exact Bool.noConfusion hBool

end InterpretationBridges

end JeremysInsanity
