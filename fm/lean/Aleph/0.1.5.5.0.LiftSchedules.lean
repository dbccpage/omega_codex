import Aleph.«0.1.5.0.0.ReportCapacity»

/-!
# Lawful lifts and finite naming schedules

AuthorityEffect: None.

The progress and schedule results quantify over the supplied glyph budgets, retractions, old reports and schedule policies.
Consolidates the unique capacity and subset-schedule controls from `0.1.5.5.1.StageCapacityControls`.

Source: TheLibraryOfBabel/aleph_001.lean at 62385639f939, lines 6410–7107.
-/

set_option autoImplicit false

universe u v w

namespace Aleph.LiftSchedules

open Aleph.ReportCapacity

/-! ## 5.1 Hardened `LawfulLift`, Capacity, & Anti-Cheat Contracts -/

theorem lawfulLift_sectionLaw {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem lawfulLift_embed_inj {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') : Function.Injective l.embed := by
  intro e₁ e₂ hEq
  have h1 : l.retract (l.embed e₁) = some e₁ := lawfulLift_sectionLaw l e₁
  have h2 : l.retract (l.embed e₂) = some e₂ := lawfulLift_sectionLaw l e₂
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

theorem lawfulLift_retract_off_image_none {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem lawfulLift_preservesPrior {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

theorem capacity_lower_bound_of_resolves {m : Nat} {cap : Nat → Nat}
    {S' : Stage.{0, v} (Fin m)} (hCap : HasCapacity cap S')
    (hRes : ∀ x y : Fin m, S'.rep x = S'.rep y → x = y) :
    m ≤ cap S'.glyphCount := by
  if hLe : m ≤ cap S'.glyphCount then
    exact hLe
  else
    rcases hCap with ⟨code, hInj⟩
    let c := cap S'.glyphCount
    have hcLt : c < m := Nat.lt_of_not_le hLe
    let f : Fin (c + 1) → Fin c := fun i =>
      code (S'.rep ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩)
    rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
    have hRep : S'.rep ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩ = S'.rep ⟨j.val, Nat.lt_of_lt_of_le j.isLt hcLt⟩ :=
      hInj hEq
    have hFin : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩ : Fin m) = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hcLt⟩ :=
      hRes _ _ hRep
    have hVal : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩ : Fin m).val =
                (⟨j.val, Nat.lt_of_lt_of_le j.isLt hcLt⟩ : Fin m).val := congrArg Fin.val hFin
    exact absurd (Fin.ext hVal : i = j) hNe

private theorem subsingleton_of_eq_unit {U : Type} (hU : U = Unit) : ∀ a b : U, a = b := by
  subst hU; intro a b; cases a; cases b; rfl

private theorem cast_true_ne_false {B : Type} (hB : B = Bool) :
    cast hB.symm true ≠ cast hB.symm false := by
  subst hB; exact Bool.noConfusion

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

theorem oracle_sum_cheat_blocked_by_zeroCost_surj {E : Type u} {Y : Type w}
    (e₀ : E) (y₀ : Y) :
    ¬ Function.Surjective (Sum.inl : E → E ⊕ (E × Y)) := by
  intro hSurj
  rcases hSurj (Sum.inr (e₀, y₀)) with ⟨e, hEq⟩
  cases hEq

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
    retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h⟩

theorem repCompat_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ Resolves need S' := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  rw [hz] at hkLe
  exact absurd (Nat.lt_of_lt_of_le hk hkLe) (Nat.lt_irrefl 0)

theorem minimalLift_rules_out_zero_cost {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  rw [hZero] at hkLe
  exact absurd (Nat.lt_of_lt_of_le hk hkLe) (Nat.lt_irrefl 0)

theorem minimalLift_cost_unique {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage.{u, v} X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (min₁ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : Resolves need S₂)
    (min₂ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₂ ≤ l₀.addedGlyphs) :
    k₁ = k₂ := by
  have h12 : k₁ ≤ k₂ := hc₂ ▸ min₁ S₂ l₂ ha₂ hr₂
  have h21 : k₂ ≤ k₁ := hc₁ ▸ min₂ S₁ l₁ ha₁ hr₁
  exact Nat.le_antisymm h12 h21

/-- O023 witness: uncertified `LawfulLift` at `addedGlyphs = 1` jumping `Unit → Fin 4` violates `HasCapacity id`. -/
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
    glyphEmbed_inj := fun x y h => Fin.ext (by have hv : (Fin.castSucc x).val = (Fin.castSucc y).val := congrArg Fin.val h; exact hv)
    embed := fun _ => ⟨0, by decide⟩
    retract := fun e' => if e'.val = 0 then some () else none
    retract_iff := fun e' e => by
      cases e
      rcases e' with ⟨k, hk⟩
      cases k with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ k' =>
        constructor
        · intro h; simp at h
        · intro h; have hv := congrArg Fin.val h; exact absurd hv (Nat.zero_ne_add_one k')
    zeroCost_surj := fun h => absurd h (by decide)
    forget := fun _ => ()
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h, ?_⟩
  intro hCap
  have hLe := capacity_lower_bound_of_resolves hCap (fun _ _ h => h)
  exact absurd hLe (by decide)

structure CertifiedStage (cap : Nat → Nat) (X : Type u) : Type (max u (v + 1)) where
  stage    : Stage.{u, v} X
  code     : stage.Expr → Fin (cap stage.glyphCount)
  code_inj : Function.Injective code

theorem certifiedStage_hasCapacity {cap : Nat → Nat} {X : Type u}
    (cs : CertifiedStage.{u, v} cap X) : HasCapacity cap cs.stage :=
  ⟨cs.code, cs.code_inj⟩

theorem certified_unit_to_fin4_rejected_under_id_cap
    (cs : CertifiedStage.{0, 0} id (Fin 4)) (hg : cs.stage.glyphCount = 2) :
    ¬ Resolves (id : Fin 4 → Fin 4) cs.stage := by
  intro hRes
  have hLe := capacity_lower_bound_of_resolves (certifiedStage_hasCapacity cs) hRes
  change 4 ≤ cs.stage.glyphCount at hLe
  rw [hg] at hLe
  exact absurd hLe (by decide)

theorem certified_fin4_resolves_at_cap4 :
    ∃ cs : CertifiedStage.{0, 0} id (Fin 4),
      cs.stage.glyphCount = 4 ∧ Resolves (id : Fin 4 → Fin 4) cs.stage :=
  ⟨{ stage := { glyphCount := 4, Expr := Fin 4, rep := id }
     code := id
     code_inj := fun _ _ h => h }, rfl, fun _ _ h => h⟩

/-- O055 witness: `retract` and `forget` may disagree on `embed false` inside an unconstrained `LawfulLift`. -/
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
    retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := Bool.not
    forget_rep := fun b => by cases b <;> rfl
  }, rfl, rfl, rfl⟩

def ForgetEmbedCompat {X : Type u} {S S' : Stage.{u, v} X} (l : LawfulLift S S') : Prop :=
  ∀ e : S.Expr, l.forget (l.embed e) = e

theorem forget_embed_and_zeroCost_forces_repCompat {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (hZero : l.addedGlyphs = 0) (hCompat : ForgetEmbedCompat l) :
    ∀ x : X, S'.rep x = l.embed (S.rep x) := by
  intro x
  rcases l.zeroCost_surj hZero (S'.rep x) with ⟨e, he⟩
  have hf : l.forget (l.embed e) = l.forget (S'.rep x) := congrArg l.forget he
  rw [hCompat e, l.forget_rep x] at hf
  rw [← hf, he]

theorem forget_embed_and_zeroCost_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S') (hZero : l.addedGlyphs = 0) (hCompat : ForgetEmbedCompat l)
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ Resolves need S' :=
  repCompat_blocks_obstruction_resolution l
    (forget_embed_and_zeroCost_forces_repCompat l hZero hCompat) obs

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
    retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ => rfl, fun _ _ h => h⟩

/-- O030 counterexample: `Resolves` holds vacuously on `Empty → Unit` while no total decoder exists. -/
theorem resolves_not_implies_eliminable_empty :
    let S : Stage.{0, 0} Empty := { glyphCount := 0, Expr := Unit, rep := Empty.elim }
    Resolves (Empty.elim : Empty → Empty) S ∧
      ¬ Eliminable (ReportTask.mk S.rep (Empty.elim : Empty → Empty)) := by
  refine ⟨fun x => Empty.elim x, ?_⟩
  rintro ⟨decode, _⟩
  exact Empty.elim (decode ())

/-- A report bundled with its original source witness. This retains more than the report alone. -/
abbrev SigmaRepImage {X : Type u} {P : Type v} (rep : X → P) :=
  Sigma fun p : P => { x : X // rep x = p }

/-- Trivial witness-carrying decoder; no fiber constancy is needed because the input contains `x`.
For genuine quotient descent, see `ReportBoundary.lean`. -/
theorem witness_carrying_image_has_decoder {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) :
    ∃ decode : SigmaRepImage rep → Y,
      ∀ x : X, decode ⟨rep x, ⟨x, rfl⟩⟩ = need x :=
  ⟨fun img => need img.2.val, fun _ => rfl⟩

theorem len_replicate {α : Type} (n : Nat) (a : α) : (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, ih]

/-- Review 03 (`03_review_glyph_growth.md`) control: unary words `[], [()], [(), ()]`
over a single glyph type `Unit` injectively distinguish 3 demands when word length is read. -/
theorem zero_fresh_glyph_unary_word_control :
    let rep : Fin 3 → List Unit := fun i => List.replicate i.val ()
    ∀ i j : Fin 3, rep i = rep j → i = j := by
  intro rep i j h
  have hLen := congrArg List.length h
  dsimp only [rep] at hLen
  rw [len_replicate, len_replicate] at hLen
  exact Fin.ext hLen

/-- Review 04 (`04_review_read_and_update.md`) control: agreeing on the embedded image `false`
does not determine transition behavior on an off-image state `true`. -/
theorem off_image_withdrawal_underdetermined :
    let u : Unit → Bool := fun _ => false
    let t1 : Bool → Bool := id
    let t2 : Bool → Bool := fun _ => false
    (∀ a : Unit, t1 (u a) = t2 (u a)) ∧ t1 true ≠ t2 true :=
  ⟨fun () => rfl, Bool.noConfusion⟩

/-! ## 5.2 Subset-Naming Schedule Model (`GLM v2`, Scoped per Ballot `D1/D4/D5/D11/D13/D14/D16`) -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

@[simp] theorem pow2_zero : pow2 0 = 1 := rfl
@[simp] theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl
@[simp] theorem pow2_one : pow2 1 = 2 := rfl
@[simp] theorem pow2_two : pow2 2 = 4 := rfl

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih => simp only [pow2]; omega

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n :=
  Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (pow2_ge_succ n)

theorem pow2_mono (a : Nat) : ∀ (b : Nat), a ≤ b → pow2 a ≤ pow2 b := by
  intro b
  induction b with
  | zero =>
      intro h
      cases a with
      | zero => exact Nat.le_refl _
      | succ m => exact absurd h (Nat.not_succ_le_zero m)
  | succ k ih =>
      intro h
      cases Nat.lt_or_eq_of_le h with
      | inl hlt =>
          have h1 := ih (Nat.le_of_lt_succ hlt)
          have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
          omega
      | inr heq =>
          subst heq
          exact Nat.le_refl _

theorem pow2_ge_double (n : Nat) : 2 * n ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_succ 0
  | succ k ih => have h1 := pow2_ge_succ k; simp only [pow2]; omega

theorem tower_strict (n : Nat) : n < pow2 n := pow2_ge_succ n

theorem pow2_gap' (a d : Nat) (_h : 1 ≤ a) : d ≤ pow2 (a + d) - pow2 a := by
  induction d with
  | zero => omega
  | succ j ih =>
      have h1 : pow2 (a + (j + 1)) = 2 * pow2 (a + j) := pow2_succ (a + j)
      have h2 := pow2_pos (a + j)
      have h3 := pow2_mono a (a + j) (Nat.le_add_right a j)
      omega

theorem pow2_gap (a : Nat) : ∀ (b : Nat), 1 ≤ a → a ≤ b → b - a ≤ pow2 b - pow2 a := by
  intro b h1 h2
  have hd := pow2_gap' a (b - a) h1
  have hsym : pow2 b = pow2 (a + (b - a)) := by rw [Nat.add_sub_of_le h2]
  rw [hsym]
  exact hd

def UofS (S : Nat) : Nat := pow2 S - S

inductive GlmMove where
  | rename : GlmMove
  | eliminate : GlmMove
  | lift (k : Nat) : GlmMove
  deriving DecidableEq

def glmCost : GlmMove → Nat
  | .rename => 0
  | .eliminate => 0
  | .lift k => k

theorem eliminate_floor (S : Nat) : 1 ≤ UofS S := by
  have h := tower_strict S
  show 1 ≤ pow2 S - S
  exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h)

theorem eliminate_loses_patterns (S : Nat) (h : 1 ≤ S) : pow2 (S - 1) < pow2 S := by
  cases S with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ k =>
    have h2 := pow2_pos k
    change pow2 k < 2 * pow2 k
    omega

theorem eliminate_shrinks_backlog (S : Nat) (h : 1 ≤ S) : UofS (S - 1) ≤ UofS S := by
  cases S with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ k =>
    have h2 := pow2_pos k
    show pow2 k - k ≤ 2 * pow2 k - (k + 1)
    omega

theorem U_step_up (S : Nat) (_h : 1 ≤ S) : UofS S < UofS (S + 1) := by
  have h2 := pow2_ge_succ S
  show pow2 S - S < 2 * pow2 S - (S + 1)
  omega

theorem lift_grows_debt (S : Nat) (h1 : 1 ≤ S) : ∀ k, 1 ≤ k → UofS S < UofS (S + k) := by
  intro k
  induction k with
  | zero => intro h2; exact absurd h2 (Nat.not_succ_le_zero 0)
  | succ j ih =>
      intro _
      cases j with
      | zero => exact U_step_up S h1
      | succ j' =>
        have hprev := ih (Nat.succ_le_succ (Nat.zero_le j'))
        have hstep := U_step_up (S + (j' + 1)) (Nat.le_trans h1 (Nat.le_add_right S (j' + 1)))
        exact Nat.lt_trans hprev hstep

theorem cost0_cannot_win (S : Nat) : 1 ≤ UofS S := eliminate_floor S

/-- Scoped subset-naming schedule (`GLM.Universe`, renamed `SubsetSchedule` per Ballot `D1/D13`):
models ONLY the subset-naming family where `S (n + 1) ≤ pow2 (S n)`. -/
structure SubsetSchedule where
  S        : Nat → Nat
  ground   : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n)

/-- Ballot D13 witness: `{a}` (1 glyph) facing 3-way separation leaves this family (`3 > pow2 1 = 2`). -/
theorem subset_cap_counterexample_three_way : pow2 1 < 3 := by decide

def frugal : SubsetSchedule where
  S := fun n => n
  ground := rfl
  lift_min := fun _ => Nat.le_refl _
  lift_cap := pow2_ge_succ

def U (u : SubsetSchedule) (n : Nat) : Nat := UofS (u.S n)

theorem U_ground_one (u : SubsetSchedule) : U u 0 = 1 := by
  show pow2 (u.S 0) - u.S 0 = 1
  rw [u.ground, pow2_zero]

theorem S_one_forced (u : SubsetSchedule) : u.S 1 = 1 := by
  have h1 := u.lift_min 0
  have h2 := u.lift_cap 0
  rw [u.ground] at h1 h2
  rw [pow2_zero] at h2
  exact Nat.le_antisymm h2 h1

theorem S_two_forced (u : SubsetSchedule) : u.S 2 = 2 := by
  have hs1 := S_one_forced u
  have h1 := u.lift_min 1
  have h2 := u.lift_cap 1
  rw [hs1] at h1 h2
  rw [pow2_one] at h2
  exact Nat.le_antisymm h2 h1

theorem S_three_range (u : SubsetSchedule) : u.S 3 = 3 ∨ u.S 3 = 4 := by
  have hs2 := S_two_forced u
  have h1 := u.lift_min 2
  have h2 := u.lift_cap 2
  rw [hs2] at h1 h2
  rw [pow2_two] at h2
  cases Nat.lt_or_eq_of_le h2 with
  | inl hlt => exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ hlt) h1)
  | inr heq => exact Or.inr heq

theorem S_ge_one (u : SubsetSchedule) : ∀ n, 1 ≤ n → 1 ≤ u.S n
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => Nat.le_of_eq (S_one_forced u).symm
  | k + 2, _ => Nat.le_trans (S_ge_one u (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
      (Nat.le_trans (Nat.le_succ _) (u.lift_min (k + 1)))

theorem S_ge_id (u : SubsetSchedule) : ∀ n, n ≤ u.S n
  | 0 => Nat.zero_le _
  | k + 1 => Nat.le_trans (Nat.succ_le_succ (S_ge_id u k)) (u.lift_min k)

/-- Ballot D16: frugality (`S(n) = n`) pointwise minimizes backlog within `SubsetSchedule`. -/
theorem U_min_frugal (u : SubsetSchedule) : ∀ n, U frugal n ≤ U u n
  | 0 => by rw [U_ground_one frugal, U_ground_one u]; exact Nat.le_refl 1
  | k + 1 => by
    have h1 : k + 1 ≤ u.S (k + 1) := S_ge_id u (k + 1)
    have hpos : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hgap := pow2_gap (k + 1) (u.S (k + 1)) hpos h1
    have hmon := pow2_mono (k + 1) (u.S (k + 1)) h1
    show pow2 (k + 1) - (k + 1) ≤ pow2 (u.S (k + 1)) - u.S (k + 1)
    omega

theorem U_grows (u : SubsetSchedule) (n : Nat) (hn : 1 ≤ n) : U u n < U u (n + 1) := by
  have hmin := u.lift_min n
  have hcap := u.lift_cap n
  have hmon := pow2_mono (u.S n + 1) (u.S (n + 1)) hmin
  have h2 := pow2_succ (u.S n)
  have hpos := S_ge_one u n hn
  have hgs := pow2_ge_succ (u.S n)
  show pow2 (u.S n) - u.S n < pow2 (u.S (n + 1)) - u.S (n + 1)
  omega

theorem frugal_delta (n : Nat) : U frugal (n + 1) - U frugal n = pow2 n - 1 := by
  show (pow2 (n + 1) - (n + 1)) - (pow2 n - n) = pow2 n - 1
  have h := pow2_ge_succ n
  rw [pow2_succ]
  omega

def greedyS : Nat → Nat
  | 0 => 0
  | n + 1 => pow2 (greedyS n)

def greedy : SubsetSchedule where
  S := greedyS
  ground := rfl
  lift_min := fun n => pow2_ge_succ (greedyS n)
  lift_cap := fun _ => Nat.le_refl _

theorem greedy_delta (n : Nat) :
    U greedy (n + 1) - U greedy n =
      pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n := by
  show (pow2 (pow2 (greedyS n)) - pow2 (greedyS n)) - (pow2 (greedyS n) - greedyS n) =
       pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n
  have h5 : 2 * pow2 (greedyS n) ≤ pow2 (pow2 (greedyS n)) := pow2_ge_double (pow2 (greedyS n))
  have h6 : greedyS n ≤ pow2 (greedyS n) :=
    Nat.le_trans (Nat.le_succ _) (pow2_ge_succ (greedyS n))
  omega

def maxLen {α : Type} (f : Nat → List α) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxLen f n) (f n).length

theorem maxLen_ge {α : Type} (f : Nat → List α) :
    ∀ (n i : Nat), i < n → (f i).length ≤ maxLen f n
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    cases Nat.lt_succ_iff_lt_or_eq.mp hi with
    | inl hlt => exact Nat.le_trans (maxLen_ge f k i hlt) (Nat.le_max_left _ _)
    | inr heq => subst heq; exact Nat.le_max_right _ _

def extendFinList {s : Nat} (f : Fin (pow2 s) → List (Fin s)) : Nat → List (Fin s) :=
  fun i => if h : i < pow2 s then f ⟨i, h⟩ else []

/-- Ballot D14 (`glm_diagonal`): misses a longer saying over existing glyphs (does not derive `+1` glyph cost). -/
theorem glm_diagonal (s : Nat) (hs : 0 < s) (f : Fin (pow2 s) → List (Fin s)) :
    ∃ w : List (Fin s), ∀ p : Fin (pow2 s), f p ≠ w := by
  refine ⟨List.replicate (maxLen (extendFinList f) (pow2 s) + 1) ⟨0, hs⟩, ?_⟩
  intro p heq
  have h0 : extendFinList f p.val = f p := by
    unfold extendFinList
    rw [dif_pos p.isLt]
  have h1 : (extendFinList f p.val).length = maxLen (extendFinList f) (pow2 s) + 1 := by
    rw [h0, heq, len_replicate]
  have h2 := maxLen_ge (extendFinList f) (pow2 s) p.val p.isLt
  rw [h1] at h2
  exact Nat.not_succ_le_self _ h2

/-- Combined Bridge fence: an unbounded-length list report `Fin m → List (Fin 1)` at `glyphs = 1`
violates `HasCapacity id` whenever `2 ≤ m`. -/
theorem unbounded_list_violates_hasCapacity_id (m : Nat) (hm : 2 ≤ m) :
    let S : Stage.{0, 0} (Fin m) :=
      { glyphCount := 1, Expr := List (Fin 1), rep := fun i => List.replicate i.val ⟨0, by decide⟩ }
    ¬ HasCapacity id S := by
  intro S hCap
  have hRes : ∀ x y : Fin m, S.rep x = S.rep y → x = y := by
    intro x y hEq
    have hL := congrArg List.length hEq
    dsimp only [S] at hL
    rw [len_replicate, len_replicate] at hL
    exact Fin.ext hL
  have hBound : m ≤ 1 := capacity_lower_bound_of_resolves hCap hRes
  exact absurd (Nat.le_trans hm hBound) (by decide)

/-! ## 5.3 Tower Tally, Lookahead Tie-Break, Stabilization vs. Cantor Driver, `G39`, & Layer-3 Controls -/

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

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
    rw [ih, Nat.add_assoc]

def greedyTieRepA (i : Fin 4) : Bool := (i.val == 1) || (i.val == 3)
def greedyTieRepB (i : Fin 4) : Bool := (i.val == 1) || (i.val == 2)

/-- Prompt 6 witness: lookahead (`greedyTieRepB`) anticipates Stage-1 `{0≠2}` with 2 classes while
greedy Stage-0 split (`greedyTieRepA`) is forced to `≥ 3` glyphs under `HasCapacity id`. -/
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
        | zero => exact absurd (hRef 0 1 hRep) (by decide)
        | succ kb'' =>
          cases kb'' with
          | zero => exact absurd hRep h02
          | succ m => exact absurd hb (by omega)
    | succ ka' =>
      cases ka' with
      | zero =>
        cases kb with
        | zero => exact absurd (hRef 1 0 hRep) (by decide)
        | succ kb' =>
          cases kb' with
          | zero => rfl
          | succ kb'' =>
            cases kb'' with
            | zero => exact absurd (hRef 1 2 hRep) (by decide)
            | succ m => exact absurd hb (by omega)
      | succ ka'' =>
        cases ka'' with
        | zero =>
          cases kb with
          | zero => exact absurd hRep.symm h02
          | succ kb' =>
            cases kb' with
            | zero => exact absurd (hRef 2 1 hRep) (by decide)
            | succ kb'' =>
              cases kb'' with
              | zero => rfl
              | succ m => exact absurd hb (by omega)
        | succ m => exact absurd ha (by omega)
  exact capacity_lower_bound_of_resolves (m := 3) (cap := id) (S' := S3) hCap hRes3

theorem fin3_maximal_injective_stabilizes {P : Type u} {Y : Type w}
    (rep : Fin 3 → P) (hInj : Function.Injective rep) (need : Fin 3 → Y) :
    ¬ Nonempty (Obstruction (ReportTask.mk rep need)) := by
  rintro ⟨obs⟩
  exact obs.diffNeed (congrArg need (hInj obs.sameRep))

theorem cantor_no_surjection {P : Type u} (f : P → (P → Bool)) :
    ∃ g : P → Bool, ∀ p : P, f p ≠ g := by
  refine ⟨fun p => !(f p p), ?_⟩
  intro p hEq
  have hAt := congrFun hEq p
  cases hp : f p p <;> simp [hp] at hAt

theorem cantor_demand_driver_step {X : Type u} (S : Stage.{u, v} X)
    (f : S.Expr → (S.Expr → Bool)) :
    ∃ g : S.Expr → Bool, ∀ e : S.Expr, f e ≠ g :=
  cantor_no_surjection f

/-! ## Consolidated stage capacity & subset-schedule controls (from `0.1.5.5.1.StageCapacityControls`) -/

theorem lawfulLift_zeroCost_subsingleton {X : Type} {S S' : Stage.{0, 0} X}
    (l : LawfulLift S S') (hz : l.addedGlyphs = 0)
    (h : ∀ a b : S.Expr, a = b) (a b : S'.Expr) : a = b := by
  obtain ⟨x, rfl⟩ := l.zeroCost_surj hz a
  obtain ⟨y, rfl⟩ := l.zeroCost_surj hz b
  exact congrArg l.embed (h x y)

/-- Zero added glyphs need not mean zero new report information. -/
theorem zeroCost_can_gain_report_information :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ Resolves id S' ∧ ¬ Resolves id S := by
  obtain ⟨l, hz, hr⟩ := rule1_elimination_nonvacuous
  exact ⟨l, hz, hr, fun h => Bool.noConfusion (h false true rfl)⟩

theorem capacity_one_forces_subsingleton {X : Type} (S : Stage.{0, 0} X)
    (hCount : S.glyphCount = 1) (hCap : HasCapacity id S)
    (a b : S.Expr) : a = b := by
  obtain ⟨code, hInj⟩ := hCap
  apply hInj
  apply Fin.ext
  have ha : (code a).val < 1 := hCount ▸ (code a).isLt
  have hb : (code b).val < 1 := hCount ▸ (code b).isLt
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).trans
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)).symm

theorem two_expressions_exceed_capacity_one :
    ¬ HasCapacity id ({ glyphCount := 1, Expr := Fin 2, rep := id } : Stage.{0, 0} (Fin 2)) := by
  intro h
  have he := capacity_one_forces_subsingleton _ rfl h ⟨0, by decide⟩ ⟨1, by decide⟩
  exact Nat.zero_ne_one (congrArg Fin.val he)

theorem stockBacklog_mono (a b : Nat) (h : a ≤ b) :
    UofS a ≤ UofS b := by
  change pow2 a - a ≤ pow2 b - b
  induction b with
  | zero =>
      have he : a = 0 := by omega
      subst a
      exact Nat.le_refl _
  | succ k ih =>
      by_cases hk : a ≤ k
      · have h1 := ih hk
        have h2 := pow2_ge_succ k
        have h3 : pow2 (k + 1) = 2 * pow2 k := rfl
        omega
      · have he : a = k + 1 := by omega
        subst a
        exact Nat.le_refl _

theorem model_does_not_determine_third_stock : frugal.S 3 ≠ greedy.S 3 := by decide

private def extendWordList {α : Type} {m : Nat} (f : Fin m → List α) : Nat → List α :=
  fun i => if h : i < m then f ⟨i, h⟩ else []

theorem finite_words_not_exhaustive {α : Type} (letter : α) (m : Nat)
    (f : Fin m → List α) : ∃ w : List α, ∀ i : Fin m, f i ≠ w := by
  refine ⟨List.replicate (maxLen (extendWordList f) m + 1) letter, ?_⟩
  intro i heq
  have h0 : extendWordList f i.val = f i := by unfold extendWordList; rw [dif_pos i.isLt]
  have h1 : (extendWordList f i.val).length = maxLen (extendWordList f) m + 1 := by
    rw [h0, heq, List.length_replicate]
  have h2 := maxLen_ge (extendWordList f) m i.val i.isLt
  omega

/-- A weaker section law without the off-image `none` condition. -/
structure WeakLift (a b : Nat) where
  embed : Fin a → Fin b
  embedInj : ∀ x y, embed x = embed y → x = y
  retract : Fin b → Option (Fin a)
  retract_embed : ∀ e, retract (embed e) = some e

theorem weak_section_allows_off_image_value :
    ∃ l : WeakLift 1 2, (∀ e : Fin 1, l.embed e ≠ ⟨1, by decide⟩) ∧
      l.retract ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by
  refine ⟨{
    embed := fun _ => ⟨0, by decide⟩
    embedInj := fun x y _ => Subsingleton.elim x y
    retract := fun _ => some ⟨0, by decide⟩
    retract_embed := fun e => congrArg some (Subsingleton.elim _ e)
  }, ?_, rfl⟩
  intro e h
  exact Nat.zero_ne_one (congrArg Fin.val h)

end Aleph.LiftSchedules

/-! ## Public theorem axiom census -/

#print axioms Aleph.LiftSchedules.S_ge_id
#print axioms Aleph.LiftSchedules.S_ge_one
#print axioms Aleph.LiftSchedules.S_one_forced
#print axioms Aleph.LiftSchedules.S_three_range
#print axioms Aleph.LiftSchedules.S_two_forced
#print axioms Aleph.LiftSchedules.U_ground_one
#print axioms Aleph.LiftSchedules.U_grows
#print axioms Aleph.LiftSchedules.U_min_frugal
#print axioms Aleph.LiftSchedules.U_step_up
#print axioms Aleph.LiftSchedules.cantor_demand_driver_step
#print axioms Aleph.LiftSchedules.cantor_no_surjection
#print axioms Aleph.LiftSchedules.capacity_lower_bound_of_resolves
#print axioms Aleph.LiftSchedules.capacity_one_forces_subsingleton
#print axioms Aleph.LiftSchedules.certifiedStage_hasCapacity
#print axioms Aleph.LiftSchedules.certified_fin4_resolves_at_cap4
#print axioms Aleph.LiftSchedules.certified_unit_to_fin4_rejected_under_id_cap
#print axioms Aleph.LiftSchedules.cost0_cannot_win
#print axioms Aleph.LiftSchedules.eliminate_floor
#print axioms Aleph.LiftSchedules.eliminate_loses_patterns
#print axioms Aleph.LiftSchedules.eliminate_not_minimalLift
#print axioms Aleph.LiftSchedules.eliminate_shrinks_backlog
#print axioms Aleph.LiftSchedules.fin3_maximal_injective_stabilizes
#print axioms Aleph.LiftSchedules.finite_words_not_exhaustive
#print axioms Aleph.LiftSchedules.forget_embed_and_zeroCost_blocks_obstruction_resolution
#print axioms Aleph.LiftSchedules.forget_embed_and_zeroCost_forces_repCompat
#print axioms Aleph.LiftSchedules.frugal_delta
#print axioms Aleph.LiftSchedules.glm_diagonal
#print axioms Aleph.LiftSchedules.glyphTally_eq_init_plus_sum
#print axioms Aleph.LiftSchedules.greedy_delta
#print axioms Aleph.LiftSchedules.image_restricted_forget_embed_allows_rule1_split
#print axioms Aleph.LiftSchedules.lawfulLift_embed_inj
#print axioms Aleph.LiftSchedules.lawfulLift_preservesPrior
#print axioms Aleph.LiftSchedules.lawfulLift_retract_off_image_none
#print axioms Aleph.LiftSchedules.lawfulLift_sectionLaw
#print axioms Aleph.LiftSchedules.lawfulLift_zeroCost_subsingleton
#print axioms Aleph.LiftSchedules.len_replicate
#print axioms Aleph.LiftSchedules.lift_grows_debt
#print axioms Aleph.LiftSchedules.lookahead_beats_greedy_tie
#print axioms Aleph.LiftSchedules.maxLen_ge
#print axioms Aleph.LiftSchedules.minimalLift_cost_unique
#print axioms Aleph.LiftSchedules.minimalLift_rules_out_zero_cost
#print axioms Aleph.LiftSchedules.model_does_not_determine_third_stock
#print axioms Aleph.LiftSchedules.no_zeroCost_lift_unit_to_bool
#print axioms Aleph.LiftSchedules.off_image_withdrawal_underdetermined
#print axioms Aleph.LiftSchedules.oracle_sum_cheat_blocked_by_zeroCost_surj
#print axioms Aleph.LiftSchedules.pow2_gap
#print axioms Aleph.LiftSchedules.pow2_gap'
#print axioms Aleph.LiftSchedules.pow2_ge_double
#print axioms Aleph.LiftSchedules.pow2_ge_succ
#print axioms Aleph.LiftSchedules.pow2_mono
#print axioms Aleph.LiftSchedules.pow2_one
#print axioms Aleph.LiftSchedules.pow2_pos
#print axioms Aleph.LiftSchedules.pow2_succ
#print axioms Aleph.LiftSchedules.pow2_two
#print axioms Aleph.LiftSchedules.pow2_zero
#print axioms Aleph.LiftSchedules.repCompat_blocks_obstruction_resolution
#print axioms Aleph.LiftSchedules.resolves_not_implies_eliminable_empty
#print axioms Aleph.LiftSchedules.retract_forget_divergence_witness
#print axioms Aleph.LiftSchedules.rule1_elimination_nonvacuous
#print axioms Aleph.LiftSchedules.stockBacklog_mono
#print axioms Aleph.LiftSchedules.subset_cap_counterexample_three_way
#print axioms Aleph.LiftSchedules.tower_strict
#print axioms Aleph.LiftSchedules.two_expressions_exceed_capacity_one
#print axioms Aleph.LiftSchedules.unbounded_list_violates_hasCapacity_id
#print axioms Aleph.LiftSchedules.uncertified_unit_to_fin4_lawfulLift
#print axioms Aleph.LiftSchedules.weak_section_allows_off_image_value
#print axioms Aleph.LiftSchedules.witness_carrying_image_has_decoder
#print axioms Aleph.LiftSchedules.zeroCost_can_gain_report_information
#print axioms Aleph.LiftSchedules.zero_fresh_glyph_unary_word_control
