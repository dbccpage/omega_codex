import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Finite report capacity and lawful lifts

AuthorityEffect: None.

A stage supplies a report and a glyph count. A lift carries an embedding, a partial retraction and an old-report projection. The minimum in the finite counting example ranges over lifts satisfying its stated capacity contract.

Source: TheLibraryOfBabel/aleph_001.lean at 62385639f939, lines 1501–1804.
-/

set_option autoImplicit false

universe u v w

namespace Aleph.ReportCapacity

/-! ## 1.2 Standalone `Ch03_SnMssnCapacity` Framework & First-Fragment Bridge -/

structure ReportTask (X : Type u) (P : Type v) (Y : Type w) where
  rep  : X → P
  need : X → Y

structure Obstruction {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Type max u w where
  x        : X
  y        : X
  sameRep  : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

def Eliminable {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Prop :=
  Aleph.Obstruction.Factors T.rep T.need

theorem not_eliminable_of_obstruction {X : Type u} {P : Type v} {Y : Type w}
    {T : ReportTask X P Y} (obs : Obstruction T) : ¬ Eliminable T :=
  Aleph.Obstruction.O_blocks_factors T.rep T.need ⟨obs.sameRep, obs.diffNeed⟩

structure Stage (X : Type u) : Type (max u (v + 1)) where
  glyphCount : Nat
  Expr       : Type v
  rep        : X → Expr

structure LawfulLift {X : Type u} (S S' : Stage.{u, v} X) where
  addedGlyphs    : Nat
  countLaw       : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed     : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : Function.Injective glyphEmbed
  embed          : S.Expr → S'.Expr
  retract        : S'.Expr → Option S.Expr
  retract_iff    : ∀ e' e, retract e' = some e ↔ embed e = e'
  zeroCost_surj  : addedGlyphs = 0 → Function.Surjective embed
  forget         : S'.Expr → S.Expr
  forget_rep     : ∀ x, forget (S'.rep x) = S.rep x

def Resolves {X : Type u} {Y : Type w} (need : X → Y) (S' : Stage.{u, v} X) : Prop :=
  ∀ x y, S'.rep x = S'.rep y → need x = need y

structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop

inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass X Y S need) where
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

structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage  : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def HasCapacity {X : Type u} (cap : Nat → Nat) (S : Stage.{u, v} X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code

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
  | 0, _, _, h => by cases h
  | k + 1, hk, i, h => by
    dsimp only [findHit] at h
    split at h
    · injection h with hEq
      subst hEq
      assumption
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i.val)
  | k + 1, hk, h, i, hi => by
    dsimp only [findHit] at h
    split at h
    · cases h
    · rename_i hNe
      cases Nat.lt_succ_iff_lt_or_eq.mp hi with
      | inl hLt => exact findHit_none f last k (Nat.le_of_lt hk) h i hLt
      | inr hEq =>
        have hIdx : i = ⟨k, hk⟩ := Fin.ext hEq
        subst hIdx
        exact hNe

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if hLt : y.val < lastVal.val then
    ⟨y.val, Nat.lt_of_lt_of_le hLt (Nat.le_of_lt_succ lastVal.isLt)⟩
  else
    ⟨y.val - 1, by
      have hyLt : y.val < n + 1 := y.isLt
      have hGt : lastVal.val < y.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (fun hv => hy (Fin.ext hv.symm))
      exact Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le lastVal.val) hGt)
        (Nat.lt_of_lt_of_le hyLt (Nat.le_refl (n + 1)))⟩

private theorem shrinkVal_val_lt {n : Nat} {lastVal y : Fin (n + 1)} (hy : y ≠ lastVal)
    (hlt : y.val < lastVal.val) : (shrinkVal lastVal y hy).val = y.val := by
  dsimp only [shrinkVal]
  rw [dif_pos hlt]

private theorem shrinkVal_val_ge {n : Nat} {lastVal y : Fin (n + 1)} (hy : y ≠ lastVal)
    (hge : ¬ y.val < lastVal.val) : (shrinkVal lastVal y hy).val = y.val - 1 := by
  dsimp only [shrinkVal]
  rw [dif_neg hge]

private theorem nat_sub_one_inj {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a - 1 = b - 1) : a = b := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a' =>
    cases b with
    | zero => exact absurd hb (Nat.lt_irrefl 0)
    | succ b' => exact congrArg Nat.succ h

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal : (shrinkVal lastVal y₁ hy₁).val = (shrinkVal lastVal y₂ hy₂).val :=
    congrArg Fin.val hEq
  by_cases h1 : y₁.val < lastVal.val <;> by_cases h2 : y₂.val < lastVal.val
  · rw [shrinkVal_val_lt hy₁ h1, shrinkVal_val_lt hy₂ h2] at hVal
    exact Fin.ext hVal
  · rw [shrinkVal_val_lt hy₁ h1, shrinkVal_val_ge hy₂ h2] at hVal
    have hGt2 : lastVal.val < y₂.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun hv => hy₂ (Fin.ext hv.symm))
    have hLe : lastVal.val ≤ y₁.val := by
      have : lastVal.val ≤ y₂.val - 1 := Nat.le_pred_of_lt hGt2
      rwa [← hVal] at this
    exact absurd hLe (Nat.not_le_of_gt h1)
  · rw [shrinkVal_val_ge hy₁ h1, shrinkVal_val_lt hy₂ h2] at hVal
    have hGt1 : lastVal.val < y₁.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun hv => hy₁ (Fin.ext hv.symm))
    have hLe : lastVal.val ≤ y₂.val := by
      have : lastVal.val ≤ y₁.val - 1 := Nat.le_pred_of_lt hGt1
      rwa [hVal] at this
    exact absurd hLe (Nat.not_le_of_gt h2)
  · rw [shrinkVal_val_ge hy₁ h1, shrinkVal_val_ge hy₂ h2] at hVal
    have hPos1 : 0 < y₁.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun hv => hy₁ (Fin.ext hv.symm)))
    have hPos2 : 0 < y₂.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun hv => hy₂ (Fin.ext hv.symm)))
    exact Fin.ext (nat_sub_one_inj hPos1 hPos2 hVal)

/-- Constructive finite pigeonhole principle (`0 Classical.choice`, `0 propext`). -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hSearch : findHit f lastVal (n + 1) (Nat.le_refl (n + 1)) with
    | some i =>
      refine ⟨i.castSucc, lastIdx, ?_, findHit_some f lastVal (n + 1) (Nat.le_refl _) i hSearch⟩
      intro hEq
      have hVal : i.val = n + 1 := congrArg Fin.val hEq
      exact absurd hVal (Nat.ne_of_lt i.isLt)
    | none =>
      have hAvoid : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal := fun i =>
        findHit_none f lastVal (n + 1) (Nat.le_refl _) hSearch i i.isLt
      let shrink (i : Fin (n + 1)) : Fin n :=
        shrinkVal lastVal (f i.castSucc) (hAvoid i)
      rcases fin_pigeonhole shrink with ⟨i, j, hNe, hEqShrink⟩
      refine ⟨i.castSucc, j.castSucc, ?_, shrinkVal_inj (hAvoid i) (hAvoid j) hEqShrink⟩
      intro hEq
      exact hNe (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hEq))

/-- **First-Fragment witness (`Ch03` alone generates no counting demand):**
There exists a valid `WitnessTower Unit` whose `addedGlyphs = 0` at every stage. -/
theorem ch03_alone_no_demand :
    ∃ T : WitnessTower.{0, 0} Unit, ∀ n, (T.liftAt n).addedGlyphs = 0 := by
  let S₀ : Stage.{0, 0} Unit := { glyphCount := 0, Expr := Unit, rep := fun _ => () }
  let L₀ : LawfulLift S₀ S₀ :=
    { addedGlyphs := 0
      countLaw := rfl
      glyphEmbed := id
      glyphEmbed_inj := fun _ _ h => h
      embed := id
      retract := some
      retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
      zeroCost_surj := fun _ u => ⟨u, rfl⟩
      forget := id
      forget_rep := fun _ => rfl }
  exact ⟨{ stage := fun _ => S₀, liftAt := fun _ => L₀ }, fun _ => rfl⟩

/-- Nonvacuous boundary control: both stages exist because the input type is Empty.
The current lift contract permits no lift at all from Empty expressions to Unit,
regardless of the positive glyph-count increment, because `forget` is total.
This is a limitation of this transition contract, not a glyph-cost lower bound. -/
theorem empty_expr_no_lawful_lift_to_unit :
    let S0 : Stage.{0, 0} Empty :=
      { glyphCount := 0, Expr := Empty, rep := id }
    let S1 : Stage.{0, 0} Empty :=
      { glyphCount := 1, Expr := Unit, rep := Empty.elim }
    ¬ Nonempty (LawfulLift S0 S1) := by
  dsimp only
  rintro ⟨l⟩
  exact nomatch (l.forget ())

/-- Bridge Lemma A (`Ch03` obstruction from `HasCapacity id` at `glyphCount = n`):
Any stage `S` for `Fin (n + 1)` with `glyphCount = n` and `HasCapacity id S` exhibits a
concrete `Obstruction` on `need := id`, fails `Eliminable`, and fails `Resolves id S`. -/
theorem ch03_counting_obstruction_at_stage {n : Nat}
    (S : Stage.{0, 0} (Fin (n + 1))) (hCnt : S.glyphCount = n) (hCap : HasCapacity id S) :
    (∃ _ : Obstruction (ReportTask.mk S.rep (id : Fin (n + 1) → Fin (n + 1))), True) ∧
    ¬ Eliminable (ReportTask.mk S.rep (id : Fin (n + 1) → Fin (n + 1))) ∧
    ¬ Resolves (id : Fin (n + 1) → Fin (n + 1)) S := by
  rcases hCap with ⟨code, hInj⟩
  let f : Fin (n + 1) → Fin n := fun i =>
    let y := code (S.rep i)
    ⟨y.val, Nat.lt_of_lt_of_eq y.isLt hCnt⟩
  rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
  have hCodeEq : code (S.rep i) = code (S.rep j) := by
    have hVal : (f i).val = (f j).val := congrArg Fin.val hEq
    exact Fin.ext hVal
  have hRepEq : S.rep i = S.rep j := hInj hCodeEq
  have obs : Obstruction (ReportTask.mk S.rep (id : Fin (n + 1) → Fin (n + 1))) :=
    { x := i, y := j, sameRep := hRepEq, diffNeed := hNe }
  refine ⟨⟨obs, trivial⟩, not_eliminable_of_obstruction obs, ?_⟩
  intro hRes
  exact hNe (hRes i j hRepEq)

/-- Bridge Lemma B (`Ch03` `EvolutionStep.minimalLift 1`):
At counting stage `n + 1` distinguishing `n + 2` consecutive repertoires under capacity `HasCapacity id`,
resolving `need := id : Fin (n + 2) → Fin (n + 2)` forces a minimal lift of cost `k = 1`. -/
def ch03MinimalCountingStep (n : Nat)
    (repS : Fin (n + 2) → Fin (n + 1)) :
    let S : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
    let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := { Admissible := fun S' _ => HasCapacity id S' }
    EvolutionStep S id C :=
  let S : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
  let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := { Admissible := fun S' _ => HasCapacity id S' }
  let S' : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 2, Expr := Fin (n + 2), rep := id }
  let lift : LawfulLift S S' :=
    { addedGlyphs := 1
      countLaw := rfl
      glyphEmbed := Fin.castSucc
      glyphEmbed_inj := fun x y h => Fin.ext (by have hv : (Fin.castSucc x).val = (Fin.castSucc y).val := congrArg Fin.val h; exact hv)
      embed := Fin.castSucc
      retract := fun y => if h : y.val < n + 1 then some ⟨y.val, h⟩ else none
      retract_iff := fun e' e => by
        constructor
        · intro h
          split at h
          · injection h with heq
            subst heq
            exact Fin.ext rfl
          · cases h
        · intro h
          subst h
          split
          · rfl
          · rename_i hNotLt
            exact absurd e.isLt hNotLt
      zeroCost_surj := fun hz => absurd hz (Nat.succ_ne_zero 0)
      forget := repS
      forget_rep := fun _ => rfl }
  EvolutionStep.minimalLift 1 (Nat.zero_lt_succ 0) S' lift rfl ⟨id, fun _ _ h => h⟩ (fun _ _ h => h)
    (fun S₀ l₀ hAdm hRes => by
      cases hz : l₀.addedGlyphs with
      | zero =>
        have hCnt : S₀.glyphCount = n + 1 := by
          rw [l₀.countLaw, hz, Nat.add_zero]
        exact absurd hRes (ch03_counting_obstruction_at_stage S₀ hCnt hAdm).2.2
      | succ m => exact Nat.succ_le_succ (Nat.zero_le m))

theorem ch03_counting_forces_minimal_lift (n : Nat) (repS : Fin (n + 2) → Fin (n + 1)) :
    let S : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
    let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := { Admissible := fun S' _ => HasCapacity id S' }
    ∃ step : EvolutionStep S id C,
      match step with
      | .minimalLift k _ _ _ _ _ _ _ => k = 1
      | _ => False :=
  ⟨ch03MinimalCountingStep n repS, rfl⟩

/-- The empty/single-label countermodels allow at most one distinct report. -/
def HaltsAtMostOne (R : Type) : Prop := ∀ x y : R, x = y

theorem haltsAtMostOne_iff_subsingleton (R : Type) : HaltsAtMostOne R ↔ Subsingleton R :=
  ⟨fun h => ⟨h⟩, fun h => h.elim⟩

/-- The old two-field witness and the functional obstruction have the same pairs. -/
theorem obstruction_iff_witness {H : Type u} {R : Type v} {A : Type w}
    (rep : H → R) (need : H → A) :
    Nonempty (Obstruction (ReportTask.mk rep need)) ↔ Aleph.Obstruction.ExistsPair rep need :=
  ⟨fun ⟨obs⟩ => ⟨obs.x, obs.y, obs.sameRep, obs.diffNeed⟩,
    fun ⟨a, b, hab⟩ => ⟨⟨a, b, hab.1, hab.2⟩⟩⟩

#print axioms obstruction_iff_witness
#print axioms not_eliminable_of_obstruction

end Aleph.ReportCapacity

/-! ## Public theorem axiom census -/

#print axioms Aleph.ReportCapacity.ch03_alone_no_demand
#print axioms Aleph.ReportCapacity.ch03_counting_forces_minimal_lift
#print axioms Aleph.ReportCapacity.ch03_counting_obstruction_at_stage
#print axioms Aleph.ReportCapacity.empty_expr_no_lawful_lift_to_unit
#print axioms Aleph.ReportCapacity.fin_pigeonhole
#print axioms Aleph.ReportCapacity.haltsAtMostOne_iff_subsingleton
