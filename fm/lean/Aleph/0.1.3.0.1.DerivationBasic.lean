import Aleph.«0.0.0.0.2.Relation»

/-!
# Aleph.«0.1.3.0.1.DerivationBasic»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/DerivationBasic.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`fm/lean/AnomalonCosmos/U1/19L57G1/Basic.lean` states the same signatures for the declarations it shares with this file. One declaration here carries both sources. The extra declarations in this file are not claims of that other source.
-/
/-!
# Core model

A *token-erased abstraction* of `code/derivation/model.py` and
`observe.py`: presentation tokens are deliberately absent (data are
counted, not named); token-level datum deduplication is bridged by the
erasure simulation in `Derivation/Erasure.lean`.  The admitted instance,
rule, and requirement collections are sets in the Python model, so every
admission here uses deduplicating insertion (`insertNew`): repeated
admission of any event kind is idempotent, matching Python.

A regime is the admitted state: a count of admitted data (internal identity
is the index), a list of judgment-form arities, admitted judgment
instances, forms carrying the uniform all-tuples rule, and externally
imposed separation requirements.
-/

set_option autoImplicit false

namespace Derivation

export Aleph.Relation (insertNew insertNew_nil insertNew_of_not_mem insertNew_of_mem mem_insertNew)


/-- Judgment instance: a form index and an argument tuple of datum indices. -/
abbrev Inst := Nat × List Nat

structure Regime where
  data  : Nat
  forms : List Nat
  insts : List Inst
  rules : List Nat
  reqs  : List (Nat × Nat)
deriving Repr, DecidableEq

/-- Well-formed regime: instances respect form arity and datum bounds,
rules name admitted forms, requirements are ordered pairs of admitted data,
and every form has arity at least one. -/
def Regime.wf (r : Regime) : Prop :=
  (∀ p ∈ r.insts,
      p.1 < r.forms.length ∧
      p.2.length = r.forms.getD p.1 0 ∧
      ∀ a ∈ p.2, a < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ q ∈ r.reqs, q.1 < q.2 ∧ q.2 < r.data) ∧
  (∀ a ∈ r.forms, 1 ≤ a)

/-- A context: a judgment form with slots, where `none` is a hole. -/
structure Ctx where
  form  : Nat
  slots : List (Option Nat)
deriving Repr, DecidableEq

/-- Plugging fills every hole with the same datum. -/
def plug (c : Ctx) (d : Nat) : Inst :=
  (c.form, c.slots.map (fun s => s.getD d))

/-- Derivability: membership in the admitted instances, or coverage by a
uniform all-tuples rule.  No other inference is admitted. -/
def derivable (r : Regime) (i : Inst) : Prop :=
  i ∈ r.insts ∨ i.1 ∈ r.rules

instance (r : Regime) (i : Inst) : Decidable (derivable r i) := by
  unfold derivable; infer_instance

/-- A slot is admissible when it is a hole or names an admitted datum. -/
def slotOk (n : Nat) : Option Nat → Prop
  | none => True
  | some x => x < n

instance (n : Nat) (s : Option Nat) : Decidable (slotOk n s) :=
  match s with
  | none => isTrue trivial
  | some x => Nat.decLt x n

/-- Well-formed context relative to a regime: the form is admitted, the
slot count matches the form's arity, at least one slot is a hole (a
context observes; a hole-free slot tuple is an instance, not a context —
matching the Python enumeration), and every filled slot names an admitted
datum. -/
def wfCtx (r : Regime) (c : Ctx) : Prop :=
  c.form < r.forms.length ∧
  c.slots.length = r.forms.getD c.form 0 ∧
  none ∈ c.slots ∧
  ∀ s ∈ c.slots, slotOk r.data s

instance (r : Regime) (c : Ctx) : Decidable (wfCtx r c) := by
  unfold wfCtx; infer_instance

/-- Observational collapse: no well-formed context separates the two data
by positive derivability. -/
def collapsed (r : Regime) (d d' : Nat) : Prop :=
  ∀ c : Ctx, wfCtx r c → (derivable r (plug c d) ↔ derivable r (plug c d'))

/-- Internal separability (the declared sense): some well-formed context
witnesses a difference in positive derivability.  Stated existentially so
that every separability proof carries its witness. -/
def separable (r : Regime) (d d' : Nat) : Prop :=
  ∃ c : Ctx, wfCtx r c ∧
    ¬ (derivable r (plug c d) ↔ derivable r (plug c d'))

/-- Separability contradicts collapse (constructively). -/
theorem separable_not_collapsed {r : Regime} {d d' : Nat}
    (h : separable r d d') : ¬ collapsed r d d' :=
  fun hc => h.elim fun c hc' => hc'.2 (hc c hc'.1)

/-! ## Admission events and replay -/

inductive Event where
  | supply       (token : Nat)
  | admitDatum
  | admitForm    (arity : Nat)
  | admitInst    (form : Nat) (args : List Nat)
  | admitRuleAll (form : Nat)
  | impose       (i j : Nat)
deriving Repr, DecidableEq

/-- One admission step.  `none` signals an ill-formed admission.  A bare
supply provably changes nothing (`supply_no_op` in `Aleph.«0.4.4.0.64.Inertia»`). -/
def stepE (r : Regime) : Event → Option Regime
  | .supply _ => some r
  | .admitDatum => some { r with data := r.data + 1 }
  | .admitForm a =>
      if 1 ≤ a then some { r with forms := r.forms ++ [a] } else none
  | .admitInst f args =>
      if f < r.forms.length ∧ args.length = r.forms.getD f 0 ∧
          (∀ x ∈ args, x < r.data) then
        some { r with insts := insertNew r.insts (f, args) }
      else none
  | .admitRuleAll f =>
      if f < r.forms.length then
        some { r with rules := insertNew r.rules f }
      else none
  | .impose i j =>
      if i < j ∧ j < r.data then
        some { r with reqs := insertNew r.reqs (i, j) }
      else none

/-- Replay: fold the recorded history over a base regime.  All-or-nothing:
an ill-formed event poisons the whole history. -/
def replayE (h : List Event) (base : Regime) : Option Regime :=
  h.foldlM stepE base

/-! ## Candidate augmentations (deltas) -/

inductive Item where
  | newDatum
  | newForm    (arity : Nat)
  | newInst    (form : Nat) (args : List Nat)
  | newRuleAll (form : Nat)
deriving Repr, DecidableEq

/-- Each augmentation is the corresponding event without an imposition. -/
def Item.toEvent : Item → Event
  | .newDatum => .admitDatum
  | .newForm arity => .admitForm arity
  | .newInst form args => .admitInst form args
  | .newRuleAll form => .admitRuleAll form

def applyItem (r : Regime) (item : Item) : Option Regime :=
  stepE r item.toEvent

def applyDelta (r : Regime) (δ : List Item) : Option Regime :=
  δ.foldlM applyItem r

/-- A valid response to the requirement `Separate (i, j)` on `r`: the delta
applies and the result separates the target while keeping every previously
imposed requirement separated. -/
def validResponse (r : Regime) (i j : Nat) (δ : List Item) : Prop :=
  ∃ s, applyDelta r δ = some s ∧ separable s i j ∧
    ∀ q ∈ r.reqs, separable s q.1 q.2

/-- The registered response interface takes endpoints from the source carrier.
It also supplies their bounds after executing a successful delta. -/
abbrev validRegisteredResponse (r : Regime) (i j : Fin r.data) (δ : List Item) : Prop :=
  validResponse r i.val j.val δ

/-! ## The Challenge 3 regimes

Reading L: only explicit retention admits; two data, no forms, no
instances, the imposed requirement.  Reading F: the initial inscription is
admitted at genesis; three data. -/

def R2L : Regime := ⟨2, [], [], [], [(0, 1)]⟩
def R2F : Regime := ⟨3, [], [], [], [(1, 2)]⟩

theorem R2L_wf : R2L.wf := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [R2L]

theorem R2F_wf : R2F.wf := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [R2F]

private theorem getD_append_left {α : Type} :
    ∀ (l r : List α) (d : α) (i : Nat), i < l.length → (l ++ r).getD i d = l.getD i d
  | [], _, _, _, h => by cases h
  | _ :: l, r, d, 0, _ => rfl
  | _ :: l, r, d, i + 1, h => by
      simp only [List.cons_append, List.getD_cons_succ]
      exact getD_append_left l r d i (Nat.lt_of_succ_lt_succ h)

/-- Any successful `stepE` preserves regime well-formedness. -/
theorem stepE_preserves_wf {r r' : Regime} {e : Event}
    (hwf : r.wf) (hstep : stepE r e = some r') : r'.wf := by
  obtain ⟨hinst, hrule, hreq, hform⟩ := hwf
  cases e with
  | supply _ =>
      cases hstep
      exact ⟨hinst, hrule, hreq, hform⟩
  | admitDatum =>
      cases hstep
      refine ⟨?_, hrule, ?_, hform⟩
      · intro p hp
        obtain ⟨hf, hl, ha⟩ := hinst p hp
        exact ⟨hf, hl, fun a ha' => Nat.lt_succ_of_lt (ha a ha')⟩
      · intro q hq
        obtain ⟨h1, h2⟩ := hreq q hq
        exact ⟨h1, Nat.lt_succ_of_lt h2⟩
  | admitForm a =>
      simp only [stepE] at hstep
      split at hstep
      · rename_i ha
        cases hstep
        refine ⟨?_, ?_, hreq, ?_⟩
        · intro p hp
          obtain ⟨hf, hl, hd⟩ := hinst p hp
          refine ⟨?_, ?_, hd⟩
          · show p.1 < (r.forms ++ [a]).length
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt hf
          · rw [hl, getD_append_left r.forms [a] 0 p.1 hf]
        · intro f hf
          show f < (r.forms ++ [a]).length
          rw [List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_lt (hrule f hf)
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hform x hx
          · cases List.mem_singleton.mp hx
            exact ha
      · cases hstep
  | admitInst f args =>
      simp only [stepE] at hstep
      split at hstep
      · rename_i hok
        cases hstep
        refine ⟨?_, hrule, hreq, hform⟩
        intro p hp
        rcases mem_insertNew.mp hp with hp | hp
        · exact hinst p hp
        · subst hp
          exact hok
      · cases hstep
  | admitRuleAll f =>
      simp only [stepE] at hstep
      split at hstep
      · rename_i hf
        cases hstep
        refine ⟨hinst, ?_, hreq, hform⟩
        intro g hg
        rcases mem_insertNew.mp hg with hg | hg
        · exact hrule g hg
        · subst hg
          exact hf
      · cases hstep
  | impose i j =>
      simp only [stepE] at hstep
      split at hstep
      · rename_i hij
        cases hstep
        refine ⟨hinst, hrule, ?_, hform⟩
        intro q hq
        rcases mem_insertNew.mp hq with hq | hq
        · exact hreq q hq
        · subst hq
          exact hij
      · cases hstep

/-- Replay preserves regime well-formedness. -/
theorem replayE_preserves_wf {h : List Event} {base r : Regime}
    (hwf : base.wf) (hrep : replayE h base = some r) : r.wf := by
  induction h generalizing base with
  | nil =>
      cases hrep
      exact hwf
  | cons e es ih =>
      simp only [replayE, List.foldlM_cons] at hrep
      cases hstep : stepE base e with
      | none =>
          rw [hstep] at hrep
          cases hrep
      | some mid =>
          rw [hstep] at hrep
          exact ih (stepE_preserves_wf hwf hstep) hrep

/-- Applying a single candidate item preserves regime well-formedness. -/
theorem applyItem_preserves_wf {r r' : Regime} {it : Item}
    (hwf : r.wf) (happ : applyItem r it = some r') : r'.wf := by
  obtain ⟨hinst, hrule, hreq, hform⟩ := hwf
  cases it with
  | newDatum =>
      cases happ
      refine ⟨?_, hrule, ?_, hform⟩
      · intro p hp
        obtain ⟨hf, hl, ha⟩ := hinst p hp
        exact ⟨hf, hl, fun a ha' => Nat.lt_succ_of_lt (ha a ha')⟩
      · intro q hq
        obtain ⟨h1, h2⟩ := hreq q hq
        exact ⟨h1, Nat.lt_succ_of_lt h2⟩
  | newForm a =>
      simp only [applyItem, Item.toEvent, stepE] at happ
      split at happ
      · rename_i ha
        cases happ
        refine ⟨?_, ?_, hreq, ?_⟩
        · intro p hp
          obtain ⟨hf, hl, hd⟩ := hinst p hp
          refine ⟨?_, ?_, hd⟩
          · show p.1 < (r.forms ++ [a]).length
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt hf
          · rw [hl, getD_append_left r.forms [a] 0 p.1 hf]
        · intro f hf
          show f < (r.forms ++ [a]).length
          rw [List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_lt (hrule f hf)
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hform x hx
          · cases List.mem_singleton.mp hx
            exact ha
      · cases happ
  | newInst f args =>
      simp only [applyItem, Item.toEvent, stepE] at happ
      split at happ
      · rename_i hok
        cases happ
        refine ⟨?_, hrule, hreq, hform⟩
        intro p hp
        rcases mem_insertNew.mp hp with hp | hp
        · exact hinst p hp
        · subst hp
          exact hok
      · cases happ
  | newRuleAll f =>
      simp only [applyItem, Item.toEvent, stepE] at happ
      split at happ
      · rename_i hf
        cases happ
        refine ⟨hinst, ?_, hreq, hform⟩
        intro g hg
        rcases mem_insertNew.mp hg with hg | hg
        · exact hrule g hg
        · subst hg
          exact hf
      · cases happ

theorem applyItem_eq_stepE (r : Regime) (it : Item) :
    applyItem r it = stepE r it.toEvent := by
  cases it <;> rfl

theorem applyDelta_eq_replayE (r : Regime) (δ : List Item) :
    applyDelta r δ = replayE (δ.map Item.toEvent) r := by
  induction δ generalizing r with
  | nil => rfl
  | cons it rest ih =>
    simp only [applyDelta, replayE, List.map_cons, List.foldlM_cons, ← applyItem_eq_stepE]
    cases h : applyItem r it with
    | none => rfl
    | some mid => exact ih mid

/-- Applying a single candidate item preserves regime well-formedness
(delegates to `stepE_preserves_wf`). -/
theorem applyItem_preserves_wf {r r' : Regime} {it : Item}
    (hwf : r.wf) (happ : applyItem r it = some r') : r'.wf :=
  stepE_preserves_wf hwf ((applyItem_eq_stepE r it).symm.trans happ)

/-- Applying a candidate delta preserves regime well-formedness
(delegates to `replayE_preserves_wf`). -/
theorem applyDelta_preserves_wf {δ : List Item} {r r' : Regime}
    (hwf : r.wf) (happ : applyDelta r δ = some r') : r'.wf :=
  replayE_preserves_wf hwf ((applyDelta_eq_replayE r δ).symm.trans happ)

/-- Datum count is monotone non-decreasing across `applyDelta`. -/
theorem applyItem_data_le {r s : Regime} {it : Item} (h : applyItem r it = some s) :
    r.data ≤ s.data := by
  cases it with
  | newDatum => cases h; exact Nat.le_succ r.data
  | newForm a =>
    simp only [applyItem] at h
    split at h
    · cases h; exact Nat.le_refl _
    · cases h
  | newInst f args =>
    simp only [applyItem] at h
    split at h
    · cases h; exact Nat.le_refl _
    · cases h
  | newRuleAll f =>
    simp only [applyItem] at h
    split at h
    · cases h; exact Nat.le_refl _
    · cases h

theorem applyDelta_data_le {r s : Regime} {δ : List Item}
    (h : applyDelta r δ = some s) : r.data ≤ s.data := by
  induction δ generalizing r with
  | nil => cases h; exact Nat.le_refl _
  | cons it rest ih =>
    simp only [applyDelta, List.foldlM_cons] at h
    cases hit : applyItem r it with
    | none => rw [hit] at h; cases h
    | some mid =>
      rw [hit] at h
      exact Nat.le_trans (applyItem_data_le hit) (ih h)

/-- With no admitted instances, every pair of data is collapsed (pure
`DerivationBasic` form used by `GrammarMinimum` without importing R5 `Inertia`). -/
theorem collapsed_of_empty_insts (r : Regime) (hi : r.insts = []) (d d' : Nat) :
    collapsed r d d' := by
  intro c _
  constructor <;> intro h <;> cases h with
  | inl hm => rw [hi] at hm; cases hm
  | inr hr => exact Or.inr hr

/-- Appending instances that mention neither `d` nor `d'` preserves collapse
(pure `DerivationBasic` mention lemma used by `GrammarMinimum` without importing R5 `Mention`). -/
theorem collapsed_append_irrelevant (r : Regime) (extra : List Inst) (d d' : Nat)
    (hd : ∀ p ∈ extra, d ∉ p.2) (hd' : ∀ p ∈ extra, d' ∉ p.2) :
    collapsed { r with insts := r.insts ++ extra } d d' ↔ collapsed r d d' := by
  have plug_mem (c : Ctx) (hc : none ∈ c.slots) (x : Nat)
      (hx : ∀ p ∈ extra, x ∉ p.2) :
      plug c x ∈ r.insts ++ extra ↔ plug c x ∈ r.insts := by
    have hm : x ∈ (plug c x).2 := List.mem_map.mpr ⟨none, hc, rfl⟩
    constructor
    · intro h
      rcases List.mem_append.mp h with h1 | h2
      · exact h1
      · exact False.elim (hx (plug c x) h2 hm)
    · exact fun h => List.mem_append.mpr (Or.inl h)
  have deriv_iff (c : Ctx) (hc : none ∈ c.slots) (x : Nat)
      (hx : ∀ p ∈ extra, x ∉ p.2) :
      derivable { r with insts := r.insts ++ extra } (plug c x) ↔
        derivable r (plug c x) := by
    unfold derivable
    exact or_congr_left (plug_mem c hc x hx)
  have wf_iff (c : Ctx) :
      wfCtx { r with insts := r.insts ++ extra } c ↔ wfCtx r c := Iff.rfl
  constructor
  · intro h c hwf
    have hc := h c ((wf_iff c).mpr hwf)
    exact (deriv_iff c hwf.2.2.1 d hd).symm.trans (hc.trans (deriv_iff c hwf.2.2.1 d' hd'))
  · intro h c hwf
    have hwf' := (wf_iff c).mp hwf
    exact (deriv_iff c hwf'.2.2.1 d hd).trans ((h c hwf').trans (deriv_iff c hwf'.2.2.1 d' hd').symm)

#print axioms insertNew_idempotent
#print axioms separable_not_collapsed
#print axioms stepE_preserves_wf
#print axioms replayE_preserves_wf
#print axioms applyItem_eq_stepE
#print axioms applyDelta_eq_replayE
#print axioms applyItem_preserves_wf
#print axioms applyDelta_preserves_wf
#print axioms applyDelta_data_le
#print axioms collapsed_of_empty_insts
#print axioms collapsed_append_irrelevant

/-- Key collapse lemma: with no admitted instances, derivability depends
only on the form, hence every pair of data is observationally collapsed
(uniform rules cannot separate). -/
theorem collapsed_of_no_insts (r : Regime) (hi : r.insts = [])
    (d d' : Nat) : collapsed r d d' := by
  intro c _
  constructor <;> intro h <;>
    cases h with
    | inl h => rw [hi] at h; cases h
    | inr h => exact Or.inr h

/-- Every plugged instance mentions its datum, because every
well-formed context has a hole and the hole receives it. -/
theorem mem_plug_of_hole {c : Ctx} (h : none ∈ c.slots) (d : Nat) :
    d ∈ (plug c d).2 := by
  simp only [plug]
  exact List.mem_map.mpr ⟨none, h, rfl⟩

/-! ## R3 — the mention lemma -/

/-- **R3.**  Adding instances that mention neither target datum leaves
the collapse of that pair exactly as it was.

This is the statement the pruning uses: an instance-only delta can only
change the target pair's profiles by mentioning a target datum. -/
theorem collapsed_append_unmentioning
    (r : Regime) (new : List Inst) (d d' : Nat)
    (hd : ∀ p ∈ new, d ∉ p.2) (hd' : ∀ p ∈ new, d' ∉ p.2) :
    collapsed { r with insts := r.insts ++ new } d d' ↔ collapsed r d d' := by
  have key : ∀ (e : Nat) (c : Ctx), none ∈ c.slots →
      (∀ p ∈ new, e ∉ p.2) →
      (derivable { r with insts := r.insts ++ new } (plug c e)
        ↔ derivable r (plug c e)) := by
    intro e c hhole hnew
    constructor
    · rintro (hm | hr)
      · rcases List.mem_append.mp hm with h | h
        · exact Or.inl h
        · exact absurd (mem_plug_of_hole hhole e) (hnew _ h)
      · exact Or.inr hr
    · rintro (hm | hr)
      · exact Or.inl (List.mem_append.mpr (Or.inl hm))
      · exact Or.inr hr
  constructor
  · intro h c hc
    have hhole : none ∈ c.slots := hc.2.2.1
    rw [← key d c hhole hd, ← key d' c hhole hd']
    exact h c hc
  · intro h c hc
    have hhole : none ∈ c.slots := hc.2.2.1
    rw [key d c hhole hd, key d' c hhole hd']
    exact h c hc

/-- Admission can only grow the datum count. -/
theorem applyItem_data_mono {r s : Regime} {it : Item}
    (h : applyItem r it = some s) : r.data ≤ s.data := by
  cases it with
  | newDatum =>
    injection h with h
    subst h
    exact Nat.le_succ _
  | newForm a =>
    simp only [applyItem, Item.toEvent, stepE] at h
    split at h
    · injection h with h
      subst h
      exact Nat.le_refl _
    · exact nomatch h
  | newInst fm args =>
    simp only [applyItem, Item.toEvent, stepE] at h
    split at h
    · injection h with h
      subst h
      exact Nat.le_refl _
    · exact nomatch h
  | newRuleAll fm =>
    simp only [applyItem, Item.toEvent, stepE] at h
    split at h
    · injection h with h
      subst h
      exact Nat.le_refl _
    · exact nomatch h

/-- No item touches the requirement store: the `Item` grammar has no
imposition constructor.  This is the delta half of the round shape. -/
theorem applyItem_reqs {r s : Regime} {it : Item}
    (h : applyItem r it = some s) : s.reqs = r.reqs := by
  cases it with
  | newDatum =>
    injection h with h
    subst h
    rfl
  | newForm a =>
    simp only [applyItem, Item.toEvent, stepE] at h
    split at h
    · injection h with h
      subst h
      rfl
    · exact nomatch h
  | newInst fm args =>
    simp only [applyItem, Item.toEvent, stepE] at h
    split at h
    · injection h with h
      subst h
      rfl
    · exact nomatch h
  | newRuleAll fm =>
    simp only [applyItem, Item.toEvent, stepE] at h
    split at h
    · injection h with h
      subst h
      rfl
    · exact nomatch h

theorem applyDelta_nil (r : Regime) : applyDelta r [] = some r := rfl

theorem applyDelta_cons (r : Regime) (it : Item) (δ : List Item) :
    applyDelta r (it :: δ)
      = (applyItem r it).bind (fun s => applyDelta s δ) := rfl

theorem applyDelta_data_mono {δ : List Item} :
    ∀ {r s : Regime}, applyDelta r δ = some s → r.data ≤ s.data := by
  induction δ with
  | nil =>
    intro r s h
    injection h with h
    subst h
    exact Nat.le_refl _
  | cons it rest ih =>
    intro r s h
    rw [applyDelta_cons] at h
    cases happ : applyItem r it with
    | none => rw [happ] at h; exact nomatch h
    | some r1 =>
      rw [happ] at h
      exact Nat.le_trans (applyItem_data_mono happ) (ih h)

theorem applyDelta_reqs {δ : List Item} :
    ∀ {r s : Regime}, applyDelta r δ = some s → s.reqs = r.reqs := by
  induction δ with
  | nil =>
    intro r s h
    injection h with h
    subst h
    rfl
  | cons it rest ih =>
    intro r s h
    rw [applyDelta_cons] at h
    cases happ : applyItem r it with
    | none => rw [happ] at h; exact nomatch h
    | some r1 =>
      rw [happ] at h
      exact (ih h).trans (applyItem_reqs happ)

def formAritySum : List Item → Nat
  | [] => 0
  | .newForm a :: rest => a + formAritySum rest
  | .newDatum :: rest => formAritySum rest
  | .newInst _ _ :: rest => formAritySum rest
  | .newRuleAll _ :: rest => formAritySum rest

end Derivation

/-! ## Public theorem axiom census -/

/-! ## Public theorem axiom census -/

#print axioms Derivation.R2F_wf
#print axioms Derivation.R2L_wf
#print axioms Derivation.applyDelta_cons
#print axioms Derivation.applyDelta_data_mono
#print axioms Derivation.applyDelta_nil
#print axioms Derivation.applyDelta_preserves_wf
#print axioms Derivation.applyDelta_reqs
#print axioms Derivation.applyItem_data_mono
#print axioms Derivation.applyItem_preserves_wf
#print axioms Derivation.applyItem_reqs
#print axioms Derivation.collapsed_append_unmentioning
#print axioms Derivation.collapsed_of_no_insts
#print axioms Derivation.mem_plug_of_hole
#print axioms Derivation.replayE_preserves_wf
#print axioms Derivation.separable_not_collapsed
#print axioms Derivation.stepE_preserves_wf
