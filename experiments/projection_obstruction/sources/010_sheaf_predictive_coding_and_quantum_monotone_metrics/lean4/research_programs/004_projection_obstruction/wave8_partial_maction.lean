/-
  W8.1 / OBS-PROG D5 — Partial / relational MAction **wireframe + OI deepen**.

  Status: WIREFRAME / PARTIAL (2026-07-31). Not Wave-8 exit. Not OBS-PROG close.
  Deepen: orderIndependence = failsWithCounterexample on concurrent partial-edit toy.

  Freezes the survival-matrix *shape* and a minimal partial-act signature.
  Slot orderIndependence is adjudicated (valuable negative); other slots remain OPEN.

  Packet: research/proof_packets/w8_1_partial_maction_20260731/
  AuthorityEffect: None. Mathlib-free. Sorry-free.
-/
import «004_pcc_context_core»

universe u v

namespace Wave8Partial

open PCC

/-! ## Partial action (wireframe signature) -/

/-- Partial left action: a context may refuse to apply (`none`).
Monoid laws on `C` are **not** required here — D5 asks which WGOC laws
survive when action is partial/relational; full monoid may fail. -/
structure PartialAct (C : Type u) (X : Type v) where
  one : C
  mul : C → C → C
  act : C → X → Option X
  /-- Unit context always applies and is identity on states that accept it. -/
  act_one : ∀ x, act one x = some x

/-- Relational (multi-valued) action: each context is a binary relation on `X`. -/
structure RelAct (C : Type u) (X : Type v) where
  one : C
  mul : C → C → C
  /-- `rel c x y` means context `c` may take `x` to `y`. -/
  rel : C → X → X → Prop
  rel_one : ∀ x, rel one x x

/-! ## OBS D5 survival matrix -/

/-- Four load-bearing WGOC / core results that D5 must adjudicate. -/
inductive SurvivalSlot where
  | coreMeets
  | orderIndependence
  | bareDifferenceNogo
  | foldStrictBudget
deriving DecidableEq, Repr

/-- Verdict: survive, fail with counterexample, or still open wireframe. -/
inductive SurvivalVerdict where
  | survives
  | failsWithCounterexample
  | openWireframe
deriving DecidableEq, Repr

/-- Historical wireframe snapshot: every slot open before adjudication. -/
def survivalMatrixWireframe : SurvivalSlot → SurvivalVerdict
  | .coreMeets => .openWireframe
  | .orderIndependence => .openWireframe
  | .bareDifferenceNogo => .openWireframe
  | .foldStrictBudget => .openWireframe

theorem survival_matrix_wireframe_all_open :
    (∀ s : SurvivalSlot, survivalMatrixWireframe s = .openWireframe) := by
  intro s
  cases s <;> rfl

/-- **Current survival matrix.** `orderIndependence` killed by concurrent
partial-edit counterexample; remaining slots stay `openWireframe`.
Not Wave-8 exit — three slots still open. -/
def survivalMatrix : SurvivalSlot → SurvivalVerdict
  | .coreMeets => .openWireframe
  | .orderIndependence => .failsWithCounterexample
  | .bareDifferenceNogo => .openWireframe
  | .foldStrictBudget => .openWireframe

theorem survival_matrix_order_independence_fails :
    survivalMatrix .orderIndependence = .failsWithCounterexample := rfl

theorem survival_matrix_residual_slots_open :
    survivalMatrix .coreMeets = .openWireframe ∧
    survivalMatrix .bareDifferenceNogo = .openWireframe ∧
    survivalMatrix .foldStrictBudget = .openWireframe :=
  ⟨rfl, rfl, rfl⟩

/-! ## Toy concurrent-edit (partial act carrier) -/

/-- Versioned state: a single natural number as a stand-in for repo tip. -/
abbrev VerState := Nat

/-- Edit tokens: identity or a "write" that requires a base version. -/
inductive Edit where
  | id
  | write (expectedBase : Nat)
deriving DecidableEq, Repr

/-- Partial act on versions: `write b` applies only when tip equals `b`,
then advances tip by one; otherwise refuses. Concurrent agents with stale
bases get `none` — the partiality D5 names. -/
def editAct : Edit → VerState → Option VerState
  | .id, x => some x
  | .write b, x => if x = b then some (x + 1) else none

def editMul : Edit → Edit → Edit
  | .id, e => e
  | e, .id => e
  | .write b, .write _ => .write b  -- coarse compose wireframe (not associative claim)

def toyPartialAct : PartialAct Edit VerState where
  one := .id
  mul := editMul
  act := editAct
  act_one := by
    intro x
    rfl

/-- Witness: write at stale base refuses. -/
theorem write_stale_refuses (tip base : Nat) (h : tip ≠ base) :
    editAct (.write base) tip = none := by
  simp [editAct, h]

/-- Witness: write at current tip advances. -/
theorem write_fresh_advances (tip : Nat) :
    editAct (.write tip) tip = some (tip + 1) := by
  simp [editAct]

/-- Two writes at the same base: first succeeds, second on moved tip fails. -/
theorem concurrent_write_second_refuses (tip : Nat) :
    (editAct (.write tip) tip = some (tip + 1)) ∧
    (editAct (.write tip) (tip + 1) = none) := by
  constructor
  · exact write_fresh_advances tip
  · exact write_stale_refuses (tip + 1) tip (Nat.succ_ne_self tip)

/-! ## Order independence (definition + counterexample) -/

/-- Sequential composition of two partial edits via `Option.bind`.
`actSeq a b x` = apply `a` at `x`, then `b` at the result (if any). -/
def actSeq (a b : Edit) (x : VerState) : Option VerState :=
  (editAct a x).bind (fun y => editAct b y)

/-- Order-independence at a state: both sequentializations **fully succeed**
and yield the **same** result. -/
def OrderIndependentAt (a b : Edit) (x : VerState) : Prop :=
  ∃ y, actSeq a b x = some y ∧ actSeq b a x = some y

/-- Survival claim for order independence under partial acts:
if both acts individually apply at `x`, then they are order-independent at `x`
(both sequentializations fully succeed and agree). -/
def orderIndependenceLaw : Prop :=
  ∀ (a b : Edit) (x : VerState),
    (editAct a x).isSome = true →
    (editAct b x).isSome = true →
    OrderIndependentAt a b x

/-- Concrete concurrent toy: tip = 0, both agents write expecting base 0. -/
def write_a : Edit := .write 0
def write_b : Edit := .write 0
def tip0 : VerState := 0

/-- First write at tip 0 advances to 1. -/
theorem write_a_at_tip0_advances :
    editAct write_a tip0 = some 1 := by
  simp [write_a, tip0, editAct]

/-- Both concurrent writes individually apply at tip 0. -/
theorem concurrent_writes_individually_apply_at_tip0 :
    (editAct write_a tip0).isSome = true ∧
    (editAct write_b tip0).isSome = true := by
  constructor <;> simp [write_a, write_b, tip0, editAct]

/-- Sequentialization write_a then write_b at tip 0: first advances to 1,
second expects base 0 on tip 1 → refuses. Same for write_b then write_a
(symmetric concurrent tokens). -/
theorem concurrent_write_seq_ab_refuses :
    actSeq write_a write_b tip0 = none := by
  simp [actSeq, write_a, write_b, tip0, editAct]

theorem concurrent_write_seq_ba_refuses :
    actSeq write_b write_a tip0 = none := by
  simp [actSeq, write_a, write_b, tip0, editAct]

/-- Neither sequentialization fully succeeds, so the pair is not
order-independent at tip 0 — even though each act applies alone. -/
theorem concurrent_writes_not_order_independent_at_tip0 :
    ¬ OrderIndependentAt write_a write_b tip0 := by
  intro h
  rcases h with ⟨y, hab, _⟩
  have hNone : actSeq write_a write_b tip0 = none := concurrent_write_seq_ab_refuses
  rw [hNone] at hab
  nomatch hab

/-- **Valuable negative (OBS D5 / W8.1):** order-independence law fails on the
concurrent partial-edit toy (tip=0, both writes expect base 0).

Individual applicability does not lift to successful reorderable sequentialization:
first write advances tip; second on original base refuses in both orders. -/
theorem order_independence_fails_on_concurrent_write_toy :
    ¬ orderIndependenceLaw := by
  intro hLaw
  have hApply :
      (editAct write_a tip0).isSome = true ∧
      (editAct write_b tip0).isSome = true :=
    concurrent_writes_individually_apply_at_tip0
  have hOI : OrderIndependentAt write_a write_b tip0 :=
    hLaw write_a write_b tip0 hApply.1 hApply.2
  exact concurrent_writes_not_order_independent_at_tip0 hOI

/-- Package: OI slot fails with counterexample; residual slots open; toy facts. -/
theorem w81_order_independence_counterexample_package :
    survivalMatrix .orderIndependence = .failsWithCounterexample ∧
    ¬ orderIndependenceLaw ∧
    editAct write_a tip0 = some 1 ∧
    actSeq write_a write_b tip0 = none ∧
    survivalMatrix .coreMeets = .openWireframe ∧
    survivalMatrix .bareDifferenceNogo = .openWireframe ∧
    survivalMatrix .foldStrictBudget = .openWireframe :=
  ⟨ survival_matrix_order_independence_fails
  , order_independence_fails_on_concurrent_write_toy
  , write_a_at_tip0_advances
  , concurrent_write_seq_ab_refuses
  , survival_matrix_residual_slots_open.1
  , survival_matrix_residual_slots_open.2.1
  , survival_matrix_residual_slots_open.2.2
  ⟩

/-- Full monoid action laws on this toy are **not** claimed. -/
def w81_does_not_claim_full_monoid_laws : True := True.intro

/-- Wave-8 exit is **not** claimed from this partial adjudication. -/
def w81_does_not_claim_wave8_exit : True := True.intro

/-- One failed slot does not close D5 / open W8.2. -/
def w81_does_not_claim_d5_close : True := True.intro

end Wave8Partial
