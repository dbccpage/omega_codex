import Aleph.«0.1.4.0.0.SeparationProgress»
import WitnessedDifference.GenesisConstruction

/-!
# Omega admission moves in the existing WDP history construction

The adapter reuses Regime4 and Item4 unchanged. Supply below is an explicit
presentation wrapper, not an Item4 constructor. Requirements are supplied at
the initialization boundary; no endogenous demand or Rust refinement is claimed.
WDP sources are byte-preserved and pinned in the slice source-custody record.
-/
set_option autoImplicit false

namespace OmegaCodex.AdmissionReplay

open OmegaCodex.MinimalSeparation
open WitnessedDifference.GenerativeHistoryCompression
open WitnessedDifference.GenesisConstruction

abbrev History := Path (transitionSignature applyItem4)

/-- WDP's head-first partial replay is exactly Omega's monadic left fold. -/
theorem replay_eq_applyDelta (events : List Item4) (initial : Regime4) :
    replay applyItem4 events initial = applyDelta4 initial events := by
  induction events generalizing initial with
  | nil => rfl
  | cons event events ih =>
      unfold applyDelta4
      simp only [replay, List.foldlM]
      cases h : applyItem4 initial event with
      | none => rfl
      | some next => exact ih next

theorem accepted_iff_history (events : List Item4) (initial final : Regime4) :
    applyDelta4 initial events = some final ↔
      ∃ path : History initial final, transitionEvents path = events := by
  constructor
  · intro h
    exact accepted_replay_has_typed_history applyItem4 events
      ((replay_eq_applyDelta events initial).trans h)
  · rintro ⟨path, hevents⟩
    rw [← replay_eq_applyDelta, ← hevents]
    exact replay_transitionEvents path

theorem history_endpoint {initial final : Regime4} (path : History initial final) :
    applyDelta4 initial (transitionEvents path) = some final := by
  rw [← replay_eq_applyDelta]
  exact replay_transitionEvents path

theorem refusal_iff_no_history (events : List Item4) (initial : Regime4) :
    applyDelta4 initial events = none ↔
      ¬ ∃ final, ∃ path : History initial final, transitionEvents path = events := by
  constructor
  · intro h ⟨final, path, hevents⟩
    have ha := (accepted_iff_history events initial final).mpr ⟨path, hevents⟩
    rw [h] at ha
    cases ha
  · intro h
    cases ha : applyDelta4 initial events with
    | none => rfl
    | some final => exact False.elim (h ⟨final, (accepted_iff_history events initial final).mp ha⟩)

def eventCost (price : Item4 → Nat) (events : List Item4) : Nat :=
  (events.map price).sum

def arityPrice : Item4 → Nat
  | .newForm arity => arity
  | _ => 0

theorem composed_events {a b c : Regime4} (p : History a b) (q : History b c) :
    transitionEvents (Path.comp p q) = transitionEvents p ++ transitionEvents q :=
  transitionEvents_comp p q

theorem composed_cost (price : Item4 → Nat) {a b c : Regime4}
    (p : History a b) (q : History b c) :
    eventCost price (transitionEvents (Path.comp p q)) =
      eventCost price (transitionEvents p) + eventCost price (transitionEvents q) := by
  simp [eventCost, transitionEvents_comp, List.sum_append]

/-- Preserve any chosen endpoint question, without selecting one for the source. -/
theorem endpoint_question {Answer : Type} (question : Regime4 → Answer)
    {initial final : Regime4} (path : History initial final) :
    (applyDelta4 initial (transitionEvents path)).map question = some (question final) := by
  rw [history_endpoint]
  rfl

theorem history_keeps_separation {initial final : Regime4} (path : History initial final)
    {x y : Nat} (hsep : separable4 final x y) :
    ∃ result, applyDelta4 initial (transitionEvents path) = some result ∧ separable4 result x y :=
  ⟨final, history_endpoint path, hsep⟩

/-- Bookkeeping extension: an opaque presentation or one unchanged Omega move. -/
inductive PresentedEvent where
  | supply (token : String)
  | move (item : Item4)
deriving Repr, DecidableEq

def presentedStep (state : Regime4) : PresentedEvent → Option Regime4
  | .supply _ => some state
  | .move item => applyItem4 state item

theorem move_step_commutes (state : Regime4) (item : Item4) :
    presentedStep state (.move item) = (applyItem4 state item).map id := by
  cases h : applyItem4 state item <;> simp [presentedStep, h]

theorem presented_moves_replay (events : List Item4) (initial : Regime4) :
    replay presentedStep (events.map PresentedEvent.move) initial = applyDelta4 initial events := by
  have h := replay_commutes applyItem4 presentedStep id PresentedEvent.move
    move_step_commutes events initial
  simpa [replay_eq_applyDelta] using h

theorem literal_prefix_replay (events : List Item4) (initial : Regime4) :
    replay presentedStep (.supply "<>" :: events.map PresentedEvent.move) initial =
      applyDelta4 initial events := by
  rw [literal_supply_replay presentedStep PresentedEvent.supply initial rfl]
  exact presented_moves_replay events initial

theorem rooted_accepted_history {events : List Item4} {initial final : Regime4}
    (h : applyDelta4 initial events = some final) :
    ∃ path : Path (transitionSignature presentedStep) initial final,
      transitionEvents path = .supply "<>" :: events.map PresentedEvent.move ∧
      replay presentedStep (transitionEvents path) initial = some final :=
  literal_root_construction presentedStep PresentedEvent.supply rfl _
    ((presented_moves_replay events initial).trans h)

theorem rooted_refusal (events : List Item4) (initial : Regime4) :
    replay presentedStep (.supply "<>" :: events.map PresentedEvent.move) initial = none ↔
      applyDelta4 initial events = none := by
  rw [literal_prefix_replay]

def emptyRegime : Regime4 := ⟨0, [], [], []⟩

theorem supply_empty : presentedStep emptyRegime (.supply "<>") = some emptyRegime := rfl

theorem datum_changes_empty : applyItem4 emptyRegime .newDatum = some ⟨1, [], [], []⟩ := rfl

inductive Reading where | L | F
deriving Repr, DecidableEq

def dataPrefix : Reading → List Item4
  | .L => [.newDatum, .newDatum]
  | .F => [.newDatum, .newDatum, .newDatum]

def dataState : Reading → Regime4
  | .L => ⟨2, [], [], []⟩
  | .F => ⟨3, [], [], []⟩

/-- A supplied requirement, explicitly outside Item4's transition alphabet. -/
def withRequirement (r : Regime4) (pair : Nat × Nat) : Regime4 :=
  { r with reqs := [pair] }

theorem data_prefix_replay (reading : Reading) :
    replay presentedStep (.supply "<>" :: (dataPrefix reading).map PresentedEvent.move)
      emptyRegime = some (dataState reading) := by
  cases reading <;> decide

theorem reading_initializations :
    withRequirement (dataState .L) (0, 1) = R2L4 ∧
    withRequirement (dataState .F) (1, 2) = R2F4 := by decide

def unaryResponse (target : Nat) : List Item4 := [.newForm 1, .newInst 0 [target]]

theorem unary_endpoints :
    applyDelta4 R2L4 (unaryResponse 0) = some U0_4 ∧
    applyDelta4 R2L4 (unaryResponse 1) = some U1_4 ∧
    applyDelta4 R2F4 (unaryResponse 1) = some U0F_4 ∧
    applyDelta4 R2F4 (unaryResponse 2) = some U2F_4 := by decide

theorem unary_separations :
    separable4 U0_4 0 1 ∧ separable4 U1_4 0 1 ∧
    separable4 U0F_4 1 2 ∧ separable4 U2F_4 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals apply (separable4_iff_collapsed4Bool_false _ _ _).mpr; decide

theorem unary_prices (target : Nat) :
    eventCost (fun _ => 1) (unaryResponse target) = 2 ∧
    eventCost arityPrice (unaryResponse target) = 1 := by simp [eventCost, unaryResponse, arityPrice]

theorem invalid_order_refuses : applyDelta4 R2L4 [.newInst 0 [0], .newForm 1] = none := by decide

theorem malformed_refuses :
    applyItem4 R2L4 (.newForm 0) = none ∧
    applyItem4 U0_4 (.newInst 0 []) = none ∧
    applyItem4 U0_4 (.newInst 0 [2]) = none := by decide

theorem same_endpoint_different_occurrences :
    applyDelta4 R2L4 (unaryResponse 0 ++ [.newInst 0 [0]]) =
      applyDelta4 R2L4 (unaryResponse 0) ∧
    eventCost (fun _ => 1) (unaryResponse 0 ++ [.newInst 0 [0]]) = 3 ∧
    eventCost (fun _ => 1) (unaryResponse 0) = 2 := by decide

/-- Same-state accepted duplicate and refusal are observably different outcomes. -/
theorem accepted_idle_not_refusal :
    applyItem4 U0_4 (.newInst 0 [0]) = some U0_4 ∧
    applyItem4 U0_4 (.newInst 0 [2]) = none := by decide

theorem fresh_response_has_history (r : Regime4) {target : Nat} (ht : target < r.data) :
    ∃ path : History r (stepFreshUnary4 r target), transitionEvents path = freshUnaryDelta4 r target :=
  (accepted_iff_history _ _ _).mp (applyDelta4_freshUnaryDelta4 r ht)

/-!
## 2. Four-Pool Multi-Ledger World Transition Semantics under Positive Event Cost

We formalize the represented world (`RepWorld`, `RepEvent`, `step_represented_world`)
and the four-pool multi-ledger Witnessed-Difference world (`MultiLedgerWDPWorld`,
`GateCosts`, `proj_multi_ledger_to_represented_world`, `step_multi_ledger_wdp_world`)
for the positive-cost replay bridge (`OWE-12` / `DER-12` / `DER-28`).
-/

abbrev View := List Nat
abbrev Req := Nat × Nat

structure RepWorld where
  data : List Nat
  views : List View
  reqs : List Req
  refusals : List Req
  budget : Nat
  augLicensed : Bool
  notes : List Nat
  deriving DecidableEq, Repr

def sepB (c : View) (i j : Nat) : Bool :=
  (decide (i ∈ c)) != (decide (j ∈ c))

def satB (w : RepWorld) (r : Req) : Bool :=
  w.views.any (fun c => sepB c r.1 r.2)

def violB (w : RepWorld) (r : Req) : Bool :=
  (decide (r ∈ w.reqs)) && !satB w r

def markApplyViews (views : List View) (v : View) (p : Nat) : List View :=
  views.map (fun c => if c = v then p :: c else c)

def markApply (w : RepWorld) (v : View) (p : Nat) : RepWorld :=
  { w with views := markApplyViews w.views v p }

def preservesB (w w' : RepWorld) : Bool :=
  w.reqs.all (fun r => !satB w r || satB w' r)

def dischargesSomeB (w w' : RepWorld) : Bool :=
  w.reqs.any (fun r => violB w r && satB w' r)

def markOkB (w : RepWorld) (v : View) (p : Nat) : Bool :=
  (decide (v ∈ w.views)) && (decide (p < w.data.length))
    && !(decide (p ∈ v))
    && dischargesSomeB w (markApply w v p)
    && preservesB w (markApply w v p)

def augApplyViews (views : List View) (c : View) : List View :=
  views ++ [c]

def augApply (w : RepWorld) (c : View) : RepWorld :=
  { w with views := augApplyViews w.views c }

def increaseB (w : RepWorld) (c : View) : Bool :=
  (List.range w.data.length).any fun i =>
    (List.range w.data.length).any fun j =>
      (i != j) && sepB c i j && !satB w (i, j)

def augOkB (w : RepWorld) (c : View) : Bool :=
  c.all (fun p => decide (p < w.data.length))
    && !(decide (c ∈ w.views))
    && increaseB w c

def responseMenu (w : RepWorld) : List (View × Nat) :=
  w.views.flatMap fun v =>
    (List.range w.data.length).map fun p => (v, p)

def repairsB (w : RepWorld) (m : View × Nat) (r : Req) : Bool :=
  markOkB w m.1 m.2 && satB (markApply w m.1 m.2) r

def obstructedB (w : RepWorld) (r : Req) : Bool :=
  violB w r && (responseMenu w).all (fun m => !repairsB w m r)

def reqOkB (w : RepWorld) (i j : Nat) : Bool :=
  (i != j) && (decide (i < w.data.length))
    && (decide (j < w.data.length)) && !(decide ((i, j) ∈ w.reqs))

inductive RepEvent where
  | admitTok (t : Nat)
  | require (i j : Nat)
  | mark (v : View) (p : Nat)
  | addView (c : View)
  | refuse (i j : Nat)
  | note (n : Nat)
  | setBudget (b : Nat)
  | setAugLicense (b : Bool)
  deriving DecidableEq, Repr

def step_represented_world (w : RepWorld) (e : RepEvent) : RepWorld :=
  match e with
  | .admitTok t =>
      if t ∈ w.data then w else { w with data := w.data ++ [t] }
  | .require i j =>
      if reqOkB w i j then { w with reqs := w.reqs ++ [(i, j)] } else w
  | .mark v p =>
      if markOkB w v p && decide (0 < w.budget) then
        { markApply w v p with budget := w.budget - 1 }
      else w
  | .addView c =>
      if augOkB w c && w.augLicensed && decide (0 < w.budget) then
        { augApply w c with budget := w.budget - 1 }
      else w
  | .refuse i j =>
      if obstructedB w (i, j) && !(decide ((i, j) ∈ w.refusals)) then
        { w with refusals := w.refusals ++ [(i, j)] }
      else w
  | .note n => { w with notes := w.notes ++ [n] }
  | .setBudget b => { w with budget := b }
  | .setAugLicense b => { w with augLicensed := b }

def replay_represented_world (evs : List RepEvent) (w : RepWorld) : RepWorld :=
  evs.foldl step_represented_world w

structure GateCosts where
  cSup : Nat
  cAdm : Nat
  cRet : Nat
  cEv : Nat
  deriving DecidableEq, Repr

structure MultiLedgerWDPWorld where
  sup : List Nat
  adm : List Nat
  views : List View
  ret : List Req
  refusals : List Req
  ledgerSup : Nat
  ledgerAdm : Nat
  ledgerRet : Nat
  ledgerEv : Nat
  augLicensed : Bool
  notes : List Nat
  receipts : Nat
  deriving DecidableEq, Repr

def proj_multi_ledger_to_represented_world (w : MultiLedgerWDPWorld) (cEv : Nat) : RepWorld :=
  { data := w.adm
    views := w.views
    reqs := w.ret
    refusals := w.refusals
    budget := if 0 < cEv then w.ledgerEv / cEv else w.ledgerEv
    augLicensed := w.augLicensed
    notes := w.notes }

def step_multi_ledger_wdp_world (costs : GateCosts) (w : MultiLedgerWDPWorld) (e : RepEvent) :
    MultiLedgerWDPWorld :=
  let repW := proj_multi_ledger_to_represented_world w costs.cEv
  match e with
  | .admitTok t =>
      let admCost := if t ∈ w.adm then 0 else costs.cAdm
      if decide (costs.cSup ≤ w.ledgerSup) && decide (admCost ≤ w.ledgerAdm) then
        let newSup := w.sup ++ [t]
        let newAdm := if t ∈ w.adm then w.adm else w.adm ++ [t]
        { w with
          sup := newSup
          adm := newAdm
          ledgerSup := w.ledgerSup - costs.cSup
          ledgerAdm := w.ledgerAdm - admCost }
      else w
  | .require i j =>
      if decide (costs.cRet ≤ w.ledgerRet) && reqOkB repW i j then
        { w with
          ret := w.ret ++ [(i, j)]
          ledgerRet := w.ledgerRet - costs.cRet }
      else w
  | .mark v p =>
      if markOkB repW v p && decide (costs.cEv ≤ w.ledgerEv) then
        { w with
          views := markApplyViews w.views v p
          ledgerEv := w.ledgerEv - costs.cEv
          receipts := w.receipts + 1 }
      else w
  | .addView c =>
      if augOkB repW c && w.augLicensed && decide (costs.cEv ≤ w.ledgerEv) then
        { w with
          views := augApplyViews w.views c
          ledgerEv := w.ledgerEv - costs.cEv
          receipts := w.receipts + 1 }
      else w
  | .refuse i j =>
      if obstructedB repW (i, j) && !(decide ((i, j) ∈ w.refusals)) then
        { w with refusals := w.refusals ++ [(i, j)] }
      else w
  | .note n =>
      { w with notes := w.notes ++ [n] }
  | .setBudget b =>
      { w with ledgerEv := costs.cEv * b }
  | .setAugLicense b =>
      { w with augLicensed := b }

def replay_multi_ledger_wdp_world
    (costs : GateCosts) (evs : List RepEvent) (w : MultiLedgerWDPWorld) : MultiLedgerWDPWorld :=
  evs.foldl (step_multi_ledger_wdp_world costs) w

private theorem mul_div_cancel_pos (cEv b : Nat) (hc : 0 < cEv) :
    (cEv * b) / cEv = b :=
  Nat.mul_div_right b hc

private theorem le_mul_iff_pos_right (cEv b : Nat) (hc : 0 < cEv) :
    cEv ≤ cEv * b ↔ 0 < b := by
  cases b with
  | zero =>
    simp only [Nat.mul_zero, Nat.lt_irrefl, iff_false]
    intro hle
    exact Nat.not_lt.mpr hle hc
  | succ k =>
    simp only [Nat.zero_lt_succ, iff_true]
    rw [Nat.mul_succ]
    exact Nat.le_add_left cEv (cEv * k)

private theorem mul_pred_eq_mul_sub (cEv b : Nat) :
    cEv * (b - 1) = cEv * b - cEv := by
  cases b with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, Nat.mul_succ, Nat.add_sub_cancel]

private theorem mul_sub_div_pos (cEv b : Nat) (hc : 0 < cEv) :
    (cEv * b - cEv) / cEv = b - 1 := by
  rw [← mul_pred_eq_mul_sub cEv b]
  exact Nat.mul_div_right (b - 1) hc

private theorem decide_le_mul_eq_decide_pos (cEv b : Nat) (hc : 0 < cEv) :
    decide (cEv ≤ cEv * b) = decide (0 < b) := by
  cases b with
  | zero =>
    rw [Nat.mul_zero]
    have hnot : ¬ (cEv ≤ 0) := Nat.not_le.mpr hc
    simp [hnot]
  | succ k =>
    have hle : cEv ≤ cEv * (k + 1) := by
      rw [Nat.mul_succ]
      exact Nat.le_add_left cEv (cEv * k)
    simp [hle]

/-- Constructive arithmetic identities governing scaled event-ledger quotient projection
under `0 < cEv`. -/
theorem multi_ledger_scaled_budget_arithmetic (cEv b : Nat) (hc : 0 < cEv) :
    (cEv * b) / cEv = b ∧
    (cEv ≤ cEv * b ↔ 0 < b) ∧
    cEv * (b - 1) = cEv * b - cEv ∧
    (cEv * b - cEv) / cEv = b - 1 :=
  ⟨mul_div_cancel_pos cEv b hc,
   le_mul_iff_pos_right cEv b hc,
   mul_pred_eq_mul_sub cEv b,
   mul_sub_div_pos cEv b hc⟩

/-- When `ledgerSup` and `ledgerAdm` fund an `.admitTok t` step, the multi-ledger
transition commutes with `proj_multi_ledger_to_represented_world` and leaves `ledgerEv`
invariant. -/
theorem step_multi_ledger_wdp_world_admit_commutes_of_funded
    (costs : GateCosts) (w : MultiLedgerWDPWorld) (t : Nat)
    (hSup : costs.cSup ≤ w.ledgerSup)
    (hAdm : (if t ∈ w.adm then 0 else costs.cAdm) ≤ w.ledgerAdm) :
    proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.admitTok t)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.admitTok t) ∧
    (step_multi_ledger_wdp_world costs w (.admitTok t)).ledgerEv = w.ledgerEv := by
  unfold step_multi_ledger_wdp_world step_represented_world proj_multi_ledger_to_represented_world
  have h1 : decide (costs.cSup ≤ w.ledgerSup) = true := decide_eq_true hSup
  have h2 : decide ((if t ∈ w.adm then 0 else costs.cAdm) ≤ w.ledgerAdm) = true := decide_eq_true hAdm
  simp only [h1, h2]
  by_cases hmem : t ∈ w.adm <;> simp [hmem]

/-- When `ledgerRet` funds a `.require i j` step, the multi-ledger transition commutes
with `proj_multi_ledger_to_represented_world` and leaves `ledgerEv` invariant. -/
theorem step_multi_ledger_wdp_world_require_commutes_of_funded
    (costs : GateCosts) (w : MultiLedgerWDPWorld) (i j : Nat)
    (hRet : costs.cRet ≤ w.ledgerRet) :
    proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.require i j)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.require i j) ∧
    (step_multi_ledger_wdp_world costs w (.require i j)).ledgerEv = w.ledgerEv := by
  unfold step_multi_ledger_wdp_world step_represented_world
  have h1 : decide (costs.cRet ≤ w.ledgerRet) = true := decide_eq_true hRet
  dsimp only []
  rw [h1, Bool.true_and]
  cases hreq : reqOkB (proj_multi_ledger_to_represented_world w costs.cEv) i j
  · simp [proj_multi_ledger_to_represented_world]
  · simp [proj_multi_ledger_to_represented_world]

/-- Under `0 < costs.cEv` and the scaled event-ledger invariant `w.ledgerEv = costs.cEv * b`,
every non-auxiliary event (`.mark`, `.addView`, `.refuse`, `.note`, `.setBudget`, `.setAugLicense`)
commutes unconditionally with `proj_multi_ledger_to_represented_world` and preserves the scaled
event-ledger invariant. -/
theorem step_multi_ledger_wdp_world_non_aux_events_commute
    (costs : GateCosts) (w : MultiLedgerWDPWorld) (b : Nat)
    (hc : 0 < costs.cEv) (hEv : w.ledgerEv = costs.cEv * b)
    (v : View) (p i j n newB : Nat) (c : View) (lic : Bool) :
    (proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.mark v p)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.mark v p) ∧
      (step_multi_ledger_wdp_world costs w (.mark v p)).ledgerEv =
        costs.cEv * (proj_multi_ledger_to_represented_world
          (step_multi_ledger_wdp_world costs w (.mark v p)) costs.cEv).budget) ∧
    (proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.addView c)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.addView c) ∧
      (step_multi_ledger_wdp_world costs w (.addView c)).ledgerEv =
        costs.cEv * (proj_multi_ledger_to_represented_world
          (step_multi_ledger_wdp_world costs w (.addView c)) costs.cEv).budget) ∧
    (proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.refuse i j)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.refuse i j)) ∧
    (proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.note n)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.note n)) ∧
    (proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.setBudget newB)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.setBudget newB) ∧
      (step_multi_ledger_wdp_world costs w (.setBudget newB)).ledgerEv =
        costs.cEv * newB) ∧
    (proj_multi_ledger_to_represented_world
        (step_multi_ledger_wdp_world costs w (.setAugLicense lic)) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.setAugLicense lic)) := by
  have hdiv : w.ledgerEv / costs.cEv = b := by
    rw [hEv]
    exact mul_div_cancel_pos costs.cEv b hc
  have hbud : (proj_multi_ledger_to_represented_world w costs.cEv).budget = b := by
    simp [proj_multi_ledger_to_represented_world, hc, hdiv]
  have hdec : decide (costs.cEv ≤ w.ledgerEv) = decide (0 < b) := by
    rw [hEv]
    exact decide_le_mul_eq_decide_pos costs.cEv b hc
  have hsub_mul : w.ledgerEv - costs.cEv = costs.cEv * (b - 1) := by
    rw [hEv, ← mul_pred_eq_mul_sub costs.cEv b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- .mark v p
    unfold step_multi_ledger_wdp_world step_represented_world
    dsimp only []
    rw [hdec, hbud]
    cases hcond : (markOkB (proj_multi_ledger_to_represented_world w costs.cEv) v p && decide (0 < b))
    · simp [hbud, hEv]
    · simp [proj_multi_ledger_to_represented_world, markApply, hc, hsub_mul]
  · -- .addView c
    unfold step_multi_ledger_wdp_world step_represented_world
    dsimp only []
    have hlic : (proj_multi_ledger_to_represented_world w costs.cEv).augLicensed = w.augLicensed := rfl
    rw [hdec, hbud, hlic]
    cases hcond : (augOkB (proj_multi_ledger_to_represented_world w costs.cEv) c && w.augLicensed && decide (0 < b))
    · simp [hbud, hEv]
    · simp [proj_multi_ledger_to_represented_world, augApply, hc, hsub_mul]
  · -- .refuse i j
    unfold step_multi_ledger_wdp_world step_represented_world
    dsimp only []
    have href : (proj_multi_ledger_to_represented_world w costs.cEv).refusals = w.refusals := rfl
    rw [href]
    cases hcond : (obstructedB (proj_multi_ledger_to_represented_world w costs.cEv) (i, j) && !(decide ((i, j) ∈ w.refusals)))
    · simp only [if_false, Bool.false_eq_true]
    · simp only [if_true]
      simp [proj_multi_ledger_to_represented_world]
  · -- .note n
    rfl
  · -- .setBudget newB
    have hnew : (costs.cEv * newB) / costs.cEv = newB := mul_div_cancel_pos costs.cEv newB hc
    simp [step_multi_ledger_wdp_world, step_represented_world,
      proj_multi_ledger_to_represented_world, hc, hnew]
  · -- .setAugLicense lic
    rfl

/-- Concrete verification on the interleaved trace `tau = [admitTok 0, admitTok 1, addView [0], admitTok 0]`
under `b0 = 0` and positive costs `⟨1, 1, 1, 2⟩`: the multi-ledger replay blocks the un-budgeted
`addView [0]` while funding all three `admitTok` occurrences (`sup.length = 3`, `adm = [0, 1]`,
`views = []`), commuting with `replay_represented_world`. -/
theorem multi_ledger_resolves_interleaved_embezzlement_trace :
    let tau : List RepEvent := [.admitTok 0, .admitTok 1, .addView [0], .admitTok 0]
    let costs : GateCosts := ⟨1, 1, 1, 2⟩
    let w0 : MultiLedgerWDPWorld := ⟨[], [], [], [], [], 3, 2, 0, 0, true, [], 0⟩
    let rep0 : RepWorld := ⟨[], [], [], [], 0, true, []⟩
    let wf := replay_multi_ledger_wdp_world costs tau w0
    proj_multi_ledger_to_represented_world wf costs.cEv = replay_represented_world tau rep0 ∧
    wf.views = [] ∧
    wf.sup = [0, 1, 0] ∧
    wf.adm = [0, 1] ∧
    wf.ledgerSup = 0 ∧
    wf.ledgerAdm = 0 ∧
    wf.ledgerEv = 0 := by decide

/-- Concrete verification that independent auxiliary pools (`ledgerSup`, `ledgerAdm`, `ledgerRet`)
prevent intra-auxiliary cross-subsidization: with `costs = ⟨2, 3, 4, 7⟩` and initial pools
`ledgerSup = 6, ledgerAdm = 9, ledgerRet = 0, ledgerEv = 0`, an un-budgeted `.require 0 1`
is blocked at `ledgerRet = 0` without draining `ledgerAdm`, so the subsequent `.admitTok 2`
succeeds. -/
theorem multi_ledger_prevents_intra_auxiliary_cross_subsidization :
    let tau : List RepEvent := [.admitTok 0, .admitTok 1, .require 0 1, .admitTok 2]
    let costs : GateCosts := ⟨2, 3, 4, 7⟩
    let w0 : MultiLedgerWDPWorld := ⟨[], [], [], [], [], 6, 9, 0, 0, true, [], 0⟩
    let wf := replay_multi_ledger_wdp_world costs tau w0
    wf.adm = [0, 1, 2] ∧
    wf.ret = [] ∧
    wf.ledgerSup = 0 ∧
    wf.ledgerAdm = 0 ∧
    wf.ledgerRet = 0 := by decide

/-- Concrete verification of the two residual boundary conditions:
(1) when `cEv = 0`, `costs.cEv ≤ w.ledgerEv` degenerates to `0 ≤ 0` so `.addView [0]` is
accepted even at `b0 = 0`;
(2) when `ledgerAdm` is under-allocated (`ledgerAdm = 1 < 2` for two distinct admissions at
`cAdm = 1`), the second distinct admission `.admitTok 1` is blocked while `.admitTok 1` succeeds
in `replay_represented_world`. -/
theorem multi_ledger_residual_boundaries_cEv_zero_and_underfunded :
    let tau1 : List RepEvent := [.admitTok 0, .admitTok 1, .require 0 1, .addView [0]]
    let w_deg := replay_multi_ledger_wdp_world ⟨1, 1, 1, 0⟩ tau1
      ⟨[], [], [], [], [], 2, 2, 1, 0, true, [], 0⟩
    let rep_deg := replay_represented_world tau1 ⟨[], [], [], [], 0, true, []⟩
    let tau2 : List RepEvent := [.admitTok 0, .admitTok 1]
    let w_starved := replay_multi_ledger_wdp_world ⟨1, 1, 1, 2⟩ tau2
      ⟨[], [], [], [], [], 2, 1, 0, 0, true, [], 0⟩
    let rep_starved := replay_represented_world tau2 ⟨[], [], [], [], 0, true, []⟩
    (w_deg.views = [[0]] ∧ rep_deg.views = []) ∧
    (w_starved.adm = [0] ∧ rep_starved.data = [0, 1]) := by decide

/-!
## 3. Multi-Locus View Refinement and Auxiliary Pool Replenishment Protocols for `OWE-12`

We formalize:
1. The multi-locus view separation-increase and co-membership boundaries (`multi_locus_co_membership_collapses_pair`,
   `sepB_multi_locus_false_of_all_singletons_false`, `sepB_multi_locus_implies_exists_singleton_sepB`,
   `increaseB_false_of_constituent_singletons_present`, `multi_locus_mark_refinement_protocol_and_obstruction`).
2. The auxiliary pool replenishment protocol (`replenish_aux_pools`, `replenish_shortfall_for_event`,
   `step_replenished_multi_ledger_wdp_world`, `replay_replenished_multi_ledger_wdp_world`) and its
   arbitrary-trace commutation (`proj_replenish_aux_pools_invariant`,
   `step_replenished_multi_ledger_commutes_all_events`, `replay_replenished_multi_ledger_commutes`)
   contrasted with unreplenished auxiliary pool monotonicity and exhaustion (`unreplenished_aux_pools_monotone_and_exhaustion_boundary`).
-/

/-- Co-membership of two tokens `i ∈ c` and `j ∈ c` in a single multi-locus view `c`
collapses the pair `(i, j)` under `sepB` (`sepB c i j = false`). -/
theorem multi_locus_co_membership_collapses_pair
    (c : View) (i j : Nat) (hi : i ∈ c) (hj : j ∈ c) :
    sepB c i j = false := by
  unfold sepB
  rw [decide_eq_true hi, decide_eq_true hj]
  rfl

private theorem mem_decide_eq_of_all_singleton_sepB_false
    (c : View) (i j : Nat)
    (hall : ∀ p ∈ c, sepB [p] i j = false) :
    decide (i ∈ c) = decide (j ∈ c) := by
  induction c with
  | nil => rfl
  | cons p ps ih =>
    have hp : sepB [p] i j = false := hall p (List.Mem.head ps)
    have htail : ∀ q ∈ ps, sepB [q] i j = false :=
      fun q hq => hall q (List.Mem.tail p hq)
    by_cases hip : i = p <;> by_cases hjp : j = p
    · subst hip; subst hjp; rfl
    · exfalso
      simp [sepB, hip, hjp] at hp
    · exfalso
      simp [sepB, hip, hjp] at hp
    · have ih_eq := ih htail
      simp [hip, hjp, ih_eq]

/-- If every constituent singleton view `[p]` (`p ∈ c`) fails to separate `(i, j)`,
then the multi-locus view `c` also fails to separate `(i, j)`. -/
theorem sepB_multi_locus_false_of_all_singletons_false
    (c : View) (i j : Nat)
    (hall : ∀ p ∈ c, sepB [p] i j = false) :
    sepB c i j = false := by
  unfold sepB
  rw [mem_decide_eq_of_all_singleton_sepB_false c i j hall]
  exact bne_self_eq_false (decide (j ∈ c))

private theorem sepB_cons_of_ne (p : Nat) (ps : View) (i j : Nat)
    (hip : i ≠ p) (hjp : j ≠ p) :
    sepB (p :: ps) i j = sepB ps i j := by
  unfold sepB
  have h1 : decide (i ∈ p :: ps) = decide (i ∈ ps) := by simp [hip]
  have h2 : decide (j ∈ p :: ps) = decide (j ∈ ps) := by simp [hjp]
  rw [h1, h2]

/-- Constructive witness extraction: whenever a multi-locus view `c` separates `(i, j)`,
there exists a constituent locus `p ∈ c` whose singleton view `[p]` separates `(i, j)`. -/
theorem sepB_multi_locus_implies_exists_singleton_sepB
    (c : View) (i j : Nat) (hsep : sepB c i j = true) :
    ∃ p ∈ c, sepB [p] i j = true := by
  induction c with
  | nil =>
    simp [sepB] at hsep
  | cons p ps ih =>
    cases hp : sepB [p] i j
    · by_cases hip : i = p <;> by_cases hjp : j = p
      · subst hip; subst hjp
        simp [sepB] at hsep
      · exfalso
        simp [sepB, hip, hjp] at hp
      · exfalso
        simp [sepB, hip, hjp] at hp
      · rw [sepB_cons_of_ne p ps i j hip hjp] at hsep
        rcases ih hsep with ⟨q, hq, hqsep⟩
        exact ⟨q, List.Mem.tail p hq, hqsep⟩
    · exact ⟨p, List.Mem.head ps, hp⟩

/-- When all constituent singleton views `[p]` (`p ∈ c`) are already present in `w.views`,
every pair `(i, j)` separated by `c` is already satisfied in `w` (`satB w (i, j) = true`),
so `increaseB w c = false` and `augOkB w c = false` hold for every carrier size. -/
theorem increaseB_false_of_constituent_singletons_present
    (w : RepWorld) (c : View)
    (hsub : ∀ p ∈ c, ([p] : View) ∈ w.views) :
    increaseB w c = false ∧ augOkB w c = false := by
  have hno_pair : ∀ i j : Nat, ((i != j) && sepB c i j && !satB w (i, j)) = false := by
    intro i j
    cases hsep : sepB c i j
    · simp
    · rcases sepB_multi_locus_implies_exists_singleton_sepB c i j hsep with ⟨p, hp, hp_sep⟩
      have hmem : ([p] : View) ∈ w.views := hsub p hp
      have hsat : satB w (i, j) = true := by
        unfold satB
        exact List.any_eq_true.mpr ⟨[p], hmem, hp_sep⟩
      simp [hsat]
  have hinner : ∀ i : Nat,
      ((List.range w.data.length).any fun j => (i != j) && sepB c i j && !satB w (i, j)) = false := by
    intro i
    apply List.any_eq_false.mpr
    intro j _
    rw [hno_pair i j]
    decide
  have hinc : increaseB w c = false := by
    unfold increaseB
    apply List.any_eq_false.mpr
    intro i _
    rw [hinner i]
    decide
  refine ⟨hinc, ?_⟩
  unfold augOkB
  rw [hinc, Bool.and_false]

/-- Explicit multi-locus view refinement protocol via `.mark` and its internal-pair
requirement obstruction:
(1) When `(0, 1) ∉ reqs` (`reqs = [(0, 2), (1, 2)]`), refining `[0]` into `[1, 0]` via
    `.mark [0] 1` succeeds and commutes between `MultiLedgerWDPWorld` and `RepWorld`,
    discharging `(0, 2)` and `(1, 2)` while keeping `(0, 1)` collapsed (`sepB [1, 0] 0 1 = false`).
(2) When `(0, 1) ∈ reqs` (`reqs = [(0, 1), (0, 2), (1, 2)]`), `.mark [0] 1` is blocked
    (`obstructedB = true` at `(1, 2)`) because `[1, 0]` collapses `(0, 1)`, whereas
    `.addView [1]` yields `views = [[0], [1]]`, after which `.addView [0, 1]` is rejected
    by `increaseB = false`. -/
theorem multi_locus_mark_refinement_protocol_and_obstruction :
    let costs : GateCosts := ⟨1, 1, 1, 2⟩
    let trace_refine : List RepEvent :=
      [.admitTok 0, .admitTok 1, .admitTok 2, .require 0 2, .require 1 2, .addView [0], .mark [0] 1]
    let w0_refine : MultiLedgerWDPWorld := ⟨[], [], [], [], [], 3, 3, 2, 4, true, [], 0⟩
    let rep0_refine : RepWorld := ⟨[], [], [], [], 2, true, []⟩
    let wf_refine := replay_multi_ledger_wdp_world costs trace_refine w0_refine
    let trace_obstruct : List RepEvent :=
      [.admitTok 0, .admitTok 1, .admitTok 2, .require 0 1, .require 0 2, .require 1 2,
       .addView [0], .mark [0] 1, .refuse 1 2, .addView [1], .addView [0, 1]]
    let w0_obstruct : MultiLedgerWDPWorld := ⟨[], [], [], [], [], 3, 3, 3, 6, true, [], 0⟩
    let rep0_obstruct : RepWorld := ⟨[], [], [], [], 3, true, []⟩
    let wf_obstruct := replay_multi_ledger_wdp_world costs trace_obstruct w0_obstruct
    (proj_multi_ledger_to_represented_world wf_refine costs.cEv =
      replay_represented_world trace_refine rep0_refine ∧
      wf_refine.views = [[1, 0]] ∧
      sepB [1, 0] 0 2 = true ∧
      sepB [1, 0] 1 2 = true ∧
      sepB [1, 0] 0 1 = false) ∧
    (proj_multi_ledger_to_represented_world wf_obstruct costs.cEv =
      replay_represented_world trace_obstruct rep0_obstruct ∧
      wf_obstruct.refusals = [(1, 2)] ∧
      wf_obstruct.views = [[0], [1]] ∧
      wf_obstruct.ledgerEv = 2) := by decide

/-- Explicit auxiliary pool replenishment operator adding `(dSup, dAdm, dRet)` to the three
auxiliary ledgers without altering carrier data, views, requirements, or `ledgerEv`. -/
def replenish_aux_pools
    (dSup dAdm dRet : Nat) (w : MultiLedgerWDPWorld) : MultiLedgerWDPWorld :=
  { w with
    ledgerSup := w.ledgerSup + dSup
    ledgerAdm := w.ledgerAdm + dAdm
    ledgerRet := w.ledgerRet + dRet }

/-- Pre-step shortfall replenishment protocol: credits the exact auxiliary shortfall needed
for `.admitTok t` or `.require i j` prior to gate evaluation, leaving non-auxiliary events
unchanged. -/
def replenish_shortfall_for_event
    (costs : GateCosts) (w : MultiLedgerWDPWorld) (e : RepEvent) : MultiLedgerWDPWorld :=
  match e with
  | .admitTok t =>
      let admCost := if t ∈ w.adm then 0 else costs.cAdm
      replenish_aux_pools (costs.cSup - w.ledgerSup) (admCost - w.ledgerAdm) 0 w
  | .require _ _ =>
      replenish_aux_pools 0 0 (costs.cRet - w.ledgerRet) w
  | _ => w

/-- Single-step transition under the synchronized auxiliary pool replenishment protocol. -/
def step_replenished_multi_ledger_wdp_world
    (costs : GateCosts) (w : MultiLedgerWDPWorld) (e : RepEvent) : MultiLedgerWDPWorld :=
  step_multi_ledger_wdp_world costs (replenish_shortfall_for_event costs w e) e

/-- Multi-step trace replay under the synchronized auxiliary pool replenishment protocol. -/
def replay_replenished_multi_ledger_wdp_world
    (costs : GateCosts) (evs : List RepEvent) (w : MultiLedgerWDPWorld) : MultiLedgerWDPWorld :=
  evs.foldl (step_replenished_multi_ledger_wdp_world costs) w

/-- Auxiliary pool replenishment projects to the identity on `RepWorld` and preserves `ledgerEv`. -/
theorem proj_replenish_aux_pools_invariant
    (dSup dAdm dRet cEv : Nat) (w : MultiLedgerWDPWorld) :
    proj_multi_ledger_to_represented_world (replenish_aux_pools dSup dAdm dRet w) cEv =
      proj_multi_ledger_to_represented_world w cEv ∧
    (replenish_aux_pools dSup dAdm dRet w).ledgerEv = w.ledgerEv ∧
    ∀ costs e,
      proj_multi_ledger_to_represented_world (replenish_shortfall_for_event costs w e) cEv =
        proj_multi_ledger_to_represented_world w cEv ∧
      (replenish_shortfall_for_event costs w e).ledgerEv = w.ledgerEv := by
  refine ⟨rfl, rfl, ?_⟩
  intro costs e
  cases e <;> exact ⟨rfl, rfl⟩

private theorem step_admitTok_budget (rw : RepWorld) (t : Nat) :
    (step_represented_world rw (.admitTok t)).budget = rw.budget := by
  dsimp only [step_represented_world]
  split <;> rfl

private theorem step_require_budget (rw : RepWorld) (i j : Nat) :
    (step_represented_world rw (.require i j)).budget = rw.budget := by
  dsimp only [step_represented_world]
  split <;> rfl

private theorem step_refuse_budget (rw : RepWorld) (i j : Nat) :
    (step_represented_world rw (.refuse i j)).budget = rw.budget := by
  dsimp only [step_represented_world]
  split <;> rfl

/-- Under `0 < costs.cEv` and `w.ledgerEv = costs.cEv * b`, `step_replenished_multi_ledger_wdp_world`
commutes with `step_represented_world` across all 8 `RepEvent` constructors from any initial
auxiliary pool state (`ledgerSup`, `ledgerAdm`, `ledgerRet`), while preserving the scaled
event-ledger invariant. -/
theorem step_replenished_multi_ledger_commutes_all_events
    (costs : GateCosts) (w : MultiLedgerWDPWorld) (b : Nat)
    (hc : 0 < costs.cEv) (hEv : w.ledgerEv = costs.cEv * b) (e : RepEvent) :
    proj_multi_ledger_to_represented_world
        (step_replenished_multi_ledger_wdp_world costs w e) costs.cEv =
      step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) e ∧
    (step_replenished_multi_ledger_wdp_world costs w e).ledgerEv =
      costs.cEv * (proj_multi_ledger_to_represented_world
        (step_replenished_multi_ledger_wdp_world costs w e) costs.cEv).budget := by
  have hbud : (proj_multi_ledger_to_represented_world w costs.cEv).budget = b := by
    have hdiv : w.ledgerEv / costs.cEv = b := by
      rw [hEv]
      exact mul_div_cancel_pos costs.cEv b hc
    simp [proj_multi_ledger_to_represented_world, hc, hdiv]
  cases e with
  | admitTok t =>
    unfold step_replenished_multi_ledger_wdp_world
    let w' := replenish_shortfall_for_event costs w (.admitTok t)
    have hSup : costs.cSup ≤ w'.ledgerSup := by
      change costs.cSup ≤ w.ledgerSup + (costs.cSup - w.ledgerSup)
      omega
    have hAdm : (if t ∈ w'.adm then 0 else costs.cAdm) ≤ w'.ledgerAdm := by
      change (if t ∈ w.adm then 0 else costs.cAdm) ≤
        w.ledgerAdm + ((if t ∈ w.adm then 0 else costs.cAdm) - w.ledgerAdm)
      omega
    have hcomm := step_multi_ledger_wdp_world_admit_commutes_of_funded costs w' t hSup hAdm
    have hproj_w' : proj_multi_ledger_to_represented_world w' costs.cEv =
        proj_multi_ledger_to_represented_world w costs.cEv := rfl
    have hEv_w' : w'.ledgerEv = w.ledgerEv := rfl
    refine ⟨?_, ?_⟩
    · rw [hcomm.1, hproj_w']
    · rw [hcomm.2, hEv_w', hcomm.1, hproj_w', step_admitTok_budget, hbud, hEv]
  | require i j =>
    unfold step_replenished_multi_ledger_wdp_world
    let w' := replenish_shortfall_for_event costs w (.require i j)
    have hRet : costs.cRet ≤ w'.ledgerRet := by
      change costs.cRet ≤ w.ledgerRet + (costs.cRet - w.ledgerRet)
      omega
    have hcomm := step_multi_ledger_wdp_world_require_commutes_of_funded costs w' i j hRet
    have hproj_w' : proj_multi_ledger_to_represented_world w' costs.cEv =
        proj_multi_ledger_to_represented_world w costs.cEv := rfl
    have hEv_w' : w'.ledgerEv = w.ledgerEv := rfl
    refine ⟨?_, ?_⟩
    · rw [hcomm.1, hproj_w']
    · rw [hcomm.2, hEv_w', hcomm.1, hproj_w', step_require_budget, hbud, hEv]
  | mark v p =>
    exact (step_multi_ledger_wdp_world_non_aux_events_commute costs w b hc hEv v p 0 0 0 0 [] true).1
  | addView c =>
    exact (step_multi_ledger_wdp_world_non_aux_events_commute costs w b hc hEv [] 0 0 0 0 0 c true).2.1
  | refuse i j =>
    have hnon := (step_multi_ledger_wdp_world_non_aux_events_commute costs w b hc hEv [] 0 i j 0 0 [] true).2.2.1
    refine ⟨hnon, ?_⟩
    unfold step_replenished_multi_ledger_wdp_world replenish_shortfall_for_event
    rw [hnon, step_refuse_budget, hbud]
    have hEv_ref : (step_multi_ledger_wdp_world costs w (.refuse i j)).ledgerEv = w.ledgerEv := by
      unfold step_multi_ledger_wdp_world
      dsimp only []
      split <;> rfl
    rw [hEv_ref, hEv]
  | note n =>
    have hnon := (step_multi_ledger_wdp_world_non_aux_events_commute costs w b hc hEv [] 0 0 0 n 0 [] true).2.2.2.1
    refine ⟨hnon, ?_⟩
    unfold step_replenished_multi_ledger_wdp_world replenish_shortfall_for_event
    rw [hnon]
    change w.ledgerEv = costs.cEv * (proj_multi_ledger_to_represented_world w costs.cEv).budget
    rw [hbud, hEv]
  | setBudget newB =>
    have hnon := (step_multi_ledger_wdp_world_non_aux_events_commute costs w b hc hEv [] 0 0 0 0 newB [] true).2.2.2.2.1
    refine ⟨hnon.1, ?_⟩
    unfold step_replenished_multi_ledger_wdp_world replenish_shortfall_for_event
    rw [hnon.1, hnon.2]
    rfl
  | setAugLicense lic =>
    have hnon := (step_multi_ledger_wdp_world_non_aux_events_commute costs w b hc hEv [] 0 0 0 0 0 [] lic).2.2.2.2.2
    refine ⟨hnon, ?_⟩
    unfold step_replenished_multi_ledger_wdp_world replenish_shortfall_for_event
    rw [hnon]
    change w.ledgerEv = costs.cEv * (proj_multi_ledger_to_represented_world w costs.cEv).budget
    rw [hbud, hEv]

/-- Multi-step arbitrary-trace commutation under the synchronized auxiliary pool replenishment
protocol: for every `evs : List RepEvent` of arbitrary length and every `costs : GateCosts`
with `0 < costs.cEv`, `replay_replenished_multi_ledger_wdp_world` commutes with
`replay_represented_world`. -/
theorem replay_replenished_multi_ledger_commutes
    (costs : GateCosts) (evs : List RepEvent) (w : MultiLedgerWDPWorld) (b : Nat)
    (hc : 0 < costs.cEv) (hEv : w.ledgerEv = costs.cEv * b) :
    proj_multi_ledger_to_represented_world
        (replay_replenished_multi_ledger_wdp_world costs evs w) costs.cEv =
      replay_represented_world evs
        (proj_multi_ledger_to_represented_world w costs.cEv) := by
  induction evs generalizing w b with
  | nil => rfl
  | cons e rest ih =>
    simp only [replay_replenished_multi_ledger_wdp_world, replay_represented_world, List.foldl_cons]
    have hstep := step_replenished_multi_ledger_commutes_all_events costs w b hc hEv e
    let w1 := step_replenished_multi_ledger_wdp_world costs w e
    let b1 := (proj_multi_ledger_to_represented_world w1 costs.cEv).budget
    have hrec := ih w1 b1 hstep.2
    change proj_multi_ledger_to_represented_world
        (replay_replenished_multi_ledger_wdp_world costs rest w1) costs.cEv =
      replay_represented_world rest
        (step_represented_world (proj_multi_ledger_to_represented_world w costs.cEv) e)
    rw [← hstep.1]
    exact hrec

/-- Without the auxiliary replenishment operator `replenish_aux_pools`, all three auxiliary pools
(`ledgerSup`, `ledgerAdm`, `ledgerRet`) are monotonically non-increasing across every `RepEvent`
(including `.setBudget`), and any novel `.admitTok t` (`t ∉ w.adm`) attempted when
`w.ledgerSup < costs.cSup` is refused by `step_multi_ledger_wdp_world` while accepted by
`step_represented_world`. -/
theorem unreplenished_aux_pools_monotone_and_exhaustion_boundary
    (costs : GateCosts) (w : MultiLedgerWDPWorld) (e : RepEvent) (t : Nat)
    (hstarve : w.ledgerSup < costs.cSup) (hnov : t ∉ w.adm) :
    ((step_multi_ledger_wdp_world costs w e).ledgerSup ≤ w.ledgerSup ∧
     (step_multi_ledger_wdp_world costs w e).ledgerAdm ≤ w.ledgerAdm ∧
     (step_multi_ledger_wdp_world costs w e).ledgerRet ≤ w.ledgerRet) ∧
    (step_multi_ledger_wdp_world costs w (.admitTok t) = w ∧
     (step_represented_world
        (proj_multi_ledger_to_represented_world w costs.cEv) (.admitTok t)).data =
      w.adm ++ [t]) := by
  refine ⟨?_, ?_⟩
  · cases e with
    | admitTok tok =>
      dsimp only [step_multi_ledger_wdp_world]
      by_cases hcond : (decide (costs.cSup ≤ w.ledgerSup) &&
        decide ((if tok ∈ w.adm then 0 else costs.cAdm) ≤ w.ledgerAdm)) = true
      · rw [if_pos hcond]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.le_refl _⟩
      · rw [if_neg hcond]
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | require i j =>
      dsimp only [step_multi_ledger_wdp_world]
      split
      · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.sub_le _ _⟩
      · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | mark v p =>
      unfold step_multi_ledger_wdp_world
      dsimp only []
      split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | addView c =>
      unfold step_multi_ledger_wdp_world
      dsimp only []
      split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | refuse i j =>
      unfold step_multi_ledger_wdp_world
      dsimp only []
      split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | note n =>
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | setBudget newB =>
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | setAugLicense lic =>
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · have hnot : ¬ (costs.cSup ≤ w.ledgerSup) := Nat.not_le.mpr hstarve
    have hdec : decide (costs.cSup ≤ w.ledgerSup) = false := decide_eq_false hnot
    refine ⟨?_, ?_⟩
    · unfold step_multi_ledger_wdp_world
      simp [hdec]
    · unfold step_represented_world proj_multi_ledger_to_represented_world
      simp [hnov]

end OmegaCodex.AdmissionReplay
