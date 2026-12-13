import Aleph.«0.2.1.2.0.FeatureReports»
import Std.Data.HashSet.Basic

/-!
# Priced feature selection on a finite report

The evaluator announces the two endpoints of every initial obstruction, once in
increasing case order. Policies receive this table, the original report and the
admitted instrument readings and prices. Execution retains the original report
and reads only selected instruments. The public task has no field for need
values or label queries. Adequacy here concerns the image of the report.

Boundary (Kimi triage K101-B): no theorem in this file connects `search`
to `replay`, and none proves `exhaustive`/`witnessed` complete, `greedy`
partially correct, or the `SearchWork` counters an accounting of work done.
`Verdict.repaired` certifies only that the listed selections pass `check`
and have equal cost to each other; it does not prove that cost minimal over
all masks, nor that the tie list is complete. `checked_image_adequate`
takes `t.announced = announce t.base need` as an external hypothesis;
`validPublic` cannot establish it, since need values are absent by design.
-/

namespace Aleph.PricedFeatures

abbrev Pair (n : Nat) := Fin n × Fin n

structure Access (n m : Nat) where
  base : Fin n → Nat
  bit : Fin m → Fin n → Bool
  price : Fin m → Nat
  budget : Nat
  announced : List (Pair n)

/-- The one label-bearing input boundary. The resulting endpoint list is public. -/
def announce {n q : Nat} (base : Fin n → Nat) (need : Fin n → Fin q) : List (Pair n) :=
  (List.finRange n).flatMap fun x =>
    ((List.finRange n).filter fun y => decide (x < y ∧ Aleph.Obstruction.O base need x y)).map (x, ·)

theorem mem_announce {n q} {base : Fin n → Nat} {need : Fin n → Fin q} (a b : Fin n) :
    (a, b) ∈ announce base need ↔ a < b ∧ Aleph.Obstruction.O base need a b := by
  simp [announce, List.mem_flatMap, List.mem_finRange]

/-- Reading the selected identifiers in order before attaching the public base. -/
def execute (t : Access n m) (ids : List (Fin m)) (x : Fin n) : Nat × List Bool :=
  (t.base x, Aleph.readout (ids.map t.bit) x)

def cost (t : Access n m) (ids : List (Fin m)) : Nat := (ids.map t.price).sum

def check (t : Access n m) (ids : List (Fin m)) : Bool :=
  decide ids.Nodup && decide (cost t ids ≤ t.budget) &&
    t.announced.all fun e => execute t ids e.1 != execute t ids e.2

theorem check_iff (t : Access n m) (ids : List (Fin m)) :
    check t ids = true ↔ ids.Nodup ∧ cost t ids ≤ t.budget ∧
      ∀ e ∈ t.announced, execute t ids e.1 ≠ execute t ids e.2 := by
  simp [check, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem execute_preserves (t : Access n m) (ids : List (Fin m)) (x : Fin n) :
    (execute t ids x).1 = t.base x := rfl

theorem checked_image_adequate {t : Access n m} {need : Fin n → Fin q} {ids : List (Fin m)}
    (access : t.announced = announce t.base need) (accepted : check t ids = true)
    {a b : Fin n} (same : execute t ids a = execute t ids b) : need a = need b := by
  apply Decidable.byContradiction
  intro different
  have baseSame : t.base a = t.base b := congrArg Prod.fst same
  have split := ((check_iff t ids).mp accepted).2.2
  rcases Nat.lt_trichotomy a.val b.val with smaller | equal | larger
  · have present := (mem_announce (base := t.base) (need := need) a b).mpr ⟨smaller, baseSame, different⟩
    exact split (a, b) (access ▸ present) same
  · exact different (congrArg need (Fin.ext equal))
  · have present := (mem_announce (base := t.base) (need := need) b a).mpr ⟨larger, baseSame.symm, Ne.symm different⟩
    exact split (b, a) (access ▸ present) same.symm

/-- An admitted but incapable pool leaves a genuine obstruction under every plan. -/
theorem pool_refusal {t : Access n m} {need : Fin n → Fin q} {a b : Fin n}
    (obstruction : Aleph.Obstruction.O t.base need a b)
    (incapable : ∀ i, t.bit i a = t.bit i b) (ids : List (Fin m)) :
    Aleph.Obstruction.O (execute t ids) need a b := by
  refine ⟨Prod.ext obstruction.1 (Aleph.readout_eq_of_agree ?_), obstruction.2⟩
  intro f mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact incapable i

/-- Empty image adequacy can coexist with the impossibility of a total decoder. -/
theorem empty_image_without_total_decoder :
    (¬ ∃ a b, Aleph.Obstruction.O Aleph.Obstruction.emptyReport Aleph.Obstruction.emptyAnswer a b) ∧
    ¬ Aleph.Obstruction.Factors Aleph.Obstruction.emptyReport Aleph.Obstruction.emptyAnswer :=
  ⟨Aleph.Obstruction.empty_source_no_pair, Aleph.Obstruction.empty_source_no_factors⟩


/-- In the executable empty case, the output type still contains `(0, [])`. -/
theorem empty_feature_image_without_total_decoder (t : Access 0 m) (ids : List (Fin m))
    (need : Fin 0 → Fin 0) :
    (∀ a b, execute t ids a = execute t ids b → need a = need b) ∧
      ¬ Aleph.Obstruction.Factors (execute t ids) need :=
  ⟨fun a => Fin.elim0 a, fun ⟨decode, _⟩ => Fin.elim0 (decode (0, []))⟩

/-- A subset names its columns in original table order. -/
def identifiers (m mask : Nat) : List (Fin m) :=
  (List.finRange m).filter fun i => mask.testBit i.val

def masks (m : Nat) : List Nat := List.range (2 ^ m)

def noAffordableCover (t : Access n m) : Bool :=
  (masks m).all fun mask => !check t (identifiers m mask)

theorem noAffordableCover_iff (t : Access n m) :
    noAffordableCover t = true ↔ ∀ mask < 2 ^ m, check t (identifiers m mask) = false := by
  simp [noAffordableCover, masks, List.all_eq_true]

private def blockedPair (t : Access n m) : Option (Pair n) :=
  t.announced.find? fun e => (List.finRange m).all fun i => t.bit i e.1 == t.bit i e.2

private theorem blockedPair_sound (t : Access n m) (e : Pair n) (h : blockedPair t = some e) :
    e ∈ t.announced ∧ ∀ i, t.bit i e.1 = t.bit i e.2 := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have allAgree := List.find?_some (p := fun p : Pair n =>
    (List.finRange m).all fun i => t.bit i p.1 == t.bit i p.2) h
  simpa [List.all_eq_true, List.mem_finRange] using allAgree

inductive Policy where
  | greedy | exhaustive | witnessed
  deriving DecidableEq, Repr

/-- Masks cache public separation tests. Instrument values are read just once per endpoint. -/
private structure Columns (m : Nat) where
  indices : List (Fin m)
  rowIndices : List Nat
  split : Fin m → Nat
  price : Fin m → Nat
  budget : Nat

private def prepare (t : Access n m) : Columns m :=
  let table := (Array.ofFn fun i : Fin m => t.announced.zipIdx.foldl (fun bits (e,j) =>
    if t.bit i e.1 != t.bit i e.2 then bits ||| (1 <<< j) else bits) 0)
  { indices := List.finRange m, rowIndices := List.range t.announced.length,
    split := fun i => table[i.val]!, price := t.price, budget := t.budget }

private def summary (c : Columns m) (mask : Nat) : Nat × Nat :=
  c.indices.foldl (fun (price,bits) i =>
    if mask.testBit i.val then (price + c.price i, bits ||| c.split i) else (price,bits)) (0,0)

structure SearchWork where
  subsetEvaluations : Nat := 0
  distinctSubsets : Std.HashSet Nat := ∅
  peakPending : Nat := 0
  instrumentReads : Nat := 0

private def SearchWork.visit (w : SearchWork) (mask : Nat) : SearchWork :=
  { w with subsetEvaluations := w.subsetEvaluations + 1, distinctSubsets := w.distinctSubsets.insert mask }

private structure Best where
  price : Option Nat := none
  winners : List Nat := []

private def Best.record (b : Best) (mask price : Nat) : Best :=
  match b.price with
  | none => ⟨some price, [mask]⟩
  | some k => if price < k then ⟨some price,[mask]⟩
              else if price = k then ⟨b.price,mask :: b.winners⟩ else b

private def exhaustive (c : Columns m) (start : SearchWork) : Best × SearchWork := Id.run do
  let mut best : Best := {}
  let mut work := { start with peakPending := 1 }
  for mask in [:2 ^ m] do
    work := work.visit mask
    let (price, bits) := summary c mask
    if price ≤ c.budget && c.rowIndices.all bits.testBit then best := best.record mask price
  return (best,work)

/-- Select the announced unsatisfied pair with fewest affordable, unused separators. -/
private def branches (c : Columns m) (mask price : Nat) (uncovered : List Nat) : List (Fin m) :=
  let options (row : Nat) := c.indices.filter fun i =>
    !mask.testBit i.val && (c.split i).testBit row && price + c.price i ≤ c.budget
  match uncovered with
  | [] => []
  | first :: rest => rest.foldl (fun best row =>
      let choices := options row
      if choices.length < best.length then choices else best) (options first)

private def witnessed (c : Columns m) (start : SearchWork) : Best × SearchWork := Id.run do
  let mut best : Best := {}
  let mut work := { start with peakPending := 1 }
  let mut enqueued : Std.HashSet Nat := (∅ : Std.HashSet Nat).insert 0
  let mut stack := [0]
  for _ in [:2 ^ m] do
    let mask :: rest := stack | break
    stack := rest
    work := work.visit mask
    let (price,bits) := summary c mask
    if best.price.any (fun limit => price > limit) then continue
    let uncovered := c.rowIndices.filter fun row => !bits.testBit row
    if uncovered.isEmpty then
      best := best.record mask price
    else
      for i in (branches c mask price uncovered).reverse do
        let next := mask ||| (1 <<< i.val)
        if !enqueued.contains next then
          enqueued := enqueued.insert next
          stack := next :: stack
      work := { work with peakPending := max work.peakPending stack.length }
  return (best,work)

private structure Gain where
  mask : Nat
  gain : Nat
  price : Nat

private def greedy (c : Columns m) (start : SearchWork) : Best × SearchWork := Id.run do
  let mut mask := 0
  let mut work := { start with peakPending := 1 }
  for _ in [:m+1] do
    work := work.visit mask
    let (price,bits) := summary c mask
    let missing := c.rowIndices.filter fun row => !bits.testBit row
    if missing.isEmpty then return (⟨some price,[mask]⟩,work)
    let mut winner : Option Gain := none
    for i in c.indices do
      if mask.testBit i.val then continue
      let next := mask ||| (1 <<< i.val)
      work := work.visit next
      let priceOf := c.price i
      if price + priceOf > c.budget then continue
      let gain := missing.countP (fun row => (c.split i).testBit row)
      if gain > 0 && winner.all (fun prior => gain * prior.price > prior.gain * priceOf) then
        winner := some ⟨next, gain, priceOf⟩
    let some step := winner | break
    mask := step.mask
  return ({},work)

inductive Proposal (n : Nat) where
  | adequate
  | covers (masks : List Nat)
  | incapable (pair : Pair n)
  | boundedFailure
  | invalid (reason : String)
  | unsupported (reason : String)
  deriving Repr

private def validPublic (t : Access n m) : Bool :=
  (List.finRange m).all (fun i => t.price i > 0) && t.announced.Nodup &&
    t.announced.all (fun (a,b) => a < b && t.base a == t.base b)

/-- Run on the public task. All three policies share the same sensor reads and capacity limits. -/
def search (t : Access n m) (policy : Policy) : Proposal n × SearchWork := Id.run do
  if n > 12 || m > 8 then return (.unsupported "capacity limit", {})
  unless validPublic t do
    return (.invalid "invalid price or announced pair", {})
  if t.announced.isEmpty then return (.adequate, {})
  let c := prepare t
  let work : SearchWork := { instrumentReads := 2 * m * t.announced.length }
  if let some row := c.rowIndices.find? (fun j => c.indices.all fun i => !(c.split i).testBit j) then
    if let some e := t.announced[row]? then return (.incapable e, work)
  let (best,work) := match policy with
    | .greedy => greedy c work
    | .exhaustive => exhaustive c work
    | .witnessed => witnessed c work
  if best.winners.isEmpty then
    return (if policy == .greedy then .unsupported "greedy reached a budget dead end" else .boundedFailure, work)
  return (.covers (best.winners.mergeSort), work)

structure Certificate (t : Access n m) where
  selected : List (Fin m)
  accepted : check t selected = true

inductive Verdict (t : Access n m) where
  | alreadyAdequate (cert : Certificate t)
  | repaired (cert : Certificate t) (ties : List (Certificate t))
  | poolRefused (e : Pair n) (evidence : e ∈ t.announced ∧ ∀ i, t.bit i e.1 = t.bit i e.2)
  | budgetRefused (evidence : ∀ mask < 2 ^ m, check t (identifiers m mask) = false)
  | unsupported (reason : String)
  | invalid (reason : String)

private def certificate? (t : Access n m) (mask : Nat) : Option (Certificate t) :=
  if h : check t (identifiers m mask) = true then some ⟨identifiers m mask,h⟩ else none

private def replayWithin (t : Access n m) : Proposal n → Verdict t
  | .unsupported reason => .unsupported reason
  | .invalid reason => .invalid reason
  | .adequate => if h : check t [] = true then .alreadyAdequate ⟨[],h⟩ else .invalid "unresolved initial report"
  | .incapable e => if h : blockedPair t = some e then .poolRefused e (blockedPair_sound t e h)
                    else .invalid "incorrect pool refusal"
  | .boundedFailure => if (blockedPair t).isSome then .invalid "a pool refusal requires its witness"
                       else if h : noAffordableCover t = true then .budgetRefused ((noAffordableCover_iff t).mp h)
                       else .invalid "an affordable plan exists"
  | .covers plans => Id.run do
    if t.announced.isEmpty then return .invalid "no obstruction to repair"
    if plans.isEmpty || !(decide plans.Nodup) || !plans.all (fun mask => mask > 0 && mask < 2 ^ m) then
      return .invalid "missing or out-of-range selection"
    let some (first :: others) := plans.mapM (certificate? t) | return .invalid "plan fails replay"
    if !others.all (fun another => cost t another.selected == cost t first.selected) then
      return .invalid "tied selections differ in cost"
    return .repaired first (first :: others)


/-- Independently replay a proposal against the same typed instruments, budget and endpoints. -/
def replay (t : Access n m) (proposal : Proposal n) : Verdict t :=
  if n > 12 || m > 8 then .unsupported "capacity limit"
  else if validPublic t then replayWithin t proposal
  else .invalid "invalid price or announced pair"

namespace FourCases

/-- Initial report and demand in the `tied-feasible` fixture. -/
def base (x : Fin 4) : Nat := x.val / 2

def need (x : Fin 4) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

def bit (i : Fin 5) (x : Fin 4) : Bool :=
  match i.val with
  | 0 => false
  | 1 => x.val == 1
  | 2 => x.val == 1 || x.val == 2
  | 3 => !(x.val == 1 || x.val == 2)
  | _ => x.val == 3

def task : Access 4 5 := {
  base := base, bit := bit, price := fun i => if i.val == 2 || i.val == 3 then 2 else 1,
  budget := 2, announced := announce base need }

theorem original_obstruction : Aleph.Obstruction.O base need 0 1 := by decide

theorem three_tied_repairs : check task [2] = true ∧ check task [3] = true ∧ check task [1,4] = true ∧
    cost task [2] = 2 ∧ cost task [3] = 2 ∧ cost task [1,4] = 2 ∧
    noAffordableCover { task with budget := 1 } = true := by decide

theorem repaired_report : execute task [2] 0 = (0,[false]) ∧ execute task [2] 1 = (0,[true]) ∧
    (∀ x, (execute task [2] x).1 = base x) ∧
    (∀ a b, execute task [2] a = execute task [2] b → need a = need b) :=
  ⟨by decide, by decide, fun _ => rfl, fun _ _ h => checked_image_adequate rfl three_tied_repairs.1 h⟩

theorem noop_constant_and_partial_are_rejected :
    check task [] = false ∧ check task [0] = false ∧ check task [1] = false := by decide

/-- Changing the need removes its obligations. The empty plan still fails on the original. -/
theorem withdrawn_demand :
    check { task with announced := announce base (fun _ => (0 : Fin 2)) } [] = true ∧
    check task [] = false := by decide

/-- Restricting to cases 0,1,2 omits the original pair (2,3). -/
def restricted : Access 3 5 := {
  base := fun x => task.base x.castSucc, bit := fun i x => task.bit i x.castSucc,
  price := task.price, budget := task.budget,
  announced := announce (fun x : Fin 3 => base x.castSucc) (fun x => need x.castSucc) }

theorem omitted_case_can_hide_a_witness : check restricted [1] = true ∧ check task [1] = false := by decide

/-- Collapsing all cases cannot recover the previous base, even on a constant demand. -/
theorem constant_collapse_loses_base : ¬ ∃ recover : Unit → Nat, ∀ x, recover () = base x := by
  rintro ⟨recover, h⟩
  exact (by decide : base 0 ≠ base 2) ((h 0).symm.trans (h 2))

end FourCases

end Aleph.PricedFeatures
