import Aleph.«0.1.3.0.0.ExtensionMinimum»
import Aleph.«0.1.4.0.0.SeparationProgress»
import Aleph.«0.2.1.2.0.FeatureReports»

/-!
# Two executed repair schedules

The first schedule splits a three-datum regime twice, preserves the earlier
distinctions, and reaches the fixed carrier's capacity. The second prices
acquisitions on pairs of bits. The two single-channel instruments each cost
two. The instrument wired to both channels costs three. Each acquired
instrument remains installed for subsequent demands. The first demand asks
for the left bit, and the next retains the left bit and asks for the right.
-/

namespace Aleph.PricedRuns

open OmegaCodex.MinimalSeparation SeparationProgress

def initialRegime : Regime4 := ⟨3, [], [], [(0, 1)]⟩

def stages : List (List Item4) := [freshUnaryDelta4 initialRegime 0, freshUnaryDelta4 R3_round1 1]

theorem two_fresh_stages : Run initialRegime stages R3_round2_fresh := by
  have first : Run initialRegime [freshUnaryDelta4 initialRegime 0] R3_round1 := by
    apply fresh_stage initialRegime (other := 1) _ (by decide) (by decide) _ (by decide)
    · simp [initialRegime]
    · exact (collapsed4_iff_collapsed4Bool _ _ _).2 (by decide)
  have second : Run R3_round1 [freshUnaryDelta4 R3_round1 1] R3_round2_fresh := by
    apply fresh_stage R3_round1 (other := 2) _ (by decide) (by decide)
      n3_unary_splits_two_pairs.2.2.2 (by decide)
    intro p hp
    have eq := List.mem_singleton.mp hp
    subst p
    decide
  exact first.append second

theorem fresh_schedule_discharge :
    stages.foldlM applyDelta4 initialRegime = some R3_round2_fresh ∧
    separable4 R3_round1 0 1 ∧ separable4 R3_round2_fresh 0 1 ∧ separable4 R3_round2_fresh 1 2 ∧
    regimeClassCount4 initialRegime = 1 ∧ regimeClassCount4 R3_round1 = 2 ∧
    regimeClassCount4 R3_round2_fresh = 3 :=
  ⟨two_fresh_stages.replay, n3_unary_splits_two_pairs.2.1,
    rt09_fresh_form_strictly_refines_all_pairs.2.1, rt09_fresh_form_strictly_refines_all_pairs.2.2.2,
    by decide, by decide, by decide⟩

namespace Acquisition

open ExtensionMinimum Obstruction

abbrev Case := Bool × Bool

inductive Instrument where
  | left | right | both
  deriving DecidableEq, Repr

def Instrument.channels : Instrument → List (Case → Bool)
  | .left => [Prod.fst]
  | .right => [Prod.snd]
  | .both => [Prod.fst, Prod.snd]

def Instrument.charge : Instrument → Nat
  | .left | .right => 2
  | .both => 3

abbrev State := List Instrument

def report (installed : State) (x : Case) : List Bool :=
  readout (installed.flatMap Instrument.channels) x

def price : List Instrument → Nat
  | [] => 0
  | i :: is => i.charge + price is

def acquire (old additions : State) : State := additions ++ old

private theorem readout_append (xs ys : List (Case → Bool)) (x : Case) :
    readout (xs ++ ys) x = readout xs x ++ readout ys x := by
  induction xs with
  | nil => rfl
  | cons f xs ih => simp [readout, ih]

theorem acquire_preserves (old additions : State) : Factors (report (acquire old additions)) (report old) := by
  refine ⟨fun bytes => bytes.drop (additions.flatMap Instrument.channels).length, fun x => ?_⟩
  simp [report, acquire, List.flatMap_append, readout_append, ← readout_length _ x]

def LeftDemand (s : State) : Prop := Factors (report s) (Prod.fst : Case → Bool)
def RightDemand (s : State) : Prop := Factors (report s) (Prod.snd : Case → Bool)
def BothDemands (s : State) : Prop := LeftDemand s ∧ RightDemand s

def stageTask (old : State) (demands : State → Prop) : Task (List Instrument) State where
  applies additions result := result = acquire old additions
  preserves result := Factors (report result) (report old)
  discharges := demands

theorem no_left_before : O (report []) (Prod.fst : Case → Bool) (false, false) (true, false) :=
  ⟨rfl, by decide⟩

theorem no_right_after_left :
    O (report [.left]) (Prod.snd : Case → Bool) (false, false) (false, true) := ⟨rfl, by decide⟩

theorem no_left_after_right :
    O (report [.right]) (Prod.fst : Case → Bool) (false, false) (true, false) := ⟨rfl, by decide⟩

private theorem left_installed : LeftDemand [.left] :=
  ⟨fun bytes => bytes.headD false, fun _ => rfl⟩

private theorem both_installed : BothDemands [.both] :=
  ⟨⟨fun bytes => bytes.headD false, fun _ => rfl⟩,
    ⟨fun bytes => bytes.tail.headD false, fun _ => rfl⟩⟩

private theorem right_after_left : BothDemands [.right, .left] :=
  ⟨⟨fun bytes => bytes.tail.headD false, fun _ => rfl⟩,
    ⟨fun bytes => bytes.headD false, fun _ => rfl⟩⟩

private theorem charge_floor (i : Instrument) : 2 ≤ i.charge := by cases i <;> decide

private theorem nonempty_lower (old : State) (demands : State → Prop) (unmet : ¬ demands old) :
    LowerBound (stageTask old demands) natCost price 2 := by
  intro additions works
  rcases works with ⟨result, rfl, _, done⟩
  cases additions with
  | nil => exact False.elim (unmet done)
  | cons i is =>
    change 2 ≤ i.charge + price is
    exact Nat.le_trans (charge_floor i) (Nat.le_add_right ..)

def local_left_minimum : Attained (stageTask [] LeftDemand) natCost price 2 where
  operation := [.left]
  result := [.left]
  applied := rfl
  preserved := acquire_preserves [] [.left]
  discharged := left_installed
  paid := rfl
  lower := nonempty_lower _ _ (O_blocks_factors _ _ no_left_before)

def local_right_minimum : Attained (stageTask [.left] BothDemands) natCost price 2 where
  operation := [.right]
  result := [.right, .left]
  applied := rfl
  preserved := acquire_preserves [.left] [.right]
  discharged := right_after_left
  paid := rfl
  lower := nonempty_lower _ _ (fun h => O_blocks_factors _ _ no_right_after_left h.2)

theorem both_lower (installed : State) (solved : BothDemands installed) : 3 ≤ price installed := by
  cases installed with
  | nil => exact False.elim (O_blocks_factors _ _ no_left_before solved.1)
  | cons i rest =>
    cases rest with
    | nil =>
      cases i with
      | both => exact Nat.le_refl _
      | left => exact False.elim (O_blocks_factors _ _ no_right_after_left solved.2)
      | right => exact False.elim (O_blocks_factors _ _ no_left_after_right solved.1)
    | cons j tail =>
      change 3 ≤ i.charge + (j.charge + price tail)
      have := charge_floor i
      have := charge_floor j
      omega

abbrev Schedule := List Instrument × List Instrument

def execute (plan : Schedule) : State × State :=
  let first := acquire [] plan.1
  (first, acquire first plan.2)

def schedulePrice (plan : Schedule) : Nat := price plan.1 + price plan.2

def scheduleTask : Task Schedule (State × State) where
  applies plan result := result = execute plan
  preserves result := Factors (report result.1) (report []) ∧ Factors (report result.2) (report result.1)
  discharges result := LeftDemand result.1 ∧ BothDemands result.2

theorem execute_preserves (plan : Schedule) : scheduleTask.preserves (execute plan) :=
  ⟨acquire_preserves [] plan.1, acquire_preserves (acquire [] plan.1) plan.2⟩

theorem price_append (a b : List Instrument) : price (a ++ b) = price a + price b := by
  induction a with
  | nil => simp [price]
  | cons i a ih => simp [price, ih, Nat.add_assoc]

def whole_minimum : Attained scheduleTask natCost schedulePrice 3 where
  operation := ([.both], [])
  result := execute ([.both], [])
  applied := rfl
  preserved := execute_preserves _
  discharged := ⟨both_installed.1, both_installed⟩
  paid := rfl
  lower := by
    rintro ⟨first, second⟩ ⟨_, rfl, _, done⟩
    have bound := both_lower _ done.2
    simpa [execute, acquire, schedulePrice, price_append, Nat.add_comm, natCost] using bound

theorem local_minima_cost_more :
    let greedy : Schedule := (local_left_minimum.operation, local_right_minimum.operation)
    scheduleTask.Feasible greedy ∧ schedulePrice greedy = 4 ∧
      schedulePrice whole_minimum.operation < schedulePrice greedy :=
  ⟨⟨execute _, rfl, execute_preserves _, left_installed, right_after_left⟩, rfl, by decide⟩

-- Displays the actual first and final reports under both acquisition schedules.
#eval [([Instrument.left], [Instrument.right]), ([Instrument.both], [])].map fun plan =>
  let states := execute plan
  (schedulePrice plan, [(false, false), (false, true), (true, false), (true, true)].map
    (fun x => (report states.1 x, report states.2 x)))

#print axioms acquire_preserves
#print axioms local_left_minimum
#print axioms local_right_minimum
#print axioms whole_minimum
#print axioms local_minima_cost_more

end Acquisition

#print axioms two_fresh_stages
#print axioms fresh_schedule_discharge

end Aleph.PricedRuns
