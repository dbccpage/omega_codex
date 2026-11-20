import encounter_payoff
import Reasoning.ReportDescent

namespace LivingDecision

inductive Policy where
  | communicate
  | quantum
  deriving DecidableEq, Repr

open Policy

/-- Weight out of 20 for one pair of measured outcomes and one issued input pair.
    The source cue x scores the action; the interpreted cue u sets the instrument.
    T06 indexes the positive outcome by one. Here the mission encodes it as zero.
    An unused instrument outcome is summed out by rowWins. -/
def winningCell (crew bob : Policy) (x y u a b : Bool) : Int :=
  let commandL := if crew == quantum then a else false
  let commandR := if bob == quantum then b else x && y
  if (commandL != commandR) == (x && y) then
    EncounterPayoff.joint T06Review.p u.toNat y.toNat (!a).toNat (!b).toNat
  else 0

def rowWins (crew bob : Policy) (x y u : Bool) : Int :=
  let w := winningCell crew bob x y u
  w false false + w false true + w true false + w true true

/-- Conditional on x, the two equiprobable y rows have 40 units of mass. -/
def wins (crew bob : Policy) (x u : Bool) : Int :=
  rowWins crew bob x false u + rowWins crew bob x true u

theorem branch_table (x : Bool) :
    wins communicate communicate x x = 40 ∧
    wins communicate quantum x x = 20 ∧ wins quantum communicate x x = 20 ∧
    wins quantum quantum x x = (if x then 36 else 32) ∧
    wins quantum quantum x (!x) = 20 := by
  cases x <;> decide

def strategyWins (crew : Bool → Policy) (bob : Policy) (useSetting : Bool → Bool) : Int :=
  wins (crew false) bob false (useSetting false) + wins (crew true) bob true (useSetting true)

theorem interpretation_maps :
    strategyWins (fun _ => quantum) quantum id = 68 ∧
    strategyWins (fun _ => quantum) quantum (!·) = 40 ∧
    strategyWins (fun _ => quantum) quantum (fun _ => false) = 52 ∧
    strategyWins (fun _ => quantum) quantum (fun _ => true) = 56 := by decide

structure Credence where
  received : Nat
  total : Nat
  positive : 0 < total
  bounded : received ≤ total

/-- The denominator is 40 * k.total. Both branches keep the same state and fair y. -/
def expectedWins (k : Credence) (crew : Policy) (x : Bool) : Int :=
  (k.received : Int) * wins crew communicate x x +
  ((k.total : Int) - k.received) * wins crew quantum x x

def preferred (k : Credence) (x : Bool) : Policy :=
  if expectedWins k communicate x < expectedWins k quantum x then quantum else communicate

theorem after_cue (k : Credence) :
    ((preferred k false = quantum) ↔ 8 * k.received < 3 * k.total) ∧
    ((preferred k true = quantum) ↔ 9 * k.received < 4 * k.total) := by
  have h0 := branch_table false
  have h1 := branch_table true
  simp only [preferred, expectedWins, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, Bool.false_eq_true, if_false, if_true]
  constructor <;> split <;> simp_all <;> omega

theorem ties (k : Credence) :
    (expectedWins k communicate false = expectedWins k quantum false ↔
      8 * k.received = 3 * k.total) ∧
    (expectedWins k communicate true = expectedWins k quantum true ↔
      9 * k.received = 4 * k.total) := by
  have h0 := branch_table false
  have h1 := branch_table true
  simp only [expectedWins, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, Bool.false_eq_true, if_false, if_true]
  constructor <;> constructor <;> intro h <;> omega

/-- One common prior and a commitment to one of the two whole policies before x. -/
theorem before_cue (k : Credence) :
    expectedWins k communicate false + expectedWins k communicate true <
      expectedWins k quantum false + expectedWins k quantum true ↔
    17 * k.received < 7 * k.total := by
  have h0 := branch_table false
  have h1 := branch_table true
  simp only [expectedWins, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, Bool.false_eq_true, if_false, if_true]
  constructor <;> intro h <;> omega

/-- The rational version of the upper bound on the binary-observable support
    function. a and b bound |m₀| and the magnitude of the relevant Bloch
    component in units of 1 / scale. The analytic qubit argument gives a+b≤scale. -/
theorem measurement_bound (prior axis a b scale : Nat) (budget : a + b ≤ scale) :
    prior * a + axis * b ≤ max prior axis * scale := by
  calc
    _ ≤ max prior axis * a + max prior axis * b :=
      Nat.add_le_add (Nat.mul_le_mul_right a (Nat.le_max_left ..))
        (Nat.mul_le_mul_right b (Nat.le_max_right ..))
    _ = max prior axis * (a + b) := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ budget

/-- Misses are measured on each original x separately, in units of 1/d. -/
def noisyWins (e0 e1 d : Int) : Int :=
  (d-e0) * wins quantum quantum false false + e0 * wins quantum quantum false true +
  (d-e1) * wins quantum quantum true true + e1 * wins quantum quantum true false

theorem error_budget (e0 e1 d : Int) (hd : 0 < d) (h0 : 0 ≤ e0 ∧ e0 ≤ d)
    (h1 : 0 ≤ e1 ∧ e1 ≤ d) :
    noisyWins e0 e1 d = 4 * (17*d - 3*e0 - 4*e1) ∧
    (60*d < noisyWins e0 e1 d ↔ 3*e0 + 4*e1 < 2*d) ∧
    0 < 80*d ∧ 0 ≤ noisyWins e0 e1 d ∧ noisyWins e0 e1 d ≤ 80*d := by
  have hff : wins quantum quantum false false = 32 := by decide
  have hft : wins quantum quantum false true = 20 := by decide
  have htt : wins quantum quantum true true = 36 := by decide
  have htf : wins quantum quantum true false = 20 := by decide
  simp only [noisyWins, hff, hft, htt, htf]
  exact ⟨by omega, ⟨fun _ => by omega, fun _ => by omega⟩,
    by omega, by omega, by omega⟩

/-- If the only report is constant, neither action channel retains dependence
    on x. Rows r now have only y,a,b as arguments, with arbitrary nonnegative
    weights. Three out of four is also attained by constant-zero actions. -/
theorem discarded_input_bound (d : Nat) (r : Bool → Bool → Bool → Nat)
    (rows : ∀ y, r y false false + r y false true + r y true false + r y true true = d) :
    2*(r false false false + r false true true) + r true false false + r true true true +
      r true false true + r true true false ≤ 3*d := by
  have h0 := rows false
  have h1 := rows true
  omega

open OmegaCodex.Reasoning.ReportDescent

theorem constant_report_loses_cue :
    ¬ Descends (fun _ : Fin 2 => ()) (fun i => (i.val : Int)) := by
  intro decodes
  have clash := (fibre_constant_of_descends _ _ decodes) 0 1 rfl
  change (0 : Int) = 1 at clash
  omega

/-- Metric integration gives these bounds in seconds for the first authenticated
    arrival at R and its clock cutoff. Floor to seconds only after separating the
    intervals. All comparisons below have more than one second of clearance. -/
def t0 : Nat := 10000
def curvedArrivalFloor : Nat := 300*t0 + 100*t0/133
def curvedCutoff : Nat := 3005000
def curvedCommit : Nat := 3005100
def flatArrival : Nat := 300*t0
def flatCutoffLower : Nat := 3001200

theorem schedule_certificates :
    14900 < (19701 : Nat) ∧ curvedCommit < curvedArrivalFloor ∧
    400 * (2 * flatCutoffLower)^2 < 399 * (601*t0)^2 ∧
    200 * (100*t0)^2 < 199 * (101*t0)^2 ∧
    100 * (199 + 399) < (199*399 : Nat) := by decide

def bobBranch (arrival cutoff : Nat) : Policy :=
  if arrival ≤ cutoff then communicate else quantum

def absent : Credence := ⟨0,1,by decide,by decide⟩
def present : Credence := ⟨1,1,by decide,by decide⟩

/-- On the certified curved schedule the rationale selects the fallback on each
    observed cue. The counterfactual crew that predicts communication scores
    against the very same Bob. Four uniform rows have 80 units of mass. -/
theorem curved_encounter (arrival : Nat) (late : curvedArrivalFloor ≤ arrival) :
    bobBranch arrival curvedCutoff = quantum ∧
    strategyWins (preferred absent) (bobBranch arrival curvedCutoff) id = 68 ∧
    strategyWins (preferred present) (bobBranch arrival curvedCutoff) id = 40 ∧
    EncounterPayoff.HasWinRate 20 T06Review.p 17 20 := by
  have gap : curvedCutoff < curvedArrivalFloor := by decide
  have br : bobBranch arrival curvedCutoff = quantum := if_neg (by omega)
  rw [br]
  exact ⟨rfl, by decide, by decide, EncounterPayoff.resource_payoff⟩

theorem flat_encounter (cutoff : Nat) (calibrated : flatCutoffLower ≤ cutoff) :
    bobBranch flatArrival cutoff = communicate ∧
    strategyWins (preferred present) (bobBranch flatArrival cutoff) id = 80 := by
  have gap : flatArrival < flatCutoffLower := by decide
  have br : bobBranch flatArrival cutoff = communicate := if_pos (by omega)
  rw [br]
  exact ⟨rfl, by decide⟩

#print axioms branch_table
#print axioms interpretation_maps
#print axioms after_cue
#print axioms ties
#print axioms before_cue
#print axioms measurement_bound
#print axioms error_budget
#print axioms discarded_input_bound
#print axioms constant_report_loses_cue
#print axioms schedule_certificates
#print axioms curved_encounter
#print axioms flat_encounter

end LivingDecision
