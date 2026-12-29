import T06Verified

namespace EncounterPayoff

open WitnessedDifference.ChshRepairFloor
open WitnessedDifference.NoSignallingCore

/-- Read the DER-200 cell index in the four-argument game and marginal interface. -/
def joint (t : Nat → Int) (x y a b : Nat) : Int := t (8*x + 4*y + 2*a + b)

/-- Under uniform independent setting pairs, the rate is W/(4D). Compare it
    with n/d by cross multiplication, keeping both denominators positive. -/
def HasWinRate (D : Nat) (t : Nat → Int) (n : Int) (d : Nat) : Prop :=
  0 < D ∧ 0 < d ∧ (d : Int) * chshWinCount (joint t) = n * (4 * (D : Int))

/-- Twice the winning mass is the total mass plus the signed CHSH score. -/
theorem win_count_identity (D : Nat) (t : Nat → Int)
    (rows : ∀ c : Fin 4, ctxTotal t c.val = D) :
    2 * chshWinCount (joint t) = 4 * (D : Int) + score t := by
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have r3 := rows 3
  change t 0 + t 1 + t 2 + t 3 = D at r0
  change t 4 + t 5 + t 6 + t 7 = D at r1
  change t 8 + t 9 + t 10 + t 11 = D at r2
  change t 12 + t 13 + t 14 + t 15 = D at r3
  have two (f : Nat → Int) : sumRange 2 f = f 0 + f 1 := by
    change f 0 + (f 1 + 0) = f 0 + f 1
    rw [Int.add_zero]
  simp only [chshWinCount, two]
  change
    2 * ((((t 0 + 0) + (0 + t 3)) + ((t 4 + 0) + (0 + t 7))) +
         (((t 8 + 0) + (0 + t 11)) + ((0 + t 13) + (t 14 + 0)))) =
    4 * (D : Int) + (0 + 1*t 0 + (-1)*t 1 + (-1)*t 2 + 1*t 3 +
      1*t 4 + (-1)*t 5 + (-1)*t 6 + 1*t 7 + 1*t 8 + (-1)*t 9 + (-1)*t 10 + 1*t 11 +
      (-1)*t 12 + 1*t 13 + 1*t 14 + (-1)*t 15)
  omega

/-- For a positive common denominator D, (4D + score)/(8D) is 1/2 + S/8,
    where S = score/D. The frequency interpretation also uses nonnegative cells. -/
theorem uniform_payoff (D : Nat) (hD : 0 < D) (t : Nat → Int)
    (rows : ∀ c : Fin 4, ctxTotal t c.val = D) :
    HasWinRate D t (4 * (D : Int) + score t) (8 * D) := by
  have hi := win_count_identity D t rows
  refine ⟨hD, by omega, ?_⟩
  rw [← hi, Int.natCast_mul]
  change (4 * 2) * (D : Int) * _ = (2 * _) * (4 * _)
  ac_rfl

/-- All finite rational mixtures of local response assignments obey the action bound. -/
theorem local_payoff_bound (D : Nat) (hD : 0 < D) (t : Nat → Int) (hl : IsLocal D t) :
    0 < 4 * D ∧ chshWinCount (joint t) ≤ 3 * (D : Int) := by
  have count := win_count_identity D t (fun c => local_context_total D t hl c c.isLt)
  have bound := (local_score_bound D t hl).2
  exact ⟨by omega, by omega⟩

theorem resource_payoff : HasWinRate 20 T06Review.p 17 20 := by
  have h := win_count_identity 20 _ T06Review.probFacts.2.1
  rw [T06Review.tabScore] at h
  exact ⟨by decide, by decide, by omega⟩

/-- One and the same table realizes the Born weights, has positive normalized
    rows, obeys no-signalling and attains the stated action rate. -/
theorem realized_resource :
    ∃ t : Nat → Int,
      (∀ j : Fin 16, T06Review.raw40 j.val = 2 * t j.val) ∧
      (∀ j : Fin 16, 0 < t j.val) ∧ (∀ c : Fin 4, ctxTotal t c.val = 20) ∧
      NoSignalling 2 2 2 2 (joint t) ∧ HasWinRate 20 t 17 20 :=
  ⟨T06Review.p, T06Review.bornCells, T06Review.probFacts.1, T06Review.probFacts.2.1,
    T06Review.ns, resource_payoff⟩

theorem control_payoff :
    IsLocal 20 (marg T06Review.loc) ∧ HasWinRate 20 (marg T06Review.loc) 3 4 :=
  ⟨T06Review.upperL.1, by decide, by decide, by decide⟩

/-- Positive uniform single-wing counts on both resource and matched local control. -/
theorem matched_marginals :
    ∀ x y s : Fin 2,
      (aliceMarg 2 (joint T06Review.p) x y s = 10 ∧
        bobMarg 2 (joint T06Review.p) x y s = 10) ∧
      (aliceMarg 2 (joint (marg T06Review.loc)) x y s = 10 ∧
        bobMarg 2 (joint (marg T06Review.loc)) x y s = 10) := by
  have control : ∀ x y s : Fin 2,
      aliceMarg 2 (joint (marg T06Review.loc)) x y s = 10 ∧
      bobMarg 2 (joint (marg T06Review.loc)) x y s = 10 := by decide
  exact fun x y s => ⟨T06Review.probFacts.2.2 x y s, control x y s⟩

theorem no_signalling :
    NoSignalling 2 2 2 2 (joint T06Review.p) ∧
    NoSignalling 2 2 2 2 (joint (marg T06Review.loc)) :=
  ⟨T06Review.ns, checkNoSignalling_sound (by decide)⟩

theorem uniform_control :
    IsLocal 16 uniformT ∧ HasWinRate 16 uniformT 1 2 :=
  ⟨uniform_extension_not_matched.1, by decide, by decide, by decide⟩

/-- A policy that reverses just the crew's action bit. Every trial stays in the count. -/
theorem reversed_crew_payoff :
    chshWinCount (fun x y a b => T06Review.q x y (1 - a) b) = 12 := by decide

#print axioms win_count_identity
#print axioms uniform_payoff
#print axioms local_payoff_bound
#print axioms resource_payoff
#print axioms realized_resource
#print axioms control_payoff
#print axioms matched_marginals
#print axioms no_signalling
#print axioms uniform_control
#print axioms reversed_crew_payoff

end EncounterPayoff


/- Case M. Coordinates and bounds are in seconds unless the name specifies
   another unit. The accompanying paper derives the optical bounds from the
   Schwarzschild metric. These checks consume outward-rounded endpoints. -/
set_option autoImplicit false

namespace Reunion.EncounterSchedule

structure Window where
  freshEarliest : Int
  latchLatest : Int

def crew : Window := ⟨1, 97⟩
def bob : Window := ⟨3, 103⟩

def radialGap : Int := 300
-- Across the two cabins the two optical-radius uncertainties total one second.
def flightLower : Int := radialGap - 1
def centreFlightUpper : Int := 313
def sourceLapseNum : Int := 49
def sourceLapseDen : Int := 50
def cameraLapseNum : Int := 24
def cameraLapseDen : Int := 25

/-- Upper rectangle for the centre-to-centre null integral:
    radialGap / (49/50)^2 < 313. The lower rectangle is radialGap. -/
theorem opticalBounds :
    0 < sourceLapseNum ∧ 0 < sourceLapseDen ∧
    radialGap * sourceLapseDen ^ 2 < centreFlightUpper * sourceLapseNum ^ 2 ∧
    flightLower = 299 := by decide

def arrivalMargin (fromWing toWing : Window) : Int :=
  fromWing.freshEarliest + flightLower - toWing.latchLatest

theorem bilateralMargins :
    arrivalMargin crew bob = 197 ∧ 0 < arrivalMargin crew bob ∧
    arrivalMargin bob crew = 205 ∧ 0 < arrivalMargin bob crew := by decide

/-- On the early-exposure control Bob can transmit by t = -259.
    His direct transmission arrives before even the crew measurement at t = 60. -/
theorem earlyExposureControl :
    -259 + centreFlightUpper < (60 : Int) ∧ (60 : Int) < crew.latchLatest := by decide

/-- A one-second forwarding allowance covers dispatch of each latched packet. -/
theorem commonFuture :
    bob.latchLatest + 1 + centreFlightUpper < 430 ∧ crew.latchLatest + 1 < 430 := by decide

/-- Source seconds and received seconds of the same 100-coordinate-second
    sequence. A total comparison error of 1/4 second preserves both gate signs. -/
theorem cameraGate :
    100 * sourceLapseNum = 98 * sourceLapseDen ∧
    100 * cameraLapseNum = 96 * cameraLapseDen ∧
    4 * (96 : Int) + 1 < 4 * 97 ∧ 4 * (97 : Int) < 4 * 98 - 1 := by decide

#print axioms opticalBounds
#print axioms bilateralMargins
#print axioms earlyExposureControl
#print axioms commonFuture
#print axioms cameraGate

end Reunion.EncounterSchedule


import Std

namespace FiniteProjection

-- Bit j labels site j (0 through 4). Matrix entries and expectations are scaled by 32.
def words := List.range 32

def bit (x j : Nat) := (x / 2 ^ j) % 2

def action (x : Nat) : Nat :=
  ((List.range 5).map fun j => bit x j * bit x ((j + 1) % 5)).sum % 2

def sign (q : Nat) : Int := if q % 2 = 0 then 1 else -1

inductive Preparation where | graph | mixed

def density : Preparation → Nat → Nat → Int
  | .graph, x, y => sign (action x) * sign (action y)
  | .mixed, x, y => if x = y then 1 else 0

def weight (mask : Nat) := ((List.range 5).map (bit mask)).sum

def regions := words.filter fun mask => 1 ≤ weight mask && weight mask ≤ 2

def retainedWords (mask : Nat) := words.filter fun a => a &&& mask == a

/-- Tracing over the common outside word. Inputs a and b have support in mask. -/
def entry (s : Preparation) (mask a b : Nat) : Int :=
  ((words.filter fun x => x &&& mask == a).map fun x =>
    density s x (x ^^^ a ^^^ b)).sum

abbrev Report := List Int

def entries (f : Nat → Nat → Nat → Int) : Report := regions.flatMap fun mask =>
  let localWords := retainedWords mask
  localWords.flatMap fun a => localWords.map fun b => f mask a b

def report (s : Preparation) := entries (entry s)

def mixedEntries := entries fun mask a b =>
  if a = b then (32 / (2 ^ weight mask) : Nat) else (0 : Int)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem report_shape : regions.length = 15 ∧ mixedEntries.length = 180 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The diagonal has weight 16 at a singleton and 8 at a pair. All off-diagonals vanish. -/
theorem action_marginals : report .graph = mixedEntries ∧ report .mixed = mixedEntries := by decide

theorem equal_reports : report .graph = report .mixed :=
  action_marginals.1.trans action_marginals.2.symm

def stabilizer (j : Fin 5) (s : Preparation) : Int :=
  (words.map fun x => sign (bit x ((j.val + 4) % 5) + bit x ((j.val + 1) % 5)) *
    density s x (x ^^^ (2 ^ j.val))).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stabilizer_values : ∀ j : Fin 5, stabilizer j .graph = 32 ∧ stabilizer j .mixed = 0 := by decide

theorem no_stabilizer_from_report (j : Fin 5) :
    ¬ ∃ f : Report → Int, ∀ s, f (report s) = stabilizer j s := by
  rintro ⟨f, predicts⟩
  have h := congrArg f equal_reports
  rw [predicts, predicts, (stabilizer_values j).1, (stabilizer_values j).2] at h
  exact (by decide : (32 : Int) ≠ 0) h

def Reached {X R : Type} (q : X → R) := {r : R // ∃ x, q x = r}

def reached {X R : Type} (q : X → R) (x : X) : Reached q := ⟨q x, x, rfl⟩

/-- A supplied representative of each reached report constructs the induced future readout. -/
theorem future_factors_iff {X R Y : Type} (q : X → R) (future : X → Y)
    (pick : (r : Reached q) → {x : X // q x = r.val}) :
    (∃ f : Reached q → Y, ∀ x, f (reached q x) = future x) ↔
    (∀ x y, q x = q y → future x = future y) := by
  constructor
  · rintro ⟨f, hf⟩ x y h
    have h' : reached q x = reached q y := Subtype.ext h
    exact (hf x).symm.trans ((congrArg f h').trans (hf y))
  · intro stable
    exact ⟨fun r => future (pick r).val, fun x => stable _ x (pick (reached q x)).property⟩

#print axioms report_shape
#print axioms action_marginals
#print axioms equal_reports
#print axioms stabilizer_values
#print axioms no_stabilizer_from_report
#print axioms future_factors_iff
end FiniteProjection


import EncounterPayoff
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


import WitnessedDifference.SequentialRetention

set_option autoImplicit false

namespace T01
open WitnessedDifference.SequentialRetention

inductive Act (P : Type) where
  | naming
  | reading (words : P)

structure Entry (P : Type) where
  act : Act P
  art : Option P

structure Terms (P : Type) where
  S : Type
  entry : S → Entry P

structure Ref {P : Type} (g : Terms P) where
  pos : g.S

variable {P : Type} {G : Terms P}

def empty (P : Type) : Terms P := ⟨Empty, Empty.elim⟩

def push (g : Terms P) (a : Entry P) : Terms P where
  S := Option g.S
  entry := fun
    | none => a
    | some s => g.entry s

def here (g : Terms P) (a : Entry P) : Ref (push g a) := ⟨none⟩
def up (a : Entry P) (r : Ref G) : Ref (push G a) := ⟨some r.pos⟩

def bindAt {H : Type} (env : H → Ref G) (a : Entry P) :
    Option H → Ref (push G a)
  | none => here G a
  | some h => up a (env h)

theorem up_entry (a : Entry P) (r : Ref G) :
    (push G a).entry (up a r).pos = G.entry r.pos := rfl

theorem old_ne_here (a : Entry P) (r : Ref G) : up a r ≠ here G a := by
  intro e
  have h : (some r.pos : Option G.S) = none :=
    congrArg (fun t : Ref (push G a) => t.pos) e
  cases h

def readEntry (p : P) (a : Option P) : Entry P := ⟨.reading p, a⟩

theorem two_readings (g : Terms P) (p : P) (a b : Option P) :
    up (readEntry p b) (here g (readEntry p a)) ≠
      here (push g (readEntry p a)) (readEntry p b) :=
  old_ne_here (readEntry p b) (here g (readEntry p a))

structure Sheet {P : Type} (g : Terms P) where
  link : Option (Ref g)
  body : P

structure Kept {P : Type} (g : Terms P) where
  sheet : Sheet g

structure Delivered {P : Type} (g : Terms P) where
  sheet : Sheet g

def literal (g : Terms P) (p : P) : Sheet g := ⟨none, p⟩
def retain (s : Sheet G) : Kept G := ⟨s⟩
def deliver (k : Kept G) : Delivered G := ⟨k.sheet⟩

def quoteAt (r : Ref G) : Option (Sheet G) :=
  (G.entry r.pos).art.map (fun p => ⟨some r, p⟩)

def ship (r : Ref G) : Option (Delivered G) :=
  (quoteAt r).map (fun s => deliver (retain s))

theorem ship_at (r : Ref G) (p : P) (hp : (G.entry r.pos).art = some p) :
    ship r = some (deliver (retain (⟨some r, p⟩ : Sheet G))) := by
  simp [ship, quoteAt, hp]

theorem source_reference {H J : Type} (env : H → Ref G)
    (f : H → J) (back : J → H) (cancel : ∀ i, back (f i) = i) (i : H) :
    env (back (f i)) = env i ∧
    ∀ p, (G.entry (env i).pos).art = some p →
      ship (env (back (f i))) =
        some (deliver (retain (⟨some (env i), p⟩ : Sheet G))) := by
  refine ⟨congrArg env (cancel i), ?_⟩
  intro p hp
  rw [cancel i]
  exact ship_at (env i) p hp

theorem substitution {I Z L O : Type} [DecidableEq Z] [DecidableEq L]
    (xs : List I) (src : I → Ref G) (a : I → P) (box : I → Delivered G)
    (ha : ∀ x, x ∈ xs → (G.entry (src x).pos).art = some (a x))
    (hs : ∀ x, x ∈ xs → ship (src x) = some (box x))
    (view : P → Z) (later : I → L) (k : Ref G → L → O) :
    (∃ d : Z → L → Option O, ∀ x, x ∈ xs →
      d (view (box x).sheet.body) (later x) = some (k (src x) (later x))) ↔
    Adequate xs a later (fun x => k (src x) (later x)) view := by
  have hb (x : I) (hx : x ∈ xs) : (box x).sheet.body = a x := by
    have he := Option.some.inj
      ((hs x hx).symm.trans (ship_at (src x) (a x) (ha x hx)))
    exact congrArg (fun t : Delivered G => t.sheet.body) he
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h
    apply adequate_of_decoder xs a later (fun x => k (src x) (later x)) view d
    intro x hx
    rw [← hb x hx]
    exact hd x hx
  · intro h
    obtain ⟨d, hd⟩ :=
      (adequate_iff_decoder xs a later (fun x => k (src x) (later x)) view).mp h
    refine ⟨d, ?_⟩
    intro x hx
    rw [hb x hx]
    exact hd x hx

inductive Row where | u | v | twin | turn
inductive Txt where | card | ell | arr
  deriving DecidableEq

def note : Row → Txt
  | .v => .arr
  | .twin => .arr
  | _ => .ell

def mode : Row → Act Txt
  | .u => .naming
  | _ => .reading .card

def cardScope : Terms Txt := ⟨Row, fun i => ⟨mode i, some (note i)⟩⟩
def atRow (i : Row) : Ref cardScope := ⟨i⟩
def inbox (i : Row) : Delivered cardScope :=
  deliver (retain (⟨some (atRow i), note i⟩ : Sheet cardScope))

theorem card_link (i : Row) : ship (atRow i) = some (inbox i) := rfl

def decode : Txt → Bool → Option Bool
  | .card, _ => none
  | .ell, b => some b
  | .arr, b => some (!b)

def nextFlag : Row → Bool → Bool
  | .v, b => !b
  | .twin, b => !b
  | _, b => b

theorem card_preserves (i : Row) (b : Bool) :
    decode (inbox i).sheet.body b = some (nextFlag i b) := by
  cases i <;> cases b <;> rfl

def atV : Row → Bool
  | .v => true
  | _ => false

theorem card_fails :
    ¬ ∃ d : Txt → Bool → Option Bool, ∀ i b,
      d (inbox i).sheet.body b = some (atV i) := by
  intro h
  obtain ⟨d, hd⟩ := h
  have e : (some true : Option Bool) = some false :=
    (hd .v true).symm.trans (hd .twin true)
  have bad : true = false := Option.some.inj e
  cases bad

end T01


import WitnessedDifference.SequentialRetention

set_option autoImplicit false

namespace T01
open WitnessedDifference.SequentialRetention

inductive Act (P : Type) where
  | naming
  | reading (words : P)

structure Entry (P : Type) where
  act : Act P
  art : Option P

structure Terms (P : Type) where
  S : Type
  entry : S → Entry P

structure Ref {P : Type} (g : Terms P) where
  pos : g.S

variable {P : Type} {G : Terms P}

def empty (P : Type) : Terms P := ⟨Empty, Empty.elim⟩

def push (g : Terms P) (a : Entry P) : Terms P where
  S := Option g.S
  entry := fun
    | none => a
    | some s => g.entry s

def here (g : Terms P) (a : Entry P) : Ref (push g a) := ⟨none⟩
def up (a : Entry P) (r : Ref G) : Ref (push G a) := ⟨some r.pos⟩

def bindAt {H : Type} (env : H → Ref G) (a : Entry P) :
    Option H → Ref (push G a)
  | none => here G a
  | some h => up a (env h)

theorem up_entry (a : Entry P) (r : Ref G) :
    (push G a).entry (up a r).pos = G.entry r.pos := rfl

theorem old_ne_here (a : Entry P) (r : Ref G) : up a r ≠ here G a := by
  intro e
  have h : (some r.pos : Option G.S) = none :=
    congrArg (fun t : Ref (push G a) => t.pos) e
  cases h

def readEntry (p : P) (a : Option P) : Entry P := ⟨.reading p, a⟩

theorem two_readings (g : Terms P) (p : P) (a b : Option P) :
    up (readEntry p b) (here g (readEntry p a)) ≠
      here (push g (readEntry p a)) (readEntry p b) :=
  old_ne_here (readEntry p b) (here g (readEntry p a))

structure Sheet {P : Type} (g : Terms P) where
  link : Option (Ref g)
  body : P

structure Kept {P : Type} (g : Terms P) where
  sheet : Sheet g

structure Delivered {P : Type} (g : Terms P) where
  sheet : Sheet g

def literal (g : Terms P) (p : P) : Sheet g := ⟨none, p⟩
def retain (s : Sheet G) : Kept G := ⟨s⟩
def deliver (k : Kept G) : Delivered G := ⟨k.sheet⟩

def quoteAt (r : Ref G) : Option (Sheet G) :=
  (G.entry r.pos).art.map (fun p => ⟨some r, p⟩)

def ship (r : Ref G) : Option (Delivered G) :=
  (quoteAt r).map (fun s => deliver (retain s))

theorem ship_at (r : Ref G) (p : P) (hp : (G.entry r.pos).art = some p) :
    ship r = some (deliver (retain (⟨some r, p⟩ : Sheet G))) := by
  simp [ship, quoteAt, hp]

theorem source_reference {H J : Type} (env : H → Ref G)
    (f : H → J) (back : J → H) (cancel : ∀ i, back (f i) = i) (i : H) :
    env (back (f i)) = env i ∧
    ∀ p, (G.entry (env i).pos).art = some p →
      ship (env (back (f i))) =
        some (deliver (retain (⟨some (env i), p⟩ : Sheet G))) := by
  refine ⟨congrArg env (cancel i), ?_⟩
  intro p hp
  rw [cancel i]
  exact ship_at (env i) p hp

theorem substitution {I Z L O : Type} [DecidableEq Z] [DecidableEq L]
    (xs : List I) (src : I → Ref G) (a : I → P) (box : I → Delivered G)
    (ha : ∀ x, x ∈ xs → (G.entry (src x).pos).art = some (a x))
    (hs : ∀ x, x ∈ xs → ship (src x) = some (box x))
    (view : P → Z) (later : I → L) (k : Ref G → L → O) :
    (∃ d : Z → L → Option O, ∀ x, x ∈ xs →
      d (view (box x).sheet.body) (later x) = some (k (src x) (later x))) ↔
    Adequate xs a later (fun x => k (src x) (later x)) view := by
  have hb (x : I) (hx : x ∈ xs) : (box x).sheet.body = a x := by
    have he := Option.some.inj
      ((hs x hx).symm.trans (ship_at (src x) (a x) (ha x hx)))
    exact congrArg (fun t : Delivered G => t.sheet.body) he
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h
    apply adequate_of_decoder xs a later (fun x => k (src x) (later x)) view d
    intro x hx
    rw [← hb x hx]
    exact hd x hx
  · intro h
    obtain ⟨d, hd⟩ :=
      (adequate_iff_decoder xs a later (fun x => k (src x) (later x)) view).mp h
    refine ⟨d, ?_⟩
    intro x hx
    rw [hb x hx]
    exact hd x hx

inductive Row where | u | v | twin | turn
inductive Txt where | card | ell | arr
  deriving DecidableEq

def note : Row → Txt
  | .v => .arr
  | .twin => .arr
  | _ => .ell

def mode : Row → Act Txt
  | .u => .naming
  | _ => .reading .card

def cardScope : Terms Txt := ⟨Row, fun i => ⟨mode i, some (note i)⟩⟩
def atRow (i : Row) : Ref cardScope := ⟨i⟩
def inbox (i : Row) : Delivered cardScope :=
  deliver (retain (⟨some (atRow i), note i⟩ : Sheet cardScope))

theorem card_link (i : Row) : ship (atRow i) = some (inbox i) := rfl

def decode : Txt → Bool → Option Bool
  | .card, _ => none
  | .ell, b => some b
  | .arr, b => some (!b)

def nextFlag : Row → Bool → Bool
  | .v, b => !b
  | .twin, b => !b
  | _, b => b

theorem card_preserves (i : Row) (b : Bool) :
    decode (inbox i).sheet.body b = some (nextFlag i b) := by
  cases i <;> cases b <;> rfl

def atV : Row → Bool
  | .v => true
  | _ => false

theorem card_fails :
    ¬ ∃ d : Txt → Bool → Option Bool, ∀ i b,
      d (inbox i).sheet.body b = some (atV i) := by
  intro h
  obtain ⟨d, hd⟩ := h
  have e : (some true : Option Bool) = some false :=
    (hd .v true).symm.trans (hd .twin true)
  have bad : true = false := Option.some.inj e
  cases bad

#print axioms up_entry
#print axioms old_ne_here
#print axioms two_readings
#print axioms ship_at
#print axioms source_reference
#print axioms substitution
#print axioms card_link
#print axioms card_preserves
#print axioms card_fails

end T01


import Reasoning.WalkHolonomy

set_option autoImplicit false
namespace T03
open OmegaCodex.Reasoning.WalkHolonomy

structure Rate where
  dx5 : Int
  tau5 : Nat
  positive : 0 < tau5
  metric : (tau5 : Int) * (tau5 : Int) + dx5 * dx5 = 25

def restRate : Rate := ⟨0, 5, by decide, by decide⟩
def outRate  : Rate := ⟨3, 4, by decide, by decide⟩
def homeRate : Rate := ⟨-3, 4, by decide, by decide⟩

def ticks (r : Rate) (k : Nat) : Nat := r.tau5 * k

theorem subdivide (r : Rate) (i j : Nat) :
    ticks r (i + j) = ticks r i + ticks r j :=
  Nat.mul_add r.tau5 i j

structure Terms (n m : Nat) where
  D : Nat
  Dpos : 0 < D
  src : Fin m → Fin n
  dst : Fin m → Fin n
  t : Fin n → Int
  x : Fin n → Int
  rate : Fin m → Rate
  k : Fin m → Nat
  kpos : ∀ e, 0 < k e
  timeFit : ∀ e, t (dst e) - t (src e) = 5 * (k e : Int)
  spaceFit : ∀ e, x (dst e) - x (src e) = (rate e).dx5 * (k e : Int)

variable {n m : Nat}

def Terms.graph (T : Terms n m) : Graph n m where
  src := T.src
  tgt := T.dst
  w := fun e => Int.ofNat (ticks (T.rate e) (T.k e))

def OnlyFwd {G : Graph n m} : {a b : Fin n} → Walk G a b → Prop
  | _, _, .nil _   => True
  | _, _, .fwd _ p => OnlyFwd p
  | _, _, .bwd _ _ => False

abbrev History (T : Terms n m) (a b : Fin n) :=
  {p : Walk T.graph a b // OnlyFwd p}

theorem fwd_nonneg (T : Terms n m) {a b : Fin n} (p : Walk T.graph a b) :
    OnlyFwd p → 0 ≤ Walk.tally p := by
  induction p with
  | nil v => intro _; exact Int.le_refl 0
  | fwd e p ih =>
      intro h
      have ht : 0 ≤ Walk.tally p := ih h
      change 0 ≤ Int.ofNat (ticks (T.rate e) (T.k e)) + Walk.tally p
      omega
  | bwd e p ih => intro h; exact False.elim h

def elapsed (T : Terms n m) {a b : Fin n} (p : History T a b) :
    {z : Int // 0 ≤ z} :=
  ⟨Walk.tally p.1, fwd_nonneg T p.1 p.2⟩

theorem fwd_append {G : Graph n m} {a b : Fin n} (p : Walk G a b) :
    ∀ {c : Fin n} (q : Walk G b c),
      OnlyFwd p → OnlyFwd q → OnlyFwd (Walk.append p q) := by
  induction p with
  | nil v => intro c q _ hq; exact hq
  | fwd e p ih => intro c q hp hq; exact ih q hp hq
  | bwd e p ih => intro c q hp _; exact False.elim hp

def join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) : History T a c :=
  ⟨Walk.append p.1 q.1, fwd_append p.1 q.1 p.2 q.2⟩

theorem elapsed_join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) :
    (elapsed T (join T p q)).1 = (elapsed T p).1 + (elapsed T q).1 :=
  Walk.tally_append p.1 q.1

def loopWalk (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk T.graph a a :=
  Walk.append p.1 (Walk.reverse q.1)

theorem comparison_ticks (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk.tally (loopWalk T p q) = (elapsed T p).1 - (elapsed T q).1 := by
  change Walk.tally (Walk.append p.1 (Walk.reverse q.1)) =
    Walk.tally p.1 - Walk.tally q.1
  rw [Walk.tally_append, Walk.tally_reverse] <;> omega

-- t and x below are numerators in units of 1/5.
def demo : Terms 3 3 where
  D := 1
  Dpos := by decide
  src := reunion.src
  dst := reunion.tgt
  t := fun v => if v.val = 0 then 0 else if v.val = 1 then 25 else 50
  x := fun v => if v.val = 1 then 15 else 0
  rate := fun e => if e.val = 2 then restRate else
                   if e.val = 0 then outRate else homeRate
  k := fun e => if e.val = 2 then 10 else 5
  kpos := by decide
  timeFit := by decide
  spaceFit := by decide

def refH : History demo 0 2 :=
  ⟨Walk.fwd (G := demo.graph) 2 (Walk.nil 2), True.intro⟩
def outH : History demo 0 1 :=
  ⟨Walk.fwd (G := demo.graph) 0 (Walk.nil 1), True.intro⟩
def homeH : History demo 1 2 :=
  ⟨Walk.fwd (G := demo.graph) 1 (Walk.nil 2), True.intro⟩
def tripH : History demo 0 2 := join demo outH homeH

theorem demo_values :
    (elapsed demo outH).1 = 20 ∧
    (elapsed demo homeH).1 = 20 ∧
    Walk.tally (Walk.reverse outH.1) = -20 ∧
    (elapsed demo tripH).1 = 40 ∧
    (elapsed demo refH).1 = 50 ∧
    Walk.tally (loopWalk demo refH tripH) = 10 ∧
    Walk.tally (loopWalk demo tripH refH) = -10 := by
  decide

end T03


import Reasoning.WalkHolonomy

set_option autoImplicit false
namespace T03
open OmegaCodex.Reasoning.WalkHolonomy

structure Rate where
  dx5 : Int
  tau5 : Nat
  positive : 0 < tau5
  metric : (tau5 : Int) * (tau5 : Int) + dx5 * dx5 = 25

def restRate : Rate := ⟨0, 5, by decide, by decide⟩
def outRate  : Rate := ⟨3, 4, by decide, by decide⟩
def homeRate : Rate := ⟨-3, 4, by decide, by decide⟩

def ticks (r : Rate) (k : Nat) : Nat := r.tau5 * k

theorem subdivide (r : Rate) (i j : Nat) :
    ticks r (i + j) = ticks r i + ticks r j :=
  Nat.mul_add r.tau5 i j

/-- The positive denominator records the supplied unit convention. The histories,
raw tick tallies and signed comparisons below use only the graph and edge ticks.
Converting those tallies to physical durations would require a calibrated readout. -/
structure Terms (n m : Nat) where
  D : Nat
  Dpos : 0 < D
  src : Fin m → Fin n
  dst : Fin m → Fin n
  t : Fin n → Int
  x : Fin n → Int
  rate : Fin m → Rate
  k : Fin m → Nat
  kpos : ∀ e, 0 < k e
  timeFit : ∀ e, t (dst e) - t (src e) = 5 * (k e : Int)
  spaceFit : ∀ e, x (dst e) - x (src e) = (rate e).dx5 * (k e : Int)

variable {n m : Nat}

def Terms.graph (T : Terms n m) : Graph n m where
  src := T.src
  tgt := T.dst
  w := fun e => Int.ofNat (ticks (T.rate e) (T.k e))

def OnlyFwd {G : Graph n m} : {a b : Fin n} → Walk G a b → Prop
  | _, _, .nil _   => True
  | _, _, .fwd _ p => OnlyFwd p
  | _, _, .bwd _ _ => False

abbrev History (T : Terms n m) (a b : Fin n) :=
  {p : Walk T.graph a b // OnlyFwd p}

theorem fwd_nonneg (T : Terms n m) {a b : Fin n} (p : Walk T.graph a b) :
    OnlyFwd p → 0 ≤ Walk.tally p := by
  induction p with
  | nil v => intro _; exact Int.le_refl 0
  | fwd e p ih =>
      intro h
      have ht : 0 ≤ Walk.tally p := ih h
      have hd : (0 : Int) ≤ (ticks (T.rate e) (T.k e) : Int) := Int.natCast_nonneg _
      change 0 ≤ ((ticks (T.rate e) (T.k e) : Nat) : Int) + Walk.tally p
      omega
  | bwd e p ih => intro h; exact False.elim h

def elapsed (T : Terms n m) {a b : Fin n} (p : History T a b) :
    {z : Int // 0 ≤ z} :=
  ⟨Walk.tally p.1, fwd_nonneg T p.1 p.2⟩

theorem fwd_append {G : Graph n m} {a b : Fin n} (p : Walk G a b) :
    ∀ {c : Fin n} (q : Walk G b c),
      OnlyFwd p → OnlyFwd q → OnlyFwd (Walk.append p q) := by
  induction p with
  | nil v => intro c q _ hq; exact hq
  | fwd e p ih => intro c q hp hq; exact ih q hp hq
  | bwd e p ih => intro c q hp _; exact False.elim hp

def join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) : History T a c :=
  ⟨Walk.append p.1 q.1, fwd_append p.1 q.1 p.2 q.2⟩

theorem elapsed_join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) :
    (elapsed T (join T p q)).1 = (elapsed T p).1 + (elapsed T q).1 :=
  Walk.tally_append p.1 q.1

def loopWalk (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk T.graph a a :=
  Walk.append p.1 (Walk.reverse q.1)

theorem comparison_ticks (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk.tally (loopWalk T p q) = (elapsed T p).1 - (elapsed T q).1 := by
  change Walk.tally (Walk.append p.1 (Walk.reverse q.1)) =
    Walk.tally p.1 - Walk.tally q.1
  rw [Walk.tally_append, Walk.tally_reverse] <;> omega

-- t and x below are numerators in units of 1/5.
def demo : Terms 3 3 where
  D := 1
  Dpos := by decide
  src := reunion.src
  dst := reunion.tgt
  t := fun v => if v.val = 0 then 0 else if v.val = 1 then 25 else 50
  x := fun v => if v.val = 1 then 15 else 0
  rate := fun e => if e.val = 2 then restRate else
                   if e.val = 0 then outRate else homeRate
  k := fun e => if e.val = 2 then 10 else 5
  kpos := by decide
  timeFit := by decide
  spaceFit := by decide

def refH : History demo 0 2 :=
  ⟨Walk.fwd (G := demo.graph) 2 (Walk.nil 2), True.intro⟩
def outH : History demo 0 1 :=
  ⟨Walk.fwd (G := demo.graph) 0 (Walk.nil 1), True.intro⟩
def homeH : History demo 1 2 :=
  ⟨Walk.fwd (G := demo.graph) 1 (Walk.nil 2), True.intro⟩
def tripH : History demo 0 2 := join demo outH homeH

theorem demo_values :
    (elapsed demo outH).1 = 20 ∧
    (elapsed demo homeH).1 = 20 ∧
    Walk.tally (Walk.reverse outH.1) = -20 ∧
    (elapsed demo tripH).1 = 40 ∧
    (elapsed demo refH).1 = 50 ∧
    Walk.tally (loopWalk demo refH tripH) = 10 ∧
    Walk.tally (loopWalk demo tripH refH) = -10 := by
  decide

#print axioms subdivide
#print axioms fwd_nonneg
#print axioms fwd_append
#print axioms elapsed_join
#print axioms comparison_ticks
#print axioms demo_values

end T03


import WitnessedDifference.TsirelsonOperatorSOS
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.SignedBellReconstruction
import WitnessedDifference.NoSignallingCore

namespace T06Review

open WitnessedDifference.ChshRepairFloor
open scoped WitnessedDifference.TsirelsonOperatorSOS
open WitnessedDifference.TsirelsonOperatorSOS
  (M4I pA0 pA1 rB0 rB1 rS5 scal plusφ rational_instance)
open WitnessedDifference.SignedBellReconstruction (Report reconstruct)
open WitnessedDifference.NoSignallingCore
  (NoSignalling aliceMarg bobMarg checkNoSignalling_sound)

def p (j : Nat) : Int :=
  let c : Int := if xb j then (if yb j then -4 else 4) else 3
  5 + sgn (ab j) * sgn (bb j) * c

def orient (pos : Bool) (m : M4I) : M4I := if pos then m else -m

def raw40 (j : Nat) : Int :=
  let a := if xb j then pA1 else pA0
  let c := if yb j then rB1 else rB0
  plusφ ((scal 1 + orient (ab j) a) * (scal 5 + orient (bb j) c))

theorem bornCells : ∀ j : Fin 16, raw40 j.val = 2 * p j.val := by decide

theorem cells : (List.range 16).map p =
    [8,2,2,8, 8,2,2,8, 9,1,1,9, 1,9,9,1] := by decide

def q (x y a b : Nat) : Int := p (8*x + 4*y + 2*a + b)

theorem probFacts :
    (∀ j : Fin 16, 0 < p j.val) ∧
    (∀ c : Fin 4, ctxTotal p c.val = 20) ∧
    (∀ x y s : Fin 2, aliceMarg 2 q x.val y.val s.val = 10 ∧
                        bobMarg 2 q x.val y.val s.val = 10) := by decide

theorem ns : NoSignalling 2 2 2 2 q := checkNoSignalling_sound (by decide)

theorem tabScore : score p = 56 := by decide

theorem operatorScore : score p = 2 * plusφ rS5 := by
  rw [tabScore, rational_instance.2.2.2.1] <;> decide

def row (i : Nat) : Assign := ⟨xb i, yb i, ab i, bb i⟩

def loc : List (Nat × Assign) :=
  [(2,row 9),(2,row 6),(2,row 14),(2,row 1),
   (3,row 11),(3,row 4),(3,row 15),(3,row 0)]

theorem upperL :
    IsLocal 20 (marg loc) ∧ l1 p (marg loc) = 16 ∧
    (List.range 16).map (marg loc) =
      [8,2,2,8, 8,2,2,8, 7,3,3,7, 3,7,7,3] :=
  ⟨⟨loc, by decide, fun _ _ => rfl⟩, by decide, by decide⟩

def moments : Report := ⟨5,0,0,0,0,3,3,4,-4⟩

def z : List (Int × Assign) :=
  (reconstruct moments).map fun e =>
    (e.2, ⟨e.1.a0, e.1.a1, e.1.b0, e.1.b1⟩)

theorem upperZ :
    totalZ z = 80 ∧ negMass z = 16 ∧
    ∀ j : Fin 16, margZ z j.val = 4 * p j.val := by decide

theorem scaledAbs (k : Nat) :
    absI (score (scaleT k p)) = 56 * (k : Int) := by
  rw [score_scale, tabScore]
  have hk := Int.natCast_nonneg k
  unfold absI
  split <;> omega

theorem lowerL (k : Nat) (l : Nat → Int) (hl : IsLocal (20*k) l) :
    16 * (k : Int) ≤ l1 (scaleT k p) l := by
  have h := repair_floor (20*k) (scaleT k p) l hl
  rw [scaledAbs, Int.natCast_mul] at h
  omega

theorem exclusion (k : Nat) (hk : 0 < k) :
    ¬ IsLocal (20*k) (scaleT k p) := by
  intro hl
  have h := lowerL k _ hl
  rw [l1_self] at h
  omega

theorem lowerZ (k : Nat) (m : List (Int × Assign))
    (ht : totalZ m = 20 * (k : Int))
    (hc : ∀ j, j < 16 → margZ m j = scaleT k p j) :
    4 * (k : Int) ≤ negMass m := by
  have hs : score (margZ m) = score (scaleT k p) := by
    unfold score
    apply WitnessedDifference.EmpiricalRepair.sum_congr
    intro j hj
    rw [hc j hj]
  have h := signed_negativity_floor m
  rw [hs, scaledAbs, ht] at h
  omega

#print axioms bornCells
#print axioms cells
#print axioms probFacts
#print axioms ns
#print axioms operatorScore
#print axioms upperL
#print axioms upperZ
#print axioms lowerL
#print axioms exclusion
#print axioms lowerZ

end T06Review


import WitnessedDifference.TsirelsonOperatorSOS
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.SignedBellReconstruction
import WitnessedDifference.NoSignallingCore

namespace T06Review

open WitnessedDifference.ChshRepairFloor
open scoped WitnessedDifference.TsirelsonOperatorSOS
open WitnessedDifference.TsirelsonOperatorSOS
  (M4I pA0 pA1 rB0 rB1 rS5 scal plusφ rational_instance)
open WitnessedDifference.SignedBellReconstruction (Report reconstruct)
open WitnessedDifference.NoSignallingCore
  (NoSignalling aliceMarg bobMarg checkNoSignalling_sound)

def p (j : Nat) : Int :=
  let c : Int := if xb j then (if yb j then -4 else 4) else 3
  5 + sgn (ab j) * sgn (bb j) * c

def orient (pos : Bool) (m : M4I) : M4I := if pos then m else -m

def raw40 (j : Nat) : Int :=
  let a := if xb j then pA1 else pA0
  let c := if yb j then rB1 else rB0
  plusφ ((scal 1 + orient (ab j) a) * (scal 5 + orient (bb j) c))

theorem bornCells : ∀ j : Fin 16, raw40 j.val = 2 * p j.val := by decide

theorem cells : (List.range 16).map p =
    [8,2,2,8, 8,2,2,8, 9,1,1,9, 1,9,9,1] := by decide

def q (x y a b : Nat) : Int := p (8*x + 4*y + 2*a + b)

theorem probFacts :
    (∀ j : Fin 16, 0 < p j.val) ∧
    (∀ c : Fin 4, ctxTotal p c.val = 20) ∧
    (∀ x y s : Fin 2, aliceMarg 2 q x.val y.val s.val = 10 ∧
                        bobMarg 2 q x.val y.val s.val = 10) := by decide

theorem ns : NoSignalling 2 2 2 2 q := checkNoSignalling_sound (by decide)

theorem tabScore : score p = 56 := by decide

theorem operatorScore : score p = 2 * plusφ rS5 := by
  rw [tabScore, rational_instance.2.2.2.1] <;> decide

def row (i : Nat) : Assign := ⟨xb i, yb i, ab i, bb i⟩

def loc : List (Nat × Assign) :=
  [(2,row 9),(2,row 6),(2,row 14),(2,row 1),
   (3,row 11),(3,row 4),(3,row 15),(3,row 0)]

theorem upperL :
    IsLocal 20 (marg loc) ∧ l1 p (marg loc) = 16 ∧
    (List.range 16).map (marg loc) =
      [8,2,2,8, 8,2,2,8, 7,3,3,7, 3,7,7,3] :=
  ⟨⟨loc, by decide, fun _ _ => rfl⟩, by decide, by decide⟩

def moments : Report := ⟨5,0,0,0,0,3,3,4,-4⟩

def z : List (Int × Assign) :=
  (reconstruct moments).map fun e =>
    (e.2, ⟨e.1.a0, e.1.a1, e.1.b0, e.1.b1⟩)

theorem upperZ :
    totalZ z = 80 ∧ negMass z = 16 ∧
    ∀ j : Fin 16, margZ z j.val = 4 * p j.val := by decide

theorem scaledAbs (k : Nat) :
    absI (score (scaleT k p)) = 56 * (k : Int) := by
  rw [score_scale, tabScore]
  have hk := Int.natCast_nonneg k
  unfold absI
  split <;> omega

theorem lowerL (k : Nat) (l : Nat → Int) (hl : IsLocal (20*k) l) :
    16 * (k : Int) ≤ l1 (scaleT k p) l := by
  have h := repair_floor (20*k) (scaleT k p) l hl
  rw [scaledAbs, Int.natCast_mul] at h
  omega

theorem exclusion (k : Nat) (hk : 0 < k) :
    ¬ IsLocal (20*k) (scaleT k p) := by
  intro hl
  have h := lowerL k _ hl
  rw [l1_self] at h
  omega

theorem lowerZ (k : Nat) (m : List (Int × Assign))
    (ht : totalZ m = 20 * (k : Int))
    (hc : ∀ j, j < 16 → margZ m j = scaleT k p j) :
    4 * (k : Int) ≤ negMass m := by
  have hs : score (margZ m) = score (scaleT k p) := by
    unfold score
    apply WitnessedDifference.EmpiricalRepair.sum_congr
    intro j hj
    rw [hc j hj]
  have h := signed_negativity_floor m
  rw [hs, scaledAbs, ht] at h
  omega

/-- Cross-denominator lower bound: any table `pD` at denominator `D`
matching `p / 20` (`20 * pD j = D * p j` on the 16 cells) satisfies
`4 * D ≤ 5 * l1 pD l` against every `IsLocal D l`, including at `D = 0`.
For `D > 0` and uniform inputs the joint distributions have
`TV = l1 / (8 * D)`, hence `TV ≥ 1/10`. -/
theorem cross_lowerL (D : Nat) (pD l : Nat → Int)
    (hpD : ∀ j, j < 16 → 20 * pD j = (D : Int) * p j)
    (hl : IsLocal D l) :
    4 * (D : Int) ≤ 5 * l1 pD l := by
  have hlip := (score_lipschitz pD l).1
  have h20 : 20 * (score pD - score l) ≤ 20 * l1 pD l := by omega
  have hloc := (local_score_bound D l hl).2
  have hsc : 20 * score pD = 56 * (D : Int) := by
    calc (20 : Int) * score pD
      _ = ((20 : Nat) : Int) * score pD := rfl
      _ = score (scaleT 20 pD) := (score_scale 20 pD).symm
      _ = score (scaleT D p) := by
          unfold score
          apply WitnessedDifference.EmpiricalRepair.sum_congr
          intro j hj
          exact congrArg (fun x => coeff j * x) (hpD j hj)
      _ = (D : Int) * score p := score_scale D p
      _ = 56 * (D : Int) := by rw [tabScore, Int.mul_comm]
  omega

/-- Cross-denominator exclusion: no table `l` at positive denominator `D > 0`
can both match `p / 20` (`20 * l j = D * p j` on the 16 cells) and satisfy `IsLocal D l`. -/
theorem cross_exclusion (D : Nat) (hD : 0 < D) (l : Nat → Int)
    (heq : ∀ j, j < 16 → 20 * l j = (D : Int) * p j) :
    ¬ IsLocal D l := by
  intro hl
  have h := cross_lowerL D l l heq hl
  rw [l1_self] at h
  omega

#print axioms bornCells
#print axioms cells
#print axioms probFacts
#print axioms ns
#print axioms tabScore
#print axioms operatorScore
#print axioms upperL
#print axioms upperZ
#print axioms scaledAbs
#print axioms lowerL
#print axioms exclusion
#print axioms lowerZ
#print axioms cross_lowerL
#print axioms cross_exclusion

end T06Review


