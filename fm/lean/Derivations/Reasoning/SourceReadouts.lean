import Derivation.Erasure
import Derivation.GraphGenesis
import Derivation.NoOutsideFidelity
import QuotientFiber
import Tfqm.GleasonCyclotomicObstruction
import Tfqm.Mub4GaloisFieldContextuality
import Tfqm.PregenesisWdpPhiWellDefinedL1Duality

namespace Reasoning.SourceReadouts

/-- The only fine edge joins entries zero and two of [0,10,0,0]. -/
theorem averaging_increases_defect :
    let fine : List Int := [0,10,0,0]
    let mean := fun a b : Int => (a+b)/2
    (fine[0]! - fine[2]!).natAbs = 0 ∧
      (mean fine[0]! fine[1]! - mean fine[2]! fine[3]!).natAbs = 5 := by decide

abbrev Square := Bool × Bool × Bool × Bool
def squareBoundary (p : Square) : Square :=
  let (a,b,c,d) := p
  (a ^^ b, b ^^ c, c ^^ d, d ^^ a)
def squareParity (x : Square) : Bool := x.1 ^^ x.2.1 ^^ x.2.2.1 ^^ x.2.2.2
def difference (a b : Square) : Square :=
  (a.1 ^^ b.1, a.2.1 ^^ b.2.1, a.2.2.1 ^^ b.2.2.1, a.2.2.2 ^^ b.2.2.2)
def primitive (x : Square) : Square :=
  (false, x.1, x.1 ^^ x.2.1, x.1 ^^ x.2.1 ^^ x.2.2.1)

set_option maxHeartbeats 600000 in
/-- In the square graph there are no two-cells. Parity classifies its edge
cochains modulo vertex coboundaries, and both values occur. -/
theorem square_cohomology :
    (∀ a b : Square, squareParity a = squareParity b ↔
      ∃ p : Square, squareBoundary p = difference a b) ∧
    squareParity (false,false,false,false) = false ∧
    squareParity (true,false,false,false) = true := by
  have parityDiff (x y : Square) :
      squareParity (difference x y) = (squareParity x ^^ squareParity y) := by
    rcases x with ⟨a,b,c,d⟩
    rcases y with ⟨e,f,g,h⟩
    revert a b c d e f g h
    decide
  have kernel (z : Square) : squareParity (squareBoundary z) = false := by
    rcases z with ⟨a,b,c,d⟩
    revert a b c d
    decide
  have integrate (z : Square) : squareParity z = false → squareBoundary (primitive z) = z := by
    rcases z with ⟨a,b,c,d⟩
    revert a b c d
    decide
  refine ⟨?_, rfl, rfl⟩
  intro a b
  constructor
  · intro same
    exact ⟨primitive (difference a b), integrate _ (by simp [parityDiff, same])⟩
  · rintro ⟨p,h⟩
    have zero := kernel p
    rw [h, parityDiff] at zero
    exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ zero

abbrev Matrix := Int × Int × Int × Int
def matMul (x y : Matrix) : Matrix :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def greenHalf (x : Matrix) : Prop :=
  let (a,b,c,d) := x
  0 < a*d-b*c ∧ (a-2).natAbs+b.natAbs+c.natAbs+(d-2).natAbs ≤ 1
instance (x : Matrix) : Decidable (greenHalf x) := by unfold greenHalf; infer_instance

/-- Each input matrix has denominator two, so the product has denominator eight. -/
theorem shear_cycle :
    let u : Matrix := (2,1,0,2)
    let l : Matrix := (2,0,1,2)
    greenHalf u ∧ greenHalf l ∧ matMul u (matMul l u) = (10,9,4,10) := by decide

open PregenesisWdpPhiWellDefinedL1Duality in
theorem triangle_minimum_and_shifts :
    (type_of% absSum_ge_two) ∧ (type_of% absSum_attained) ∧
    (type_of% residual_shift) ∧ (type_of% shifted_ge) ∧ (type_of% shifted_attained) :=
  ⟨absSum_ge_two,absSum_attained,residual_shift,shifted_ge,shifted_attained⟩

open SuperpositionQuotientFiber in
theorem phase_fibre_witness :
    phaseRel psi1 psi2 ∧ (type_of% fiber_exceeds_global_gauge_orbit) :=
  ⟨psi1_psi2_in_same_fiber, fiber_exceeds_global_gauge_orbit⟩

theorem token_erasure : type_of% @Derivation.erase_replay := @Derivation.erase_replay

open NoOutsideFidelity in
theorem support_collision :
    (type_of% support_projection_not_injective) ∧
    (type_of% support_translation_never_round_trip_coherent) :=
  ⟨support_projection_not_injective, support_translation_never_round_trip_coherent⟩

def exhausted (score : S → Nat) (applyMove : M → S → S) (moves : List M) (s : S) : Prop :=
  ∀ m ∈ moves, score s ≤ score (applyMove m s)

theorem empty_move_list :
    let move := fun (_ : Unit) (_ : Nat) => 0
    exhausted id move [] 1 ∧ (move () 1 < 1) ∧ ¬ exhausted id move [()] 1 := by
  refine ⟨by simp [exhausted], by decide, ?_⟩
  intro h
  exact (by decide : ¬ (1 ≤ 0)) (h () (by simp))

inductive Policy | halt | separateAll
/-- This specialization has two data with no observations or prior demands. -/
def nextPair (policy : Policy) (data : Nat) : Option (Nat × Nat) :=
  let candidates := (List.range data).flatMap fun i =>
    ((List.range data).filter (i < ·)).map (i, ·)
  match policy with
  | .halt => none
  | .separateAll => candidates.head?

theorem two_demand_policies :
    nextPair .halt 2 = none ∧ nextPair .separateAll 2 = some (0,1) := by decide

inductive Decision | refused | noRule | budgetUnknown | repaired deriving DecidableEq
def boundary (policy rule budget witness : Bool) : Decision :=
  if !policy then .refused else if !rule then .noRule else
  if !budget then .budgetUnknown else if witness then .repaired else .noRule

theorem boundary_table :
    (∀ p r b w : Bool, boundary p r b w = .repaired ↔ (p ∧ r ∧ b ∧ w)) ∧
    (∀ b w : Bool, boundary true false b w = .noRule) ∧
    boundary true true true false = .noRule := by decide

inductive Status | exactRepair | stabilizedSurvivor | openObstruction deriving DecidableEq
def terminalize (phi gamma : Nat) : Status :=
  if phi = 0 then .exactRepair else if gamma = 0 then .stabilizedSurvivor else .openObstruction
structure Packet where
  status : Status
  boundary : Decision
  flag : Bool
def packetRepaired (p : Packet) := p.boundary = .repaired ∧ p.flag = true

theorem packet_without_certificate :
    let p : Packet := ⟨terminalize 1 1, .repaired, true⟩
    let admissible := fun (_ : Unit → Unit) => False
    p.status = .openObstruction ∧ packetRepaired p ∧ ¬ ∃ r, admissible r := by
  exact ⟨rfl, ⟨rfl,rfl⟩, fun ⟨_, impossible⟩ => impossible⟩

inductive Census | exhaustive (domain : Nat) | stopped (domain checked : Nat)
structure Checklist where
  named : Bool
  listed : Bool
  repairs : Nat
  extension : Bool
  cost : Bool
  tied : Nat
  census : Census
def sixChecks (r : Checklist) : Bool :=
  r.named && r.listed && decide (0 < r.repairs) && r.extension &&
  r.cost && decide (0 < r.tied) && match r.census with
    | .exhaustive n => decide (0 < n)
    | .stopped _ _ => false

theorem nine_minima :
    let r : Checklist := ⟨true,true,1,true,true,9,.exhaustive 1⟩
    sixChecks r = true ∧ r.repairs < r.tied := by decide

def pairing (l d : Int × Int) (m : Matrix) : Int :=
  let (a,b,c,e) := m
  l.1 * (a*d.1 + b*d.2) + l.2 * (c*d.1 + e*d.2)

/-- On the all-ones matrix the bilinear pairing attains the entrywise L1
floor. The largest entry is strictly smaller, even with both norms one. -/
theorem path_separation_floor :
    let l : Int × Int := (1,1)
    let d : Int × Int := (1,1)
    let m : Matrix := (1,1,1,1)
    let entries := [m.1.natAbs, m.2.1.natAbs, m.2.2.1.natAbs, m.2.2.2.natAbs]
    let norms := max l.1.natAbs l.2.natAbs * max d.1.natAbs d.2.natAbs
    let floor := (pairing l d m).natAbs / norms
    norms = 1 ∧ floor = 4 ∧ entries.max? = some 1 ∧ 1 < floor ∧ entries.sum = floor := by decide

open HilbertWalk.GleasonCyclotomicObstruction in
/-- The diagonal entries have denominator two. The other matrix passes
the same 18 ray tests despite its negative value on the external witness. -/
theorem negative_cabello_ray :
    let twiceWeight := fun v : Vec4 => v.x0^2 + v.x1^2 + v.x2^2 - v.x3^2
    cabello18[17]? = some v17 ∧ norm_sq4 v17 = 1 ∧ twiceWeight v17 = -1 ∧
      (type_of% all_cabello_checks_do_not_certify_psd) :=
  ⟨by decide, by decide, by decide, all_cabello_checks_do_not_certify_psd⟩

open HilbertWalk.Mub4GaloisFieldContextuality in
theorem commuting_separate_lines :
    let zi : Pauli2 := ⟨0,1,0,0⟩
    let ix : Pauli2 := ⟨0,0,1,0⟩
    zi ≠ ⟨0,0,0,0⟩ ∧ ix ≠ ⟨0,0,0,0⟩ ∧ spInner zi ix = 0 ∧
      zi ∈ line0 ∧ ix ∈ line1 ∧
      ([line0,line1,line2,line3,line4].any fun l => l.contains zi && l.contains ix) = false := by decide

def delta (f : Bool → Bool) (a b : Bool) := f b ^^ f (a ^^ b) ^^ f a

theorem binary_coboundary (f : Bool → Bool) :
    delta f true true = f false ∧ (delta f true true = false ↔ f false = false) := by
  cases h : f true <;> cases k : f false <;> simp [delta,h,k]

/-- For a map between one-dimensional spaces, rank-nullity gives
both Betti numbers as one minus its rank. The zero map and the identity
therefore give different pairs that agree on the Euler check. -/
theorem euler_ambiguity (b0 b1 b2 r1 r2 : Int) :
    let betti := fun rank : Nat => (1-rank, 1-rank)
    (b0+r1) - (b1+r1+r2) + (b2+r2) = b0-b1+b2 ∧
    betti 0 = (1,1) ∧ betti 1 = (0,0) ∧ betti 0 ≠ betti 1 ∧
    (betti 0).1 - ((betti 0).2 : Int) = (betti 1).1 - ((betti 1).2 : Int) := by
  exact ⟨by omega, by decide, by decide, by decide, by decide⟩

/-- Applying the two Kraus operators to the excited basis state gives
excited amplitude 3/5 and ground amplitude 4/5. -/
theorem damping_probabilities :
    let stay := matMul (5,0,0,3) (0,0,1,0)
    let decay := matMul (0,4,0,0) (0,0,1,0)
    stay = (0,0,3,0) ∧ decay = (4,0,0,0) ∧
    stay.2.2.1 ^ 2 = 9 ∧ decay.1 ^ 2 = 16 ∧ stay.2.2.1 ^ 2 + decay.1 ^ 2 = 5^2 := by decide

/-- On 01,12,23,03 the first three readings are 2,-3,5.
Gamma is absolute circulation and Phi is the minimum residual L1 norm. -/
def cycleResidual (direct a b c d : Int) : Nat :=
  (2-(b-a)).natAbs + (-3-(c-b)).natAbs + (5-(d-c)).natAbs + (direct-(d-a)).natAbs
theorem changed_observation :
    (7:Int) - (2-3+5) = 3 ∧ (4:Int) - (2-3+5) = 0 ∧
    (∀ a b c d, 3 ≤ cycleResidual 7 a b c d) ∧
    cycleResidual 7 0 2 (-1) 4 = 3 ∧ cycleResidual 4 0 2 (-1) 4 = 0 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro a b c d
  unfold cycleResidual
  omega

open PrimitivePassage Attachment GraphGenesis

def controlFieldsFixed (s t : PState) : Prop :=
  t.refusals = s.refusals ∧ t.licensed = s.licensed ∧ t.halted = s.halted

/-- The four graph stores and the three control fields exhaust the state
apart from observation and budget. The block-shape lemma covers both
possible responses, including the funding step before a new column. -/
theorem graph_proposals :
    (∀ s b, b ∈ nextFamilyP s → controlFieldsFixed s (replayP b s)) ∧
    (type_of% internal_family_cannot_grow_carrier) ∧ (type_of% graph_growth_is_supplied) ∧
    (type_of% proposal_confers_no_execution) ∧ (type_of% growth_demand_not_obstruction_consequence) := by
  refine ⟨?_, internal_family_cannot_grow_carrier, graph_growth_is_supplied,
    proposal_confers_no_execution, growth_demand_not_obstruction_consequence⟩
  intro s b hb
  rcases nextFamilyP_block_shape s b hb with ⟨_, _, m, _, rfl⟩ | ⟨_, _, c, _, rfl⟩
  · exact (refineCol_only_obs s m.1 m.2).2.2.2.2
  · have h := (addCol_only_obs (step s (.setBudget 1)) c).2.2.2.2
    change controlFieldsFixed s (step (step s (.setBudget 1)) (.addCol c))
    cases halted : s.halted <;> simpa only [controlFieldsFixed, step, halted,
      Bool.false_eq_true, if_false, if_true] using h

end Reasoning.SourceReadouts
