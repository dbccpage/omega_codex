import WitnessedDifference.CycleL1Minimum
import WitnessedDifference.RationalWeightBlocks

namespace WitnessedDifference.CycleRepairWeightBlocks
open CycleL1Minimum
open Obstruction (qabs)
open FiniteHermitianization (Q)

structure Sector where
  size : Nat
  claims : Nat → Int
  price : Nat → Nat
  light : Fin size
  lightest : ∀ e : Fin size, price light.val ≤ price e.val

def weight (s : Sector) : Nat :=
  s.price s.light.val * (qabs (hol s.size s.claims)).toNat

def localCost (s : Sector) (u : Nat → Int) : Int :=
  cost s.size (fun e => s.price e) s.claims u

private theorem weight_as_int (s : Sector) :
    (weight s : Int) = (s.price s.light.val : Int) * qabs (hol s.size s.claims) := by
  unfold weight
  rw [Int.natCast_mul, Int.toNat_of_nonneg (qabs_nonneg _)]

private theorem local_bound (s : Sector) (u : Nat → Int) : (weight s : Int) ≤ localCost s u := by
  rw [weight_as_int]
  exact cycle_lower_bound s.size _ _ _ (by omega)
    (fun e he => Int.ofNat_le.mpr (s.lightest ⟨e, he⟩)) u

private theorem local_attains (s : Sector) :
    localCost s (concPot s.size s.claims s.light.val) = (weight s : Int) := by
  rw [weight_as_int]
  exact cycle_attained _ _ _ _ s.light.isLt

/-- The cycles share vertex zero. Their other vertices have separate tags.
    Only positions strictly below a sector's size enter its cost. -/
abbrev Vertex (n : Nat) := Option (Fin n × Nat)

def restrict {n : Nat} (u : Vertex n → Int) (i : Fin n) : Nat → Int
  | 0 => u none
  | e+1 => u (some (i,e))

def commonPotential {n : Nat} (sectors : Fin n → Sector) : Vertex n → Int
  | none => 0
  | some (i,e) => concPot (sectors i).size (sectors i).claims (sectors i).light.val (e+1)

def weights {n : Nat} (sectors : Fin n → Sector) : List Nat := List.ofFn (weight ∘ sectors)

def totalCost {n : Nat} (sectors : Fin n → Sector) (u : Vertex n → Int) : Int :=
  (List.ofFn fun i => localCost (sectors i) (restrict u i)).sum

theorem common_potential_attains_each {n : Nat} (sectors : Fin n → Sector) (i : Fin n) :
    localCost (sectors i) (restrict (commonPotential sectors) i) = (weight (sectors i) : Int) := by
  have restricts : restrict (commonPotential sectors) i =
      concPot (sectors i).size (sectors i).claims (sectors i).light.val := by
    funext e
    cases e <;> rfl
  rw [restricts]
  exact local_attains (sectors i)

private theorem sum_le {n : Nat} (a : Fin n → Nat) (b : Fin n → Int)
    (le : ∀ i, (a i : Int) ≤ b i) : ((List.ofFn a).sum : Int) ≤ (List.ofFn b).sum := by
  induction n with
  | zero =>
    change (0 : Int) ≤ 0
    exact Int.le_refl _
  | succ k ih =>
    simp only [List.ofFn_succ, List.sum_cons, Int.natCast_add]
    exact Int.add_le_add (le 0) (ih (fun i => a i.succ) (fun i => b i.succ) (fun i => le i.succ))

theorem simultaneous_minimum {n : Nat} (sectors : Fin n → Sector) :
    (∀ u, ((weights sectors).sum : Int) ≤ totalCost sectors u) ∧
      totalCost sectors (commonPotential sectors) = ((weights sectors).sum : Int) := by
  have lower (u : Vertex n → Int) := fun i => local_bound (sectors i) (restrict u i)
  refine ⟨fun u => sum_le _ _ (lower u), ?_⟩
  unfold weights totalCost
  rw [funext (common_potential_attains_each sectors)]
  have castSum {k : Nat} (f : Fin k → Nat) :
      (List.ofFn (fun i => (f i : Int))).sum = ((List.ofFn f).sum : Int) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons, Int.natCast_add, ih]
  exact castSum _

def shifted (s : Sector) (u : Nat → Int) : Sector :=
  { s with claims := fun e => s.claims e - cobd s.size u e }

theorem weights_gauge_invariant {n : Nat} (sectors : Fin n → Sector) (u : Vertex n → Int) :
    weights (fun i => shifted (sectors i) (restrict u i)) = weights sectors := by
  unfold weights
  congr 1
  funext i
  have holonomy : hol (sectors i).size (shifted (sectors i) (restrict u i)).claims =
      hol (sectors i).size (sectors i).claims := by
    simp only [hol, shifted, sumOver_sub, cobd_sum_zero, Int.sub_zero]
  simp only [Function.comp_apply, weight, shifted] at holonomy ⊢
  rw [holonomy]

theorem lift_realizes_joint_minimum {n : Nat} (sectors : Fin n → Sector)
    (positive : 0 < (weights sectors).sum) :
    let N := (weights sectors).sum
    let p := commonPotential sectors
    let blocks := RationalWeightBlocks.lift (weights sectors) positive
    totalCost sectors p = (N : Int) ∧
      RationalWeightBlocks.squareMass blocks.flatten = 1 ∧ blocks.flatten.length = N*N ∧
      blocks.map RationalWeightBlocks.squareMass =
        List.ofFn (fun i => Q.mk ⟨localCost (sectors i) (restrict p i), N, by omega⟩) := by
  dsimp only
  refine ⟨(simultaneous_minimum sectors).2, RationalWeightBlocks.normalized _ positive,
    RationalWeightBlocks.coordinate_count _ positive, ?_⟩
  simp only [RationalWeightBlocks.lift, weights, List.map_ofFn, Function.comp_def,
    common_potential_attains_each]
  congr 1
  funext i
  exact RationalWeightBlocks.block_mass _ positive _

private def parallelCycle (charge : Int) : Sector where
  size := 2
  claims e := if e = 0 then charge else 0
  price e := if e = 0 then 2 else 1
  light := ⟨1, by decide⟩
  lightest := by decide

private theorem parallel_cost (charge : Int) (u : Nat → Int) :
    localCost (parallelCycle charge) u =
      2*qabs (charge - (u 1 - u 0)) + qabs (u 1 - u 0) := by
  simp [localCost, parallelCycle, cost, show List.range 2 = [0,1] by decide, cobd]
  have neg : -(u 0 - u 1) = u 1 - u 0 := by omega
  rw [neg]

/-- The two cycles can instead share both vertices. Then one potential
    must use the same difference on the two cycles, and the cost rises. -/
theorem two_shared_vertices_can_raise_the_minimum :
    weight (parallelCycle 0) + weight (parallelCycle 1) = 1 ∧
    (∀ u : Nat → Int, 2 ≤ localCost (parallelCycle 0) u + localCost (parallelCycle 1) u) ∧
    localCost (parallelCycle 0) (fun _ => 0) + localCost (parallelCycle 1) (fun _ => 0) = 2 := by
  refine ⟨by decide, ?_, by decide⟩
  intro u
  rw [parallel_cost, parallel_cost]
  let d := u 1 - u 0
  have triangle := qabs_add_le d (1-d)
  rw [show d + (1-d) = 1 by omega] at triangle
  have splitMass : 1 ≤ qabs d + qabs (1-d) := triangle
  have nonnegative := qabs_nonneg (0-d)
  change 2 ≤ 2*qabs (0-d) + qabs d + (2*qabs (1-d) + qabs d)
  omega

#print axioms common_potential_attains_each
#print axioms simultaneous_minimum
#print axioms weights_gauge_invariant
#print axioms lift_realizes_joint_minimum
#print axioms two_shared_vertices_can_raise_the_minimum
end WitnessedDifference.CycleRepairWeightBlocks
