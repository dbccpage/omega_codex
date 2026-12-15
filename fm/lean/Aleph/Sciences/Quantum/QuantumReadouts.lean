/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/QuantumReadouts.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
import Aleph.Sciences.Quantum.DerivationDagQMClosure
import Aleph.«1.2.0.0.16.CoupledRelationalProjectors»

namespace Reasoning.GradeTwo.QuantumReadouts
open QuantumMechanics.DerivationDagQMClosure

-- OWE-4429
theorem diamond_and_gate : type_of% @pg_wdp_genesis_bridge_o01_o05_observer_completion_and_diamond_curl :=
  by
    intro a b c d u v w x y
    refine ⟨⟨by decide, ?_, by decide⟩, by decide, ?_, by decide⟩
    · constructor <;> intro h <;> omega
    · cases u <;> cases v <;> cases w <;> cases x <;> cases y <;> decide

-- The three-patch and coupled observer fixtures use small sparse integer matrices.
-- Entries below are (row, column, coefficient), with zero-based coordinates.
abbrev Sparse := List (Nat × Nat × Int)
def atEntry (m : Sparse) (i j : Nat) : Int :=
  ((m.filter (fun e => e.1 == i && e.2.1 == j)).map (fun e => e.2.2)).sum

def threePatchD : Sparse := [
  (0,0,1), (0,9,-1), (1,1,1), (1,10,-1), (2,2,1),
  (2,11,-1), (3,3,1), (3,9,-1), (4,4,1), (4,10,-1),
  (5,5,1), (5,11,-1), (6,3,1), (6,12,-1), (7,4,1),
  (7,13,-1), (8,5,1), (8,14,-1), (9,6,1), (9,12,-1),
  (10,7,1), (10,13,-1), (11,8,1), (11,14,-1), (12,6,1),
  (12,15,-1), (13,7,1), (13,16,-1), (14,8,1), (14,17,-1),
  (15,0,1), (15,15,-1), (16,1,1), (16,16,-1), (17,2,1),
  (17,17,-1)]

def threePatchQ : Sparse := [
  (0,1,1), (1,2,1), (2,3,1), (3,5,1), (4,6,1),
  (5,8,1), (6,9,1), (7,10,1), (8,12,1), (9,13,1),
  (10,16,1), (11,17,1)]

def coupledVD : Sparse := [
  (0,0,-1), (1,1,-1), (2,0,-1), (3,1,-1)]

def coupledVQ : Sparse := [
  (0,0,1), (1,3,1)]

def coupledProjectionD : Sparse := [
  (0,0,-1), (1,1,-1), (2,0,-1), (3,1,-1)]

def coupledProjectionQ : Sparse := [
  (0,1,1), (1,2,1)]


-- At a nonzero pivot, p*row - row[col]*pivot is an invertible row
-- replacement over Q. Dropping the pivot row contributes one dimension.
def echelonRank (rows : List (List Int)) (cols : List Nat) : Nat :=
  match cols with
  | [] => 0
  | c :: cs =>
    match rows.find? (fun r => r[c]! != 0) with
    | none => echelonRank rows cs
    | some pivot => 1 + echelonRank ((rows.erase pivot).map fun r =>
        r.zipWith (fun x y => pivot[c]! * x - r[c]! * y) pivot) cs

def fixtureRanks (v n k : Nat) (d q : Sparse) : Nat × Nat × Nat :=
  let matrix (r c : Nat) (f : Nat → Nat → Int) := (List.range r).map fun i => (List.range c).map (f i)
  let dq := matrix k n fun i j => ((List.range v).map fun t => atEntry q i t * atEntry d t j).sum
  (echelonRank (matrix v n (atEntry d)) (List.range n),
   echelonRank (matrix k v (atEntry q)) (List.range v), echelonRank dq (List.range n))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem observer_ranks :
    fixtureRanks 18 18 12 threePatchD threePatchQ = (15,12,12) ∧
    fixtureRanks 4 6 2 coupledVD coupledVQ = (2,2,2) ∧
    fixtureRanks 4 6 2 coupledProjectionD coupledProjectionQ = (2,2,2) := by decide +kernel

-- OWE-4437
theorem minkowski_trace_and_reported_counts : type_of% @l1_minkowski_sqrt_decoherence_and_scoped_custody_witness :=
  @l1_minkowski_sqrt_decoherence_and_scoped_custody_witness

theorem sqrt_two_bounded_denominator (p : Int) (q : Fin 20) (hq : 0 < q.val) :
    p.natAbs * p.natAbs ≠ 2 * (q.val * q.val) := by
  intro eqn
  have bound := Nat.mul_le_mul (Nat.le_of_lt q.isLt) (Nat.le_of_lt q.isLt)
  by_cases small : p.natAbs < 40
  · have census : ∀ a : Fin 40, ∀ b : Fin 20, 0 < b.val →
        a.val * a.val ≠ 2 * (b.val * b.val) := by decide
    exact census ⟨_, small⟩ q hq eqn
  · have big := Nat.mul_le_mul (Nat.le_of_not_gt small) (Nat.le_of_not_gt small)
    omega

-- OWE-4439
theorem extended_registry_minimum :
    (type_of% @ds_qm090_093_o022_seven_row_registry_relative_minimality) ∧
    (List.range 8 |>.filterMap (fun i =>
      if i = 7 then some 5 else if h : i < 7 then
        if o022RowAdmits ⟨i, h⟩ then some 7 else none
      else none)) = [7, 5] :=
  ⟨ds_qm090_093_o022_seven_row_registry_relative_minimality, by decide⟩

-- OWE-4441
theorem c500_scoped_blocks : type_of% @fq_gap_c500_ten_blocks_and_custody_axiom_audit_certificate :=
  @fq_gap_c500_ten_blocks_and_custody_axiom_audit_certificate

-- OWE-4443
theorem cycle_minimum (a b c d : Int) (period : a + b + c + d = 2) :
    2 ≤ a.natAbs + b.natAbs + c.natAbs + d.natAbs := by omega

theorem cycle_orbits :
    (type_of% @l1_even_cycle_symmetry_orbit_canonical_sector_weights) ∧
    (type_of% @l1_residual_sector_weights_minimizer_nonuniqueness_and_dihedral_selector) ∧
    c4Shift c4Rep1 = c4Rep2 ∧ c4Shift c4Rep2 = c4Rep1 :=
  ⟨l1_even_cycle_symmetry_orbit_canonical_sector_weights,
   by
     intro a b
     refine ⟨by decide, ?_, by decide⟩
     intro h
     by_cases ha : 0 < a
     · exact ⟨rfl, Or.inl ha⟩
     · exact ⟨rfl, Or.inr (by omega)⟩, by decide⟩

-- OWE-4446
def rotationPower : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => gMul (rotationPower n) (3, 4)

theorem rotation_and_norm (a b : Int) :
    ([1, 2, 3, 4].map fun n => (rotationPower n).2) = [4, 24, 44, -336] ∧
    2 * (a*a + b*b) ≠ 1 :=
  ⟨by decide, (fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction a b).2.1⟩

theorem rational_roots (p : Int) (q : Fin 20) (hq : 0 < q.val) :
    p * p - 3 * p * q.val + (q.val : Int) * q.val ≠ 0 := by
  intro he
  let z : Int := q.val
  have hz : 0 < z := by omega
  have hzz := Int.mul_pos hz hz
  have rearr : p * (p - 3*z) + z*z = 0 := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm p 3]
    exact he
  have pos : 0 < p := by
    by_cases yes : 0 < p
    · exact yes
    have nonneg := Int.mul_nonneg_of_nonpos_of_nonpos (a := p) (b := p-3*z) (by omega) (by omega)
    omega
  have upper : p < 3*z := by
    by_cases yes : p < 3*z
    · exact yes
    have nonneg := Int.mul_nonneg (Int.le_of_lt pos) (show 0 ≤ p-3*z by omega)
    omega
  have census : ∀ a : Fin 60, ∀ b : Fin 20, 0 < b.val →
      (a.val : Int) * a.val - 3 * a.val * b.val + (b.val : Int) * b.val ≠ 0 := by decide
  have eqp : (p.toNat : Int) = p := by omega
  apply census ⟨p.toNat, by dsimp [z] at upper; omega⟩ q hq
  simpa only [eqp] using he

-- OWE-4448
theorem finite_carrier_dimension : type_of% @fq_prim_to_qm_selection_finite_quotient_vs_continuum_gap :=
  @fq_prim_to_qm_selection_finite_quotient_vs_continuum_gap

open CoupledRelationalProjectors in
theorem carrier_projector_ranks :
    (([pPlus2, pMinus2].map fun p => matTrace 2 p / 2) = [1,1]) ∧
    (([qPlus3, qW0_3].map fun p => matTrace 3 p / 3) = [1,2]) ∧
    stage5ProjectorAndCommutatorPin.1 = (1,1,2,2) ∧
    (([matKron 3 3 qPlus3 qPlus3, matKron 3 3 qPlus3 qW0_3,
       matKron 3 3 qW0_3 qPlus3, matKron 3 3 qW0_3 qW0_3].map
       fun p => matTrace 9 p / 9) = [1,2,2,4]) ∧ stage7BinomialRanks = (1,6,12,8) := by
  exact ⟨by decide, by decide, congrArg Prod.fst stage5_projector_and_commutator_eq,
    by decide, stage7_binomial_ranks_eq⟩

-- OWE-4456
theorem sector_idempotence : type_of% @qm021_idempotent_conditioning_and_order_sensitivity :=
  @qm021_idempotent_conditioning_and_order_sensitivity

-- Unnormalised representatives for the first-two-site sector and twice the equal mixture of the identity and the last-site swap.
def mask (v : Nat × Nat × Nat) := (v.1, v.2.1, (0 : Nat))
def mix (v : Nat × Nat × Nat) := (2*v.1, v.2.1 + v.2.2, v.2.2 + v.2.1)

theorem three_site_order :
    mix (mask (1,0,1)) = (2,0,0) ∧ mask (mix (1,0,1)) = (2,1,0) ∧
    ∀ a b : Nat, 0 < a → 0 < b → (a*2,a*1) ≠ (b*2, b*0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro a b ha _ eqn
  have := congrArg Prod.snd eqn
  simp at this
  omega

-- OWE-4463
theorem pair_membership (p : Nat × Nat) (xs : List (Nat × Nat)) :
    pairInList p xs = true ↔ p ∈ xs := by
  induction xs with
  | nil => simp [pairInList]
  | cons q qs ih => simp [pairInList, ih]

theorem renamed_obstruction (f : Nat → Nat) (inj : ∀ x y, f x = f y → x = y)
    (u v : Nat) (xs extra : List (Nat × Nat)) (neq : u ≠ v) :
    f u ≠ f v ∧ (pairInList (f u, f v) (xs.map (Prod.map f f)) = true ↔
      pairInList (u,v) xs = true) ∧ (pairInList (u,v) xs = true →
      pairInList (f u,f v) (extra ++ xs.map (Prod.map f f)) = true) := by
  have reflMem : (f u, f v) ∈ xs.map (Prod.map f f) ↔ (u,v) ∈ xs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩, mem, eqn⟩
      obtain ⟨ha,hb⟩ := Prod.mk.inj eqn
      simpa [inj a u ha, inj b v hb] using mem
    · intro mem
      exact ⟨(u,v), mem, rfl⟩
  simp only [pair_membership, List.mem_append]
  exact ⟨fun eqn => neq (inj _ _ eqn), reflMem, fun mem => Or.inr (reflMem.mpr mem)⟩

-- OWE-4468
theorem five_divides_square_root (n : Nat) (h : (n*n)%5 = 0) : n%5 = 0 := by
  have residues : ∀ r : Fin 5, (r.val*r.val)%5 = 0 → r.val = 0 := by decide
  apply residues ⟨n%5, Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h

theorem no_rational_square_five (q : Nat) : ∀ p : Nat, 0 < q → p*p ≠ 5*(q*q) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro p hq eqn
    have hp0 := five_divides_square_root p (by rw [eqn]; simp)
    let a := p/5
    have hp : p = 5*a := by dsimp [a]; omega
    have reduced : 5*(a*a) = q*q := by
      rw [hp] at eqn
      simp only [Nat.mul_assoc, Nat.mul_left_comm a 5] at eqn
      omega
    have hq0 := five_divides_square_root q (by rw [← reduced]; simp)
    let b := q/5
    have qb : q = 5*b := by dsimp [b]; omega
    rw [qb] at reduced
    simp only [Nat.mul_assoc, Nat.mul_left_comm b 5] at reduced
    exact ih b (by dsimp [b]; omega) a (by dsimp [b]; omega) (by omega)

theorem import_boundary : type_of% @ds_qm072_073_090_and_fq_import_boundary_certificates :=
  ds_qm072_073_090_and_fq_import_boundary_certificates

-- OWE-4471
theorem dynamics : type_of% @ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality :=
  @ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality

theorem conjugation_trace (U A V : Mat2Int) (inverse : V.mul U = ⟨1,0,0,1⟩) :
    ((U.mul A).mul V).trace = A.trace := by
  have cyclic := (dynamics (U.mul A) V A 1 0 0 (by decide)).2.2.1
  have assoc := (dynamics V U A 1 0 0 (by decide)).1
  rw [cyclic, ← assoc, inverse]
  cases A
  simp [Mat2Int.mul, Mat2Int.trace]

-- OWE-4767
-- Global phase cancels in each Kraus outer product, so use iY in place of Y.
def pauliI : List Int := [1,0,0,1]
def pauliX : List Int := [0,1,1,0]
def realY : List Int := [0,1,-1,0]
def pauliZ : List Int := [1,0,0,-1]
def diagFour (a b c d : Int) : List Int := [a,0,0,0, 0,b,0,0, 0,0,c,0, 0,0,0,d]

-- Per channel, the common positive weight denominator and the integer weighted operators.
def channelTerms : List (Nat × List (Nat × List Int)) := [
  (1,[(1,pauliI)]), (3,[(2,pauliI),(1,pauliX)]), (4,[(3,pauliI),(1,pauliZ)]),
  (3,[(2,pauliI),(1,realY)]), (12,[(9,pauliI),(1,pauliX),(1,realY),(1,pauliZ)]),
  (28,[(25,pauliI),(1,pauliX),(1,realY),(1,pauliZ)]),
  (1,[(1,[1,0,0,0]),(1,[0,0,0,1])]),
  (1,[(1,diagFour 1 0 0 1),(1,diagFour 0 1 1 0)])]

def choiRank (terms : List (Nat × List Int)) : Nat :=
  let places := List.range terms.head!.2.length
  let rows := places.map fun i => places.map fun j =>
    (terms.map fun (a,v) => (a:Int)*v[i]!*v[j]!).sum
  echelonRank rows places

def fourSquareWitness (n : Nat) : List Nat :=
  match n with
  | 1 => [1] | 3 => [1,1,1] | 4 => [2] | 6 => [2,1,1] | 12 => [2,2,2]
  | 108 => [10,2,2] | 28 => [5,1,1,1] | 700 => [26,4,2,2]
  | _ => []

theorem eight_kraus_censuses :
    channelTerms.map (fun c => choiRank c.2) = [1,2,2,2,4,4,2,2] ∧
    channelTerms.all (fun (b,terms) => b > 0 && terms.all (fun (a,_) =>
      let w := fourSquareWitness (a*b)
      w.length ≤ 4 && (w.map fun u => u*u).sum == a*b)) = true := by decide +kernel

theorem split_weight_outer (a b : Nat) (w : List Nat) (split : (w.map fun u => u*u).sum = a*b)
    (entry : Int) : (((w.map fun u => u*u).sum : Nat) : Int) * entry = (a:Int)*b*entry := by
  rw [split, Int.natCast_mul]

end Reasoning.GradeTwo.QuantumReadouts
