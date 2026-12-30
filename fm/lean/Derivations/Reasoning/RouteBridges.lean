import Aleph.Sciences.Quantum.DerivationDagQMClosure
import Tfqm.CoupledRelationalProjectors
import Reasoning.GradeOne.FiniteGraphs

namespace Reasoning.GradeTwo.RouteBridges

open QuantumMechanics.DerivationDagQMClosure

-- OWE-4406
theorem stage1_survivor_tower_and_retraction_eq : type_of% @CoupledRelationalProjectors.stage1_survivor_tower_and_retraction_eq :=
  @CoupledRelationalProjectors.stage1_survivor_tower_and_retraction_eq

-- OWE-4407
theorem stage3_diamond_coboundary_vs_chord_holonomy_eq : type_of% @CoupledRelationalProjectors.stage3_diamond_coboundary_vs_chord_holonomy_eq :=
  @CoupledRelationalProjectors.stage3_diamond_coboundary_vs_chord_holonomy_eq

-- OWE-4408
theorem pg_root_coproduct_inert_diamond_and_six_operation_separation : type_of% @QuantumMechanics.DerivationDagQMClosure.pg_root_coproduct_inert_diamond_and_six_operation_separation :=
  @QuantumMechanics.DerivationDagQMClosure.pg_root_coproduct_inert_diamond_and_six_operation_separation

-- OWE-4409
theorem l1_observer_h1_h5_cochain_flatness_and_wdp_window_mass_realification : type_of% @QuantumMechanics.DerivationDagQMClosure.l1_observer_h1_h5_cochain_flatness_and_wdp_window_mass_realification :=
 by
  intro x a b c d p
  refine ⟨by decide, ⟨by omega, by omega⟩, by decide, ?_, by omega⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by omega, by omega⟩

-- OWE-4410
theorem gp_and_l1_imported_field_circle_dilation_and_time_interpolation_boundaries : type_of% @QuantumMechanics.DerivationDagQMClosure.gp_and_l1_imported_field_circle_dilation_and_time_interpolation_boundaries :=
  @QuantumMechanics.DerivationDagQMClosure.gp_and_l1_imported_field_circle_dilation_and_time_interpolation_boundaries

-- OWE-4412
theorem pg_collapse_barrier_protected_questions_and_l1_kkt_trace_embed : type_of% @QuantumMechanics.DerivationDagQMClosure.pg_collapse_barrier_protected_questions_and_l1_kkt_trace_embed :=
  @QuantumMechanics.DerivationDagQMClosure.pg_collapse_barrier_protected_questions_and_l1_kkt_trace_embed

-- OWE-4413
theorem l1_qm020_thm5_thm7_and_qm121_ladder_rungs_2_to_6_separation : type_of% @QuantumMechanics.DerivationDagQMClosure.l1_qm020_thm5_thm7_and_qm121_ladder_rungs_2_to_6_separation :=
  @QuantumMechanics.DerivationDagQMClosure.l1_qm020_thm5_thm7_and_qm121_ladder_rungs_2_to_6_separation

-- OWE-4414
theorem fq_impl_wdp_amplitude_realification_pairing_and_gauss_matrix_algebra : type_of% @QuantumMechanics.DerivationDagQMClosure.fq_impl_wdp_amplitude_realification_pairing_and_gauss_matrix_algebra :=
  @QuantumMechanics.DerivationDagQMClosure.fq_impl_wdp_amplitude_realification_pairing_and_gauss_matrix_algebra

-- OWE-4415
theorem ds_qm030_032_graded_pathsum_overcount_transfer_and_feynman_shadow : type_of% @QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_graded_pathsum_overcount_transfer_and_feynman_shadow :=
  @QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_graded_pathsum_overcount_transfer_and_feynman_shadow

-- OWE-4416
theorem ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning : type_of% @QuantumMechanics.DerivationDagQMClosure.ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning :=
  @QuantumMechanics.DerivationDagQMClosure.ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning

-- OWE-4417
theorem ds_qm081_082_090_093_stochastic_contraction_channel_shadow_firewall_and_cochain : type_of% @QuantumMechanics.DerivationDagQMClosure.ds_qm081_082_090_093_stochastic_contraction_channel_shadow_firewall_and_cochain :=
  @QuantumMechanics.DerivationDagQMClosure.ds_qm081_082_090_093_stochastic_contraction_channel_shadow_firewall_and_cochain

-- OWE-4418
theorem pg_to_sn_and_wdp_route_chain_composition : type_of% @QuantumMechanics.DerivationDagQMClosure.pg_to_sn_and_wdp_route_chain_composition :=
  @QuantumMechanics.DerivationDagQMClosure.pg_to_sn_and_wdp_route_chain_composition

-- OWE-4419
theorem l1_to_l2_and_cross_fragment_route_composition : type_of% @QuantumMechanics.DerivationDagQMClosure.l1_to_l2_and_cross_fragment_route_composition :=
  @QuantumMechanics.DerivationDagQMClosure.l1_to_l2_and_cross_fragment_route_composition

-- OWE-4421
theorem conditional_route_bridges_pg_l1_fq_ds_sixteen_route_closure : type_of% @QuantumMechanics.DerivationDagQMClosure.conditional_route_bridges_pg_l1_fq_ds_sixteen_route_closure :=
  @QuantumMechanics.DerivationDagQMClosure.conditional_route_bridges_pg_l1_fq_ds_sixteen_route_closure

-- OWE-4423
theorem l1_qm020_c10_branch_pinching_and_residual_sector_orbit_closure : type_of% @QuantumMechanics.DerivationDagQMClosure.l1_qm020_c10_branch_pinching_and_residual_sector_orbit_closure :=
 by
  intro d₀ d₁ b c w₀ w₁ w₂ w₃ m
  refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by decide, by decide⟩, ?_, by omega⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  omega

theorem diamond_trees_and_gradients (a b c d : Int) :
    Reasoning.GradeOne.FiniteGraphs.spanningTrees 4 Reasoning.GradeOne.FiniteGraphs.diamond = 8 ∧
    (b-a)+(c-b)-(c-a) = 0 ∧ (d-b)-(d-c)-(c-b) = 0 := by
  exact ⟨Reasoning.GradeOne.FiniteGraphs.diamond_trees, by omega, by omega⟩

theorem tagged_channels_disjoint {D S : Type} (d : D) (s : S) :
    (Sum.inl d : D ⊕ S) ≠ .inr s := by intro h; cases h

def J : Mat2Int := ⟨0,-1,1,0⟩
def X : Mat2Int := ⟨0,1,1,0⟩
def Z : Mat2Int := diagMat2 1 (-1)
def trace (a : Mat2Int) := a.m00 + a.m11
def conjugate (u a : Mat2Int) := (u.mul a).mul u
def pinch (a : Mat2Int) := diagMat2 a.m00 a.m11

theorem complex_commutant (a : Mat2Int) :
    a.mul J = J.mul a ↔ a.m00 = a.m11 ∧ a.m01 = -a.m10 := by
  cases a
  simp only [Mat2Int.mul, J, Mat2Int.mk.injEq, Int.mul_zero, Int.zero_mul,
    Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.zero_add, Int.add_zero]
  constructor
  · rintro ⟨h₁,h₂,_,_⟩
    exact ⟨by omega, h₁⟩
  · rintro ⟨ha,hb⟩
    exact ⟨hb, by omega, by omega, by omega⟩

/-- Entries of AJ and JA for the same J over any commutative ring. -/
theorem scalar_commutant {R : Type} [Lean.Grind.CommRing R] (a b c d : R) :
    ((b, -a, d, -c) = (-c, -d, a, b)) ↔ a = d ∧ b = -c := by
  constructor
  · intro h
    exact ⟨(congrArg (fun x : R × R × R × R => x.2.2.1) h).symm,
      congrArg (fun x : R × R × R × R => x.1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

-- A reversible dilation with the ancilla initialized at zero is a permutation
-- of the four ordered pairs whose outputs at inputs 00 and 10 have system bit zero.
def resetDilations := ((List.range 4).flatMap fun a =>
    (List.range 4).flatMap fun b => (List.range 4).flatMap fun c =>
      (List.range 4).map fun d => [a,b,c,d]).filter fun p =>
        p.Nodup && p[0]! < 2 && p[2]! < 2

theorem four_reset_dilations : resetDilations.length = 4 := by decide

theorem gaussian_swap_roots :
    ∀ s ∈ ([-1,1] : List Int),
      let a := ((1,s) : Int × Int)
      let b := ((1,-s) : Int × Int)
      gAdd (gMul a a) (gMul b b) = (0,0) ∧
      gAdd (gMul a b) (gMul b a) = (4,0) := by decide

open Lean.Grind

/-- Determinant obstruction for a square equal to the swap over an ordered
    commutative ring. The four hypotheses are precisely the entries of B²=X. -/
theorem swap_has_no_ordered_square_root {R : Type} [Lean.Grind.CommRing R]
    [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (a b c d : R) (h₀ : a*a + b*c = 0) (h₁ : a*b + b*d = 1)
    (h₂ : c*a + d*c = 1) (h₃ : c*b + d*d = 0) : False := by
  have determinant : (a*d-b*c)^2 =
      (a*a+b*c)*(c*b+d*d) - (a*b+b*d)*(c*a+d*c) := by
    simp only [Semiring.pow_two, Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
      Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg,
      Semiring.mul_assoc, CommSemiring.mul_comm, CommSemiring.mul_left_comm]
    letI : Std.Associative (α := R) (· + ·) := ⟨Semiring.add_assoc⟩
    letI : Std.Commutative (α := R) (· + ·) := ⟨Semiring.add_comm⟩
    symm
    let u := a*(a*(b*c))
    let v := b*(c*(d*d))
    let z := a*(a*(d*d)) + -(a*(b*(c*d))) + (-(a*(b*(c*d))) + b*(b*(c*c)))
    calc _ = (u + -u) + ((v + -v) + z) := by dsimp [u,v,z]; ac_rfl
         _ = _ := by rw [AddCommGroup.add_neg_cancel, AddCommGroup.add_neg_cancel,
                         AddCommMonoid.zero_add, AddCommMonoid.zero_add]
  rw [h₀,h₁,h₂,h₃] at determinant
  let t := a*d-b*c
  have impossible (h : 0 ≤ t^2) : False := by
    change 0 ≤ (a*d-b*c)^2 at h
    rw [determinant, Semiring.zero_mul, Semiring.one_mul] at h
    exact (Std.lt_iff_le_and_not_ge.mp (OrderedRing.zero_lt_one (R := R))).2
      (OrderedAdd.sub_nonneg_iff.mp h)
  have nz : t ≠ 0 := by
    intro hz
    apply impossible
    rw [hz, Semiring.pow_two, Semiring.zero_mul]
    exact Std.le_refl _
  apply impossible
  rw [Semiring.pow_two]
  rcases Std.le_total (a := 0) (b := t) with h | h
  · have pos : 0 < t := Std.lt_iff_le_and_not_ge.mpr ⟨h, fun h' => nz (Std.le_antisymm h' h)⟩
    exact Std.le_of_lt (OrderedRing.mul_pos pos pos)
  · have neg : t < 0 := Std.lt_iff_le_and_not_ge.mpr ⟨h, fun h' => nz (Std.le_antisymm h h')⟩
    exact Std.le_of_lt (OrderedRing.mul_pos_of_neg_of_neg neg neg)

-- Fin n × Fin n indexes the matrix units. Each Gaussian coefficient has two
-- independent integer coordinates.
def matrixUnits (n : Nat) := (List.finRange n).flatMap fun i =>
  (List.finRange n).map fun j => (i,j)

theorem gaussian_coordinates (n : Nat) :
    (matrixUnits n).length = n*n ∧
    ((matrixUnits n).flatMap (fun ij => [(ij,false),(ij,true)])).length = 2*(n*n) := by
  have count : (matrixUnits n).length = n*n := by
    simp [matrixUnits, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  exact ⟨count, by simp [List.length_flatMap, List.map_const', List.sum_replicate_nat, count, Nat.mul_comm]⟩

def coordinates {n : Nat} (a : Fin n → Fin n → Int × Int) (i j : Fin n) : Bool → Int
  | false => (a i j).1 | true => (a i j).2

def fromCoordinates {n : Nat} (x : Fin n → Fin n → Bool → Int) (i j : Fin n) :=
  (x i j false, x i j true)

theorem coordinate_inverses {n : Nat} (a : Fin n → Fin n → Int × Int)
    (x : Fin n → Fin n → Bool → Int) :
    fromCoordinates (coordinates a) = a ∧ coordinates (fromCoordinates x) = x := by
  constructor
  · rfl
  · funext i j b
    cases b <;> rfl

def entry (a : Mat2Int) : Bool → Bool → Int
  | false, false => a.m00 | false, true => a.m01
  | true, false => a.m10 | true, true => a.m11

theorem graded_paths (a b : Mat2Int) (i j : Bool) :
    entry (a.mul b) i j = entry a i false * entry b false j +
      entry a i true * entry b true j := by cases i <;> cases j <;> rfl

/-- Conjugation by the swap exchanges both indices. The trace is the sum of
the two diagonal entries of the product. -/
def swapped {R : Type} (a : Bool → Bool → R) (i j : Bool) := a (!i) (!j)

def traceProduct {R : Type} [Lean.Grind.CommRing R] (a b : Bool → Bool → R) :=
  (a false false * b false false + a false true * b true false) +
  (a true false * b false true + a true true * b true true)

theorem swap_pictures {R : Type} [Lean.Grind.CommRing R] (rho a : Bool → Bool → R) :
    traceProduct (swapped rho) a = traceProduct rho (swapped a) := by
  simp only [traceProduct, swapped, Bool.not_false, Bool.not_true,
    Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm,
    Lean.Grind.AddCommMonoid.add_left_comm]

theorem pinching_idempotent (a : Mat2Int) : pinch (pinch a) = pinch a := rfl

theorem channel_shadows (a : Mat2Int) :
    pinch (conjugate Z a) = pinch a ∧
    conjugate Z ⟨0,1,1,0⟩ ≠ ⟨0,1,1,0⟩ := by
  simp [pinch, conjugate, Z, diagMat2, Mat2Int.mul]

end Reasoning.GradeTwo.RouteBridges
