import C750Purity
import Aleph.«1.2.0.0.16.CoupledRelationalProjectors»

namespace Reasoning.ProjectorSectors

-- OWE-3339

theorem sum_weighted_exps_of_pure : type_of% @FiniteQm.C750.B01.sum_weighted_exps_of_pure :=
  @FiniteQm.C750.B01.sum_weighted_exps_of_pure

theorem gamma_num_of_pure : type_of% @FiniteQm.C750.B01.gamma_num_of_pure :=
  @FiniteQm.C750.B01.gamma_num_of_pure

theorem gamma_vanishing_of_pure : type_of% @FiniteQm.C750.B01.Purity.gamma_vanishing_of_pure :=
  @FiniteQm.C750.B01.Purity.gamma_vanishing_of_pure

theorem purity_dichotomy_vanishing : type_of% @FiniteQm.C750.B01.Purity.purity_dichotomy_vanishing :=
  @FiniteQm.C750.B01.Purity.purity_dichotomy_vanishing

-- OWE-3340

theorem stage2_d2_collision_tagging_and_swap_projectors_eq : type_of% @CoupledRelationalProjectors.stage2_d2_collision_tagging_and_swap_projectors_eq :=
  @CoupledRelationalProjectors.stage2_d2_collision_tagging_and_swap_projectors_eq

-- OWE-3341

theorem stage4_d3_swap_commutator_and_cyclotomic_w0_eq : type_of% @CoupledRelationalProjectors.stage4_d3_swap_commutator_and_cyclotomic_w0_eq :=
  @CoupledRelationalProjectors.stage4_d3_swap_commutator_and_cyclotomic_w0_eq

-- OWE-3342

theorem stage5_graph_and_holonomy_eq : type_of% @CoupledRelationalProjectors.stage5_graph_and_holonomy_eq :=
  @CoupledRelationalProjectors.stage5_graph_and_holonomy_eq

theorem stage5_projector_and_commutator_eq : type_of% @CoupledRelationalProjectors.stage5_projector_and_commutator_eq :=
  @CoupledRelationalProjectors.stage5_projector_and_commutator_eq

/-- The two triangular faces and the three rungs on vertices 0 through 5. -/
def triangleEdges : List (Nat × Nat) := [(0,1), (1,2), (2,0), (3,4), (4,5), (5,3)]

/-- Count connected, cycle-free edge subsets. Inclusion merges two distinct
components. At a leaf all six vertices must have the same component label. -/
def countTrees : List (Nat × Nat) → List Nat → Nat
  | [], labels => if labels.all (· == labels[0]!) then 1 else 0
  | (u,v) :: es, labels =>
    let a := labels[u]!
    let b := labels[v]!
    countTrees es labels +
      if a == b then 0 else countTrees es (labels.map fun i => if i == b then a else i)

theorem prism_tree_count :
    countTrees (triangleEdges ++ [(0,3), (1,4), (2,5)]) (List.range 6) = 75 := by decide

theorem prism_without_rungs : countTrees triangleEdges (List.range 6) = 0 := by decide

-- OWE-3343

theorem stage6_d3_x_d3_five_sector_ranks_and_rational_involution : type_of% @CoupledRelationalProjectors.stage6_d3_x_d3_five_sector_ranks_and_rational_involution :=
  @CoupledRelationalProjectors.stage6_d3_x_d3_five_sector_ranks_and_rational_involution

-- OWE-3344

theorem stage7_binomial_ranks_eq : type_of% @CoupledRelationalProjectors.stage7_binomial_ranks_eq :=
  @CoupledRelationalProjectors.stage7_binomial_ranks_eq

theorem stage7_schur_weyl_ranks_eq : type_of% @CoupledRelationalProjectors.stage7_schur_weyl_ranks_eq :=
  @CoupledRelationalProjectors.stage7_schur_weyl_ranks_eq

theorem stage7_levi_civita_pin_eq : type_of% @CoupledRelationalProjectors.stage7_levi_civita_pin_eq :=
  @CoupledRelationalProjectors.stage7_levi_civita_pin_eq

-- OWE-3345

theorem stage7_w000_r3_split_pin_eq : type_of% @CoupledRelationalProjectors.stage7_w000_r3_split_pin_eq :=
  @CoupledRelationalProjectors.stage7_w000_r3_split_pin_eq

theorem stage7_pigeonhole_pin_eq : type_of% @CoupledRelationalProjectors.stage7_pigeonhole_pin_eq :=
  @CoupledRelationalProjectors.stage7_pigeonhole_pin_eq

end Reasoning.ProjectorSectors
