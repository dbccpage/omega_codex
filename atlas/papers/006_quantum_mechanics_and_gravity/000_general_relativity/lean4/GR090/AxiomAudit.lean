import GR090.CochainHolonomy
import GR090.ReggeGaussBonnet
import GR090.L1CausalLattice
import GR090.ConstraintClosure
import GR090.TensorSign

/-! Axiom census (mechanically generated declaration list, PR #1529
carrier repair): `#print axioms` for EVERY theorem in the five
GR090 modules, plus every `def`/`abbrev`/`structure` declaration.
Expected: no axioms, or only the standard `propext` /
`Classical.choice` / `Quot.sound`.  Any `sorryAx` is a failure. -/

-- GR090.CochainHolonomy: 45 theorems
#print axioms GR090.CochainHolonomy.fin3_cases
#print axioms GR090.CochainHolonomy.fin4_cases
#print axioms GR090.CochainHolonomy.d1_d0_zero
#print axioms GR090.CochainHolonomy.holonomy_gauge_invariant
#print axioms GR090.CochainHolonomy.exact_holonomy_zero
#print axioms GR090.CochainHolonomy.zero_holonomy_exact
#print axioms GR090.CochainHolonomy.ker_d0T_triangle
#print axioms GR090.CochainHolonomy.dual_witness_bound
#print axioms GR090.CochainHolonomy.dual_bound_zero_on_exact
#print axioms GR090.CochainHolonomy.triangle_stickiness_witness
#print axioms GR090.CochainHolonomy.repair_cost_lower_bound
#print axioms GR090.CochainHolonomy.repair_cost_attained
#print axioms GR090.CochainHolonomy.triangle_repair_cost_exact
#print axioms GR090.CochainHolonomy.triangle_ones_repair_cost_three
#print axioms GR090.CochainHolonomy.gaugeEquiv_refl
#print axioms GR090.CochainHolonomy.gaugeEquiv_symm
#print axioms GR090.CochainHolonomy.gaugeEquiv_trans
#print axioms GR090.CochainHolonomy.holonomy_eq_of_gaugeEquiv
#print axioms GR090.CochainHolonomy.curvatureBar_mk
#print axioms GR090.CochainHolonomy.isFlat_iff_of_gaugeEquiv
#print axioms GR090.CochainHolonomy.isFlat_iff_exact
#print axioms GR090.CochainHolonomy.isFlat_iff_gaugeEquiv_zero
#print axioms GR090.CochainHolonomy.gaugeEquiv_of_holonomy_eq
#print axioms GR090.CochainHolonomy.curvatureBar_injective
#print axioms GR090.CochainHolonomy.curvatureBar_surjective
#print axioms GR090.CochainHolonomy.curvatureBar_bijective
#print axioms GR090.CochainHolonomy.repair_cost_gauge_invariant
#print axioms GR090.CochainHolonomy.curvatureBar_eq_zero_iff
#print axioms GR090.CochainHolonomy.d0Cycle_cycleSum_zero
#print axioms GR090.CochainHolonomy.gaugeEquivCycle_refl
#print axioms GR090.CochainHolonomy.gaugeEquivCycle_symm
#print axioms GR090.CochainHolonomy.gaugeEquivCycle_trans
#print axioms GR090.CochainHolonomy.cycleSum_eq_of_gaugeEquivCycle
#print axioms GR090.CochainHolonomy.curvatureBarCycle_mk
#print axioms GR090.CochainHolonomy.curvatureBarCycle_eq_zero
#print axioms GR090.CochainHolonomy.exact_isFlatCycle
#print axioms GR090.CochainHolonomy.cycleWitness_flat
#print axioms GR090.CochainHolonomy.cycleWitness_not_exact
#print axioms GR090.CochainHolonomy.cycleWitness_class_ne_zero
#print axioms GR090.CochainHolonomy.flat_not_exact_unfilled_cycle
#print axioms GR090.CochainHolonomy.exact_sequence_pointed
#print axioms GR090.CochainHolonomy.triangle_exact_sequence
#print axioms GR090.CochainHolonomy.cycle_exact_sequence
#print axioms GR090.CochainHolonomy.legacy_holonomy_zero_not_exact
#print axioms GR090.CochainHolonomy.legacy_restriction_not_injective
-- GR090.CochainHolonomy: 26 defs/abbrevs/structures
#print axioms GR090.CochainHolonomy.C0
#print axioms GR090.CochainHolonomy.C1
#print axioms GR090.CochainHolonomy.C0Cycle
#print axioms GR090.CochainHolonomy.C1Cycle
#print axioms GR090.CochainHolonomy.d0
#print axioms GR090.CochainHolonomy.holonomy
#print axioms GR090.CochainHolonomy.l1
#print axioms GR090.CochainHolonomy.GaugeEquiv
#print axioms GR090.CochainHolonomy.gaugeSetoid
#print axioms GR090.CochainHolonomy.curvatureBar
#print axioms GR090.CochainHolonomy.IsFlat
#print axioms GR090.CochainHolonomy.d0Cycle
#print axioms GR090.CochainHolonomy.cycleSum
#print axioms GR090.CochainHolonomy.GaugeEquivCycle
#print axioms GR090.CochainHolonomy.gaugeSetoidCycle
#print axioms GR090.CochainHolonomy.curvatureCycle
#print axioms GR090.CochainHolonomy.IsFlatCycle
#print axioms GR090.CochainHolonomy.curvatureBarCycle
#print axioms GR090.CochainHolonomy.cycleWitness
#print axioms GR090.CochainHolonomy.FlatClass
#print axioms GR090.CochainHolonomy.flatClassIncl
#print axioms GR090.CochainHolonomy.CurvatureImage
#print axioms GR090.CochainHolonomy.curvatureToImage
#print axioms GR090.CochainHolonomy.legacyD0
#print axioms GR090.CochainHolonomy.legacyHolonomy
#print axioms GR090.CochainHolonomy.legacyWitness

-- GR090.ReggeGaussBonnet: 8 theorems
#print axioms GR090.ReggeGaussBonnet.flat_vertex_deficit_zero
#print axioms GR090.ReggeGaussBonnet.six_equilateral_flat
#print axioms GR090.ReggeGaussBonnet.total_deficit_eq
#print axioms GR090.ReggeGaussBonnet.gauss_bonnet_counting
#print axioms GR090.ReggeGaussBonnet.tetrahedron_total
#print axioms GR090.ReggeGaussBonnet.octahedron_total
#print axioms GR090.ReggeGaussBonnet.icosahedron_total
#print axioms GR090.ReggeGaussBonnet.curvature_deficit_decoupled
-- GR090.ReggeGaussBonnet: 1 defs/abbrevs/structures
#print axioms GR090.ReggeGaussBonnet.deficit

-- GR090.L1CausalLattice: 6 theorems
#print axioms GR090.L1CausalLattice.causal_refl
#print axioms GR090.L1CausalLattice.causal_antisymm
#print axioms GR090.L1CausalLattice.causal_trans
#print axioms GR090.L1CausalLattice.dilate_preserves
#print axioms GR090.L1CausalLattice.diamondCount_succ
#print axioms GR090.L1CausalLattice.diamond_ratio_bounds
-- GR090.L1CausalLattice: 4 defs/abbrevs/structures
#print axioms GR090.L1CausalLattice.Pt
#print axioms GR090.L1CausalLattice.causalLE
#print axioms GR090.L1CausalLattice.dilate
#print axioms GR090.L1CausalLattice.diamondCount

-- GR090.ConstraintClosure: 6 theorems
#print axioms GR090.ConstraintClosure.self_bracket_zero_of_antisymm
#print axioms GR090.ConstraintClosure.closure_under_combination
#print axioms GR090.ConstraintClosure.dirac_1x1_singular
#print axioms GR090.ConstraintClosure.dirac_3x3_det_zero
#print axioms GR090.ConstraintClosure.dirac_pair_invertible
#print axioms GR090.ConstraintClosure.antisymm_not_jacobi_witness
-- GR090.ConstraintClosure: 1 defs/abbrevs/structures
#print axioms GR090.ConstraintClosure.bracketCoord

-- GR090.TensorSign: 3 theorems
#print axioms GR090.TensorSign.graded_d_squared_zero
#print axioms GR090.TensorSign.unsigned_d_squared_two
#print axioms GR090.TensorSign.unsigned_not_nilpotent
-- GR090.TensorSign: 1 defs/abbrevs/structures
#print axioms GR090.TensorSign.dSquaredCoeff

-- TOTAL: 68 theorems + 33 defs/abbrevs/structures = 101 entries
