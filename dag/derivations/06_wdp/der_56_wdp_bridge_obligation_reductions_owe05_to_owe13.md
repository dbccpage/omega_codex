---
id: "DER-56"
code: "WDP-BRIDGE-OBLIGATION-REDUCTIONS-OWE05-TO-OWE13"
title: "wdp_bridge_obligation_reductions_owe05_to_owe13"
stage: "06_wdp"
status: "DERIVED"
uuid: "46d620bf-2949-53b5-a3f8-a6f689bcccfd"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-25"
  - "DER-26"
  - "DER-27"
  - "DER-28"
  - "DER-29"
  - "DER-30"
children:
  - "OWE-05"
  - "OWE-06"
  - "OWE-07"
  - "OWE-08"
  - "OWE-09"
  - "OWE-10"
  - "OWE-12"
  - "OWE-13"
  - "DER-58"
  - "DER-67"
ledger_rows:
  - "N00"
  - "N01"
  - "N02"
  - "N10"
  - "N12"
  - "N17"
  - "N19"
  - "N20"
  - "N21"
  - "N22"
  - "N23"
  - "N25"
  - "N26"
  - "N29"
  - "OQ-07"
  - "OQ-08"
  - "RT-11"
lean_module: "WitnessedDifference.BridgeObligationReductions"
lean_theorems:
  - "rank_le_two"
  - "rank_eq_two"
  - "endToEnd_five"
  - "control_only_not_discharged"
  - "endToEnd_iff_controls_and_no_control"
  - "not_endToEnd_of_not_discharged"
  - "bool_and_iff"
  - "pairDefect_preserves_and_reflects"
  - "pairDefect_forgets_orientation"
  - "internal_fixed_point_cannot_acquire_witness"
  - "two_state_autonomous_orbit_exhausted_by_step_two"
  - "untagged_length_allocation_acquires_witness_vs_dedup_obstruction"
  - "endogenous_fresh_witness_iff_escapes_prefix"
  - "self_triggering_guard_invocation_vs_passive_idle_obstruction"
  - "two_step_irreflexivity_uniquely_forces_sheet_flip"
  - "base_intertwining_lift_characterization_and_uniqueness"
  - "base_projection_indistinguishable_across_all_16_lifts"
  - "disjoint_three_slot_probes_plus_anchor_threshold"
  - "disjoint_probe_and_anchor_uniquely_forces_ten_vs_overlapping_sub10"
  - "two_orbit_cycle_calibration_uniquely_fixes_weights"
  - "two_orbit_positive_and_length_proportional_calibration_iff"
  - "collinear_cycle_incidences_underdetermine_orbit_weights"
  - "non_transitive_orbit_ratio_flips_l1_repair_minimizer"
  - "multi_locus_view_bounded_iff_all_singleton_loci"
  - "positive_cost_budget_compensation_iff"
  - "fixed_distance_exceeds_horizon_without_rewiring"
  - "shortcut_edge_repair_restores_radius_one_visibility"
  - "indexed_periodic_landmark_restores_fixed_radius_separation"
  - "uniform_unindexed_mutation_preserves_interior_collision"
  - "quotient_target_retention_within_bounded_memory"
  - "sliding_window_memory_retention_and_full_history_shortfall"
  - "bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction"
  - "indexed_unit_relation_and_profile_irrefl_obstruction"
  - "pair_quotient_fin3_uniqueness_vs_single_bool_surjection_obstruction"
  - "triangle_cochain_window_sign_characterization_vs_unsigned_obstruction"
  - "dyadic_projective_step_fiber_dichotomy_and_selection"
  - "projective_tower_truncation_cannot_separate_subgrid_shifts"
  - "simplicial_dimension_carrier_threshold_vs_two_point_obstruction"
rust_oracle: "code/rust/src/wdp/chapters/ch21_open_obligations.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-56: Constructive Five-Obligation Ledger Algebra and Minimal-Premise Reductions for OWE-05 through OWE-10, OWE-12, and OWE-13

- **Statement** Ports the five-obligation ledger (`Open`, `ControlOnly`, `Discharged`) and derives minimal-premise reductions and explicit obstruction boundaries for Layer-6 bridge obligations `OWE-05`–`OWE-10`, `OWE-12`, and `OWE-13`: bipartite `Bool` mark separation (`D2` / `S2Bool`) vs. `Unit` singleton collapse; `Fin 3` triangle coboundary sign `(1, 1, -1)` vs. unsigned `(1, 1, 1)`; `k >= 3` disjoint 3-slot probes plus anchor forcing `10` slots vs. overlapping 6-slot collisions; independent two-orbit cycle calibration vs. collinear underdetermination; and dyadic `N -> 2N` lift resolution vs. level-`N` truncation collapse.
- **Holds On (Terms)** `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`, and finite discrete types in `WitnessedDifference.BridgeObligationReductions`.
- **Discharges / Extends** Fed by `DER-25`–`DER-30`; structures conditional reductions toward `OWE-05`–`OWE-10`, `OWE-12`, `OWE-13` and feeds `DER-58`, `DER-67`, and [`cochain_discipline_and_failed_routes.md`](cochain_discipline_and_failed_routes.md).
- **Counterexamples / Excluded Scope** Does not unconditionally discharge `OWE-05`–`OWE-16` or supply physical/continuum extensions beyond the declared finite carrier models.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/AnomalonCosmos/WitnessedDifference/BridgeObligationReductions.lean) · [Rust chapter oracle](../../../code/rust/wdp/chapters/ch21_open_obligations.rs) · [Lean receipt](evidence/lean_receipts/wdp_bridge_obligation_reductions_verification.json) · [Cochain discipline & failed routes](cochain_discipline_and_failed_routes.md)

countermodel: (1) On `Unit`, every indexed binary relation family `R : I -> Unit -> Unit -> Bool` and observable difference channel fails irreflexive inhabitedness (`indexed_unit_relation_and_profile_irrefl_obstruction`); (2) on `(v0->v1, v1->v2, v0->v2)`, unsigned face weights `(1, 1, 1)` give `d1(d0 v) = 2*(v2 - v0) != 0` at `(0, 0, 1)`; (3) overlapping probes fit in `n < 10` slots (`n = 6`) by sharing slots; (4) collinear cycle incidences `(1, 2)` and `(2, 4)` leave `(w1 + 2t, w2 - t)` free; (5) level-`N` truncation `x % N` collides `a` and `a + N`.

obstructs: Splitting a `1`-element `Unit` carrier by multi-channel differences, building a flat cochain quotient with unsigned `(1, 1, 1)` face weights on `(v0->v1, v1->v2, v0->v2)`, packing 3 independent 3-slot probes + anchor into `< 10` slots, fixing orbit weights from collinear cycles, or separating subgrid shifts `a` vs `a + N` through `x % N`.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-56` (`WDP-BRIDGE-OBLIGATION-REDUCTIONS-OWE05-TO-OWE13`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/WitnessedDifference/BridgeObligationReductions.lean, ports the five-obligation status ledger (Status: Open, ControlOnly, Discharged; rank_le_two, rank_eq_two, endToEnd_five, control_only_not_discharged, endToEnd_iff_controls_and_no_control, not_endToEnd_of_not_discharged, bool_and_iff, pairDefect_preserves_and_reflects, pairDefect_forgets_orientation) and establishes formal minimal-premise reductions and obstruction boundaries for all eight Layer-6 open bridge obligations: (1) OWE-07 reductions and obstructions showing that autonomous internal iteration at a fixed point produces constant observations, that on a 2-state carrier Bool every autonomous deterministic orbit repeats by step 2, that on any non-empty homogeneous carrier List Nat (1 <= data.length) fresh-length slot allocation untaggedReflStep increments carrier cardinality and emits an irreflexive off-diagonal pair (data.length - 1, data.length) without any 2-constructor (tok vs. receipt) tag split whereas reusing the refused token index collapses to (t, t) under tag erasure and idempotent deduplication stays stuck at cardinality 1, that prefix-escaping witness acquisition acquiresFreshAt fails at step 2 under any period-2 involution whereas cyclic stepFin3 on Fin 3 autonomously acquires fresh witnesses at both steps 1 and 2 before closing at step 3, and that internal imbalance-guarded execution endogenousRun halts at equilibrium (guard s = false) and autonomously advances k steps to s + k under belowTargetGuard (s + k) whereas externalSchedRun stays stuck at s0 under an all-false external schedule (internal_fixed_point_cannot_acquire_witness, two_state_autonomous_orbit_exhausted_by_step_two, untagged_length_allocation_acquires_witness_vs_dedup_obstruction, endogenous_fresh_witness_iff_escapes_prefix, self_triggering_guard_invocation_vs_passive_idle_obstruction); (2) OWE-08 reductions and obstructions classifying all 16 base-intertwining lifts liftFromBits on Bool x Bool (showing 2-step irreflexivity holds iff fFT = !fFF and fTF = !fFF and fTT = fFF, anchor normalization fFF = false uniquely selects step4Sheet, and all 16 lifts produce identical visible base projections at every horizon n), and showing that k >= 3 disjoint probes of minimal 1-stick size s >= 3 plus a >= 1 anchor slot satisfies k*s + a <= 10 iff (k, s, a) = (3, 3, 1) whereas single-probe (n = 3) or stride-1 overlapping probes (n = 6) fit in n < 10 slots (two_step_irreflexivity_uniquely_forces_sheet_flip, base_intertwining_lift_characterization_and_uniqueness, base_projection_indistinguishable_across_all_16_lifts, disjoint_three_slot_probes_plus_anchor_threshold, disjoint_probe_and_anchor_uniquely_forces_ten_vs_overlapping_sub10); (3) OWE-09 reductions and obstructions showing that fundamental-cycle calibration on incidences (1, 1) and (2, 1) uniquely fixes (w1, w2) = (c2 - c1, 2*c1 - c2) with strict positivity 0 < w1, w2 iff c1 < c2 < 2*c1 and uniform weights w1 = w2 = w0 iff cycle costs are length-proportional (c1 = 2*w0, c2 = 3*w0), whereas collinear cycle incidences (1, 2) and (2, 4) leave a 1-parameter shift (w1 + 2*t, w2 - t) free and non-transitive swapEdge23 invariance allows flipping the minimum-cost L1 repair orbit between w1 < w2 and w2 < w1 (two_orbit_cycle_calibration_uniquely_fixes_weights, two_orbit_positive_and_length_proportional_calibration_iff, collinear_cycle_incidences_underdetermine_orbit_weights, non_transitive_orbit_ratio_flips_l1_repair_minimizer); (4) OWE-12 reduction decomposing multi-locus view boundedness into singleton loci and reconciling positive unit costs (cSup, cAdm, cRet, cEv) with event-only admissibility via budget compensation (multi_locus_view_bounded_iff_all_singleton_loci, positive_cost_budget_compensation_iff); (5) OWE-13 reductions and obstructions contrasting fixed-distance horizon collision at dist >= 2*d + 3 and uniform unindexed interior tagging collision at n >= 2*d + 3 against direct shortcut-edge rewiring (distance 1 <= 2*d + 2) and indexed periodic landmark beacons at spacing 0 < s <= 2*d + 2 (which bound nearest-landmark distance by d + 1 and separate all vertices via (i / s, i % s), whereas anonymous periodic beacons collide at i vs. i + s), paired with bounded-memory quotient target retention (qCard <= mCard < 2^k) and w-round sliding-window retention (h % 2^w) vs. positive unquotiented capacity shortfall 1 <= 2^k - mCard (fixed_distance_exceeds_horizon_without_rewiring, shortcut_edge_repair_restores_radius_one_visibility, indexed_periodic_landmark_restores_fixed_radius_separation, uniform_unindexed_mutation_preserves_interior_collision, quotient_target_retention_within_bounded_memory, sliding_window_memory_retention_and_full_history_shortfall); (6) OWE-05 and OWE-06 reductions and obstructions classifying all 16 binary relations on Bool (showing irreflexivity plus off-diagonal inhabitedness holds iff rFF = false, rTT = false, and rFT || rTF, with rTF = false uniquely selecting D2 and rFT = rTF uniquely selecting S2Bool, whereas on the 1-element carrier Unit no single or indexed multi-channel binary relation family R : I -> Unit -> Unit -> Bool is irreflexive and inhabited, every pure map Unit -> Bool collapses any irreflexive relation to false, and every observable difference channel obs i u1 != obs i u2 on Unit is false), showing that no map Bool -> Fin 3 is surjective whereas on Bool x Bool collapsing the diagonal to 0 and separating both off-diagonal pairs leaves only (0, 1, 2, 0) and (0, 2, 1, 0) while also collapsing off-diagonal pairs blocks surjectivity onto Fin 3, and showing that on the 3-vertex triangle window coboundary exactness d1(d0 v) = 0 holds iff s01 = s12 and s02 = -s01 (uniquely (1, 1, -1) under s01 = 1) whereas the unsigned face sum (1, 1, 1) evaluates to 2*(v2 - v0) and fails exactness at (0, 0, 1) (bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction, indexed_unit_relation_and_profile_irrefl_obstruction, pair_quotient_fin3_uniqueness_vs_single_bool_surjection_obstruction, triangle_cochain_window_sign_characterization_vs_unsigned_obstruction); and (7) OWE-10 reductions and obstructions showing that for any coarse modulus 0 < N, base residue a < N, and finer residue b < 2*N the projective fiber b % N = a splits into the two distinct lifts b = a or b = a + N with half-carrier branch selection (b < N vs. N <= b) uniquely fixing the lift while coarse projection modulo N collides a and a + N, that advancing from modulus N to 2*N separates a from a + N whereas any observable factoring through level-N truncation x % N assigns identical values to x and x + k*N for 0 < k, and that a non-degenerate k-simplex requires simplexMinVertices k = k + 1 vertices so V = 2 (Bool) admits no pairwise-distinct vertex triple and V = 3 (Fin 3) admits a vertex triple (0, 1, 2) but no pairwise-distinct 4-tuple (dyadic_projective_step_fiber_dichotomy_and_selection, projective_tower_truncation_cannot_separate_subgrid_shifts, simplicial_dimension_carrier_threshold_vs_two_point_obstruction).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.BridgeObligationReductions`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.BridgeObligationReductions` (`fm/lean/WitnessedDifference/BridgeObligationReductions.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch21_open_obligations.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.BridgeObligationReductions` (`38` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch21_open_obligations.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.BridgeObligationReductions`
- **Source File**: `fm/lean/WitnessedDifference/BridgeObligationReductions.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_bridge_obligation_reductions_verification.json`

### 2.2 Primary Declarations & Theorems
- `rank_le_two`
- `rank_eq_two`
- `endToEnd_five`
- `control_only_not_discharged`
- `endToEnd_iff_controls_and_no_control`
- `not_endToEnd_of_not_discharged`
- `bool_and_iff`
- `pairDefect_preserves_and_reflects`
- `pairDefect_forgets_orientation`
- `internal_fixed_point_cannot_acquire_witness`
- `two_state_autonomous_orbit_exhausted_by_step_two`
- `untagged_length_allocation_acquires_witness_vs_dedup_obstruction`
- `endogenous_fresh_witness_iff_escapes_prefix`
- `self_triggering_guard_invocation_vs_passive_idle_obstruction`
- `two_step_irreflexivity_uniquely_forces_sheet_flip`
- `base_intertwining_lift_characterization_and_uniqueness`
- `base_projection_indistinguishable_across_all_16_lifts`
- `disjoint_three_slot_probes_plus_anchor_threshold`
- `disjoint_probe_and_anchor_uniquely_forces_ten_vs_overlapping_sub10`
- `two_orbit_cycle_calibration_uniquely_fixes_weights`
- `two_orbit_positive_and_length_proportional_calibration_iff`
- `collinear_cycle_incidences_underdetermine_orbit_weights`
- `non_transitive_orbit_ratio_flips_l1_repair_minimizer`
- `multi_locus_view_bounded_iff_all_singleton_loci`
- `positive_cost_budget_compensation_iff`
- `fixed_distance_exceeds_horizon_without_rewiring`
- `shortcut_edge_repair_restores_radius_one_visibility`
- `indexed_periodic_landmark_restores_fixed_radius_separation`
- `uniform_unindexed_mutation_preserves_interior_collision`
- `quotient_target_retention_within_bounded_memory`
- `sliding_window_memory_retention_and_full_history_shortfall`
- `bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction`
- `indexed_unit_relation_and_profile_irrefl_obstruction`
- `pair_quotient_fin3_uniqueness_vs_single_bool_surjection_obstruction`
- `triangle_cochain_window_sign_characterization_vs_unsigned_obstruction`
- `dyadic_projective_step_fiber_dichotomy_and_selection`
- `projective_tower_truncation_cannot_separate_subgrid_shifts`
- `simplicial_dimension_carrier_threshold_vs_two_point_obstruction`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.BridgeObligationReductions` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch21_open_obligations.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.BridgeObligationReductions` for which the target invariant fails in `code/python/src/wdp/chapters/ch21_open_obligations.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_bridge_obligation_reductions_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-25`, `DER-26`, `DER-27`, `DER-28`, `DER-29`, `DER-30`
- **Downstream Children**: `OWE-05`, `OWE-06`, `OWE-07`, `OWE-08`, `OWE-09`, `OWE-10`, `OWE-12`, `OWE-13`, `DER-58`, `DER-67`
