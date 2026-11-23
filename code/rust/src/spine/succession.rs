//! Rung 3. Succession. One submodule per DAG node or node group; each names its
//! DAG id, the Lean module it mirrors, and the legacy source it was ported from.

// DER-16202 reads these sibling modules. The test target imports the same paths.
// DER-16206 reads the existing excess table and shift sum. It does not build a second table.
// DER-16207 builds no second table. The parent, the octant, and the volume denominator are integers.
// DER-16208 builds no second table. The modulus, the endpoints, and the labels are integers.
// DER-16209 builds no second table. The coordinates and the factors are reduced rationals.
// DER-16210 builds no second table. The atoms, the signs, and the edge counts are integers.
// DER-16212 builds no second table. The cells, the budgets, and the counts are integers.
// DER-16213 builds no second table. The entries, the dimensions, and the fixed counts are integers.
// DER-16214 builds no second table. The widths, the branch products, and the list entries are integers.
// DER-16215 builds no second table. The entries, the directions, and the units are integers.
// DER-16216 builds no second table. The residues, the pairs, and the orders are integers.
// DER-16218 builds no second table. The signs, the dots, and the multiplier are integers.
// DER-16219 builds no second table. The marks, the values, and the paddings are integers.
// DER-16220 builds no second table. The terms, the residues, and the powers are integers.
// DER-16221 builds no second table. The names, the coefficients, and the coordinates are integers.
// DER-16222 builds no second table. The cells, the states, and the step counts are integers.
// DER-16224 builds no second table. The cells, the pads, and the step counts are integers.
// DER-16225 builds no second table. The counts, the edit lengths, and the two prices are integers.
// DER-16226 builds no second table. The codes, the pairs, and the bounds are integers.
// DER-16227 builds no second table. The pairs, the counters, and the bounds are integers.
// DER-16228 builds no second table. The bits, the names, and the bounds are integers.
use super::certificate_verifier;
use super::information::change_cost;
use super::own_language;

pub mod regime4_no_return;
pub mod relational_retention;
pub mod naturals;
pub mod additive_reach_containment;
pub mod additive_tensor_completion;
pub mod succession_paths;
pub mod semiring_lumpability;
pub mod finite_carrier_core;
pub mod rejection_reuse;
pub mod relation_laws;
pub mod retention_choices;
pub mod finite_distinction;
pub mod pair_quotient;
pub mod demand_closure;
pub mod history_compression;
pub mod certified_progress;
pub mod finite_process_composition;
pub mod cancellation;
pub mod prefix_endpoint;
pub mod prefix_threads;
pub mod generator_trace;
pub mod primitive_passage;
pub mod sink_totalised;
pub mod simulation_cycle;
pub mod rung_counts;
pub mod two_ness_floor;
pub mod carrying_map;
pub mod path_action;
pub mod path_sum;
pub mod quadratic_path_sum;
pub mod relabel_noether;
pub mod binary_window_cost;
pub mod anonymous_witness_step;
pub mod symmetric_repair_memory;
pub mod finite_host_principles;
pub mod stake_menu_transport;
pub mod trace_and_gluing;
pub mod marked_graph_bounds;
pub mod local_tableau;
pub mod engine_prefix_simulation;
pub mod erasing_reach;
pub mod contract_correspondence;
pub mod forest_cut_potential;
pub mod fibre_radius;
pub mod shift_minimum_bounds;
pub mod box_subdivision;
pub mod modular_digons;
pub mod bloch_decay;
pub mod sat_graph_gadgets;
pub mod binary_tm_clock;
pub mod disjoint_matrix;
pub mod peel_candidate_bounds;
pub mod orbit_calibration;
pub mod dyadic_tower;
pub mod sign_matrix_classification;
pub mod terminal_track;
pub mod cyclotomic_charts;
pub mod refined_mark_pairs;
pub mod tm_projection;
pub mod tm_class_correspondence;
pub mod orbit_edit_clock;
pub mod kleene_deciders;
pub mod kleene_arithmetic;
pub mod canonical_start_word;

/// Checked LGGR C06-C10 correspondence through DER-208.
pub mod lggr_history;
