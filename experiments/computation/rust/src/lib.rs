// The pinned search-cost tests refer to the original spine module path.
#[cfg(test)]
mod spine {
    pub(crate) use crate::own_language;
}

#[cfg(test)]
#[path = "../.pinned/own_language.rs"]
pub(crate) mod own_language;
#[cfg(test)]
#[path = "../.pinned/check_search_cost.rs"]
mod check_search_cost;
#[cfg(test)]
#[path = "../.pinned/certificate_verifier.rs"]
mod certificate_verifier;
#[cfg(test)]
#[path = "../.pinned/local_tableau.rs"]
mod local_tableau;

#[cfg(test)]
#[path = "../.pinned/genesis_tm.rs"]
mod genesis_tm;
#[cfg(test)]
#[path = "../.pinned/projection.rs"]
mod projection;

#[cfg(test)]
mod affine_rotation;

#[cfg(test)]
mod algebraic_queries;

#[cfg(test)]
mod alphabet_readouts;

#[cfg(test)]
mod binary_decoder_cases;

#[cfg(test)]
mod binary_operations;

#[cfg(test)]
mod blind_square;

#[cfg(test)]
mod boundary_counts;

#[cfg(test)]
mod boundary_labels;

#[cfg(test)]
mod bundle_values;

#[cfg(test)]
mod catalog_limits;

#[cfg(test)]
mod catalog_projection;

#[cfg(test)]
mod channel_agreement;

#[cfg(test)]
mod circuit_lengths;

#[cfg(test)]
mod choice_reports;

#[cfg(test)]
mod cluster_tests;

#[cfg(test)]
mod coefficient_counter;

#[cfg(test)]
mod cogentic_controls;

#[cfg(test)]
mod cogentic_projections;

#[cfg(test)]
mod colouring_witnesses;

#[cfg(test)]
mod continuation;

#[cfg(test)]
mod counting_bridges;

#[cfg(test)]
mod crossing_reports;

#[cfg(test)]
mod cut_threshold;

#[cfg(test)]
mod cut_words;

#[cfg(test)]
mod edge_reports;

#[cfg(test)]
mod equality_readouts;

#[cfg(test)]
mod erased_line_boundary;

#[cfg(test)]
mod eth_free_code;

#[cfg(test)]
mod factor_output;

#[cfg(test)]
mod fano_section;

#[cfg(test)]
mod fictitious_play;

#[cfg(test)]
mod fourier_windows;

#[cfg(test)]
mod gate_cost;

#[cfg(test)]
mod grid_patterns;

#[cfg(test)]
mod ising_cycle;

#[cfg(test)]
mod kleene_interpreter;

#[cfg(test)]
mod laurent_precision;

#[cfg(test)]
mod lookup_gate;

#[cfg(test)]
mod occupation_cutoff;

#[cfg(test)]
mod pointer_read;

#[cfg(test)]
mod matched_tape_clock;

#[cfg(test)]
mod leaf_multiplicity;

#[cfg(test)]
mod machine_boundary;

#[cfg(test)]
mod named_budget;

#[cfg(test)]
mod open_twins;

#[cfg(test)]
mod oracle_costs;

#[cfg(test)]
mod ordered_search;

#[cfg(test)]
mod pair_marginals;

#[cfg(test)]
mod phase_count;

#[cfg(test)]
mod prediction_and_history;

#[cfg(test)]
mod prefix_budget;

#[cfg(test)]
mod quantum_readout;

#[cfg(test)]
mod reach_witness;

#[cfg(test)]
mod quadratic_words;

#[cfg(test)]
mod relabeling;

#[cfg(test)]
mod report_verdicts;

#[cfg(test)]
mod reversal_costs;

#[cfg(test)]
mod review_terms;

#[cfg(test)]
mod rooted_tours;

#[cfg(test)]
mod runner_prediction;

#[cfg(test)]
mod sat_input_fibers;

#[cfg(test)]
mod shared_edges;

#[cfg(test)]
mod sorting_thresholds;

#[cfg(test)]
mod stack_projection;

#[cfg(test)]
mod subgroup_certificates;

#[cfg(test)]
mod suffix_memory;

#[cfg(test)]
mod support_readout;

#[cfg(test)]
mod symmetric_gates;

#[cfg(test)]
mod table_sum;

#[cfg(test)]
mod tape_projection_cases;

#[cfg(test)]
mod task_completion;

#[cfg(test)]
mod tensor_placement;

#[cfg(test)]
mod transition_coverage;

#[cfg(test)]
mod two_pulse_projection;

#[cfg(test)]
mod unary_tape_cost;

#[cfg(test)]
mod vp_clause_sum;

#[cfg(test)]
mod weight_profile;

#[cfg(test)]
mod width_regime;

#[cfg(test)]
mod width_weights;

#[cfg(test)]
mod window_words;

#[cfg(test)]
mod witness_marks;

#[cfg(test)]
mod witness_payload;

#[cfg(test)]
mod witness_queries;

#[cfg(test)]
mod witnessed_latch;

#[cfg(test)]
mod word_code;
