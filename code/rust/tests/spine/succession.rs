//! Kernel test target for spine rung module `math/information_theory/succession/`: compiles each mirror file again
//! inside this test crate so its unit tests run as the [[test]] target `spine_succession`, which
//! DAG nodes can name in `artifacts.rust_checks`. DER-34 uses `spine::succession::finite_distinction`.
//! Finite checks on bounded instances, not proofs;
//! each file's own header states its DAG ids, Lean statements and bounds.

#![allow(dead_code, unused_imports)]

// Crate-root names that some mirror files reach through `crate::`.
pub use omega_codex_kernels::{gcd_u128, ExactRat};

#[path = "../../math/information_theory/succession"]
mod succession {
use omega_codex_kernels::spine::certificate_verifier;
use omega_codex_kernels::spine::information::change_cost;
use omega_codex_kernels::spine::own_language;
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
}

mod path_sum_extensions {
    use super::succession::path_sum::{amp, Kernel};

    // These valid, bounded fixtures fit in i128. Refusal is a failed check,
    // not agreement between two amplitudes (None == None).
    fn fixture_amplitude(k: &Kernel, cfg: &[usize], n: usize, a: usize, b: usize) -> i128 {
        amp(k, cfg, n, a, b).expect("bounded path-sum fixture must evaluate successfully")
    }

    fn kernel_from_mask(mask: usize) -> Kernel {
        (0..2)
            .map(|a| (0..2).map(|b| ((mask >> (a * 2 + b)) & 1) as i128 * 2 - 1).collect())
            .collect()
    }

    #[test]
    fn permutation_relabelling_and_gauge() {
        for mask in 0..16 {
            let k = kernel_from_mask(mask);
            let swapped: Kernel = (0..2).map(|a| (0..2).map(|b| k[1-a][1-b]).collect()).collect();
            let gauge = [1, -1];
            let gauged: Kernel = (0..2)
                .map(|a| (0..2).map(|b| gauge[a] * k[a][b] * gauge[b]).collect())
                .collect();
            for n in 0..=5 {
                for a in 0..2 {
                    for b in 0..2 {
                        let expected = fixture_amplitude(&k, &[0, 0, 1], n, a, b);
                        assert_eq!(fixture_amplitude(&k, &[1, 0, 0], n, a, b), expected);
                        assert_eq!(fixture_amplitude(&swapped, &[1, 1, 0], n, 1-a, 1-b), expected);
                        assert_eq!(fixture_amplitude(&gauged, &[0, 0, 1], n, a, b), gauge[a]*expected*gauge[b]);
                    }
                }
            }
        }
        // A noninjective relabelling preserves the three occurrences.
        let flat = vec![vec![2; 2]; 2];
        let collapsed = vec![vec![2]];
        for n in 0..=5 {
            assert_eq!(fixture_amplitude(&flat, &[0, 0, 1], n, 0, 1), fixture_amplitude(&collapsed, &[0, 0, 0], n, 0, 0));
        }
    }

    #[test]
    fn zero_incoming_pruning_retains_endpoint_roles() {
        let k = vec![vec![2, 0], vec![-3, 0]];
        for n in 0..=5 {
            for a in 0..2 {
                for b in 0..2 {
                    assert_eq!(fixture_amplitude(&k, &[1, 0, 1], n, a, b), fixture_amplitude(&k, &[0], n, a, b));
                    assert_eq!(fixture_amplitude(&k, &[1, 1], n, a, b), fixture_amplitude(&k, &[], n, a, b));
                }
            }
        }
    }

    fn action(a: i64, x: i64, b: i64) -> i64 {
        (x - a).pow(2) + (b - x).pow(2)
    }

    // Coefficients in the cyclic group ring. This compares exact phase sums
    // before evaluating the formal phase in any chosen amplitude carrier.
    fn phase_histogram(n: i64, exponent: impl Fn(i64) -> i64) -> Vec<usize> {
        let mut bins = vec![0; n as usize];
        for x in 0..n {
            bins[exponent(x).rem_euclid(n) as usize] += 1;
        }
        bins
    }

    #[test]
    fn odd_period_quadratic_sum() {
        for k in 0..=18 {
            let n = 2 * k + 1;
            let prefactor = phase_histogram(n, |x| 2 * x * x);
            for a in -n..n {
                for b in -n..n {
                    let mid = ((k + 1) * (a + b)).rem_euclid(n);
                    assert!((0..n).all(|x| ((2*x-a-b).rem_euclid(n) == 0) == (x == mid)));
                    let mut shifted = prefactor.clone();
                    shifted.rotate_right(action(a, mid, b).rem_euclid(n) as usize);
                    assert_eq!(phase_histogram(n, |x| action(a, x, b)), shifted);
                }
            }
        }
    }

    #[test]
    fn period_four_gaussian_obstruction() {
        let gaussian_value = |a, b| {
            let bins = phase_histogram(4, |x| action(a, x, b));
            (bins[0] as i32 - bins[2] as i32, bins[1] as i32 - bins[3] as i32)
        };
        assert_eq!(gaussian_value(0, 0), (0, 0));
        assert_eq!(gaussian_value(0, 1), (0, 4));
        assert!((0i64..4).all(|x| (2*x - 1).rem_euclid(4) != 0));
    }
}
