//! DER-52, TFQ-0646, TFQ-0552, TFQ-0553, TFQ-0381. Local observation completion and
//! overlap frustration; finite valuations; observer resolution; the cost-two first
//! separation.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.LocalCompatibility` (DER-52) and
//!   `WitnessedDifference.LocalObservationCompletion` (TFQ-0646, the same statements
//!   without the quotient and overlap parts): `decoder_iff`, `quotient_decoder_iff`,
//!   `repairClass`, `completeObserver`, `binaryDecoder`, `concrete_binary_decoder`,
//!   `blind_observer_collision`, `abs_le_iff`, `abs_triangle`, `local_readout_bound`,
//!   `conditioning_bound`, `common_report_error`, `triangle_circulation_invariant`,
//!   `corrected_triangle_gradient`, `actual_exchange_product`,
//!   `six_negative_hops_do_not_exchange`, `local_section_compatibility_necessary`,
//!   `three_window_frustrated_parity_obstruction`.
//! * Rational multiplicity arithmetic (DER-9142). TFQ-0552 records the
//!   historical Lean integer-quotient statements.
//! * `WitnessedDifference.ObserverResolution` (TFQ-0553): `KernelLe`, `SameKernel`,
//!   `identity_observer_finest`, `zero_observer_coarsest`, `finest_iff_injective`,
//!   `coarsest_iff_constant`, `pigeonhole_resolution_limit`, `visible_classes_le_grammar`,
//!   `grammar_resolution_bound`.
//! * `WitnessedDifference.WdpBatch8` (TFQ-0381 only): `CandidateAugmentation`, `mu1Cost`,
//!   `separatesFromCollapsedBase`, `first_separation_cost_two_floor`,
//!   `first_separation_six_mu1_ties_and_two_mu2_unary_minima`.
//!
//! Legacy source: new, no legacy source ported. The Lean modules record no pinned legacy
//! revision in their headers. The other statements of `WdpBatch8` belong to other nodes
//! and are not mirrored here.
//!
//! Bounds (task, comparison class, cost measure).
//! * `grammar_resolution_bound` (TFQ-0553): task, keep `k` chosen states pairwise
//!   distinguishable; comparison class, observers `f` from `n` states into a report
//!   grammar of `m` symbols; measure, the number `k` of separated states; `k <= m`, and
//!   for `m < n` some two states collide.
//! * `first_separation_cost_two_floor` (TFQ-0381): task, separate a collapsed pair from
//!   the form-free base; comparison class, one-step candidate augmentations recorded by
//!   (forms, distinguishing instances, arity sum), where separation is declared to need
//!   at least one form and one instance; measure, the item cost `mu1 = forms +
//!   instances`; floor 2. The floor follows from that declared separation condition.
//!
//! A mechanised mirror on finite carriers and bounded integer ranges, not a proof.

/// Lean `repairClass` on Bool triples.
pub fn repair_class(x: (bool, bool, bool), y: (bool, bool, bool)) -> bool {
    x.2 == y.2 && (x.0 ^ x.1) == (y.0 ^ y.1)
}

/// Lean `completeObserver`.
pub fn complete_observer(x: (bool, bool, bool)) -> (bool, bool) {
    (x.0 ^ x.1, x.2)
}

/// Lean `binaryDecoder`.
pub fn binary_decoder(r: (bool, bool)) -> (bool, bool, bool) {
    (false, r.0, r.1)
}

/// The right side of Lean `decoder_iff`: equal observations imply equivalence
/// (states `0..n`).
pub fn fibres_inside_classes(n: usize, obs: &dyn Fn(usize) -> usize, equiv: &dyn Fn(usize, usize) -> bool) -> bool {
    (0..n).all(|e| (0..n).all(|f| obs(e) != obs(f) || equiv(e, f)))
}

/// The left side of Lean `decoder_iff`, decided by exhaustive search: some decoder
/// `R -> E` (reports `0..r`) sends every observation into the class of its state.
pub fn decoder_exists(n: usize, r: usize, obs: &dyn Fn(usize) -> usize, equiv: &dyn Fn(usize, usize) -> bool) -> bool {
    (0..n.pow(r as u32)).any(|code| (0..n).all(|e| equiv(e, code / n.pow(obs(e) as u32) % n)))
}

/// Lean `local_section_compatibility_necessary`, decided: is there a global assignment
/// `0..n -> Bool` satisfying every window constraint.
pub fn global_section_exists(n: usize, windows: &[&dyn Fn(&[bool]) -> bool]) -> bool {
    (0..1usize << n).any(|code| {
        let g: Vec<bool> = (0..n).map(|i| (code >> i) & 1 == 1).collect();
        windows.iter().all(|w| w(&g))
    })
}

/// Return the reduced fraction `count / total` for a valid index and a
/// positive total that fits in `u64`.
pub fn normalized_multiplicity(counts: &[u64], i: usize) -> Option<(u64, u64)> {
    let count = *counts.get(i)?;
    let total = counts
        .iter()
        .try_fold(0u64, |sum, &entry| sum.checked_add(entry))?;
    if total == 0 {
        return None;
    }
    let g = crate::gcd_u128(u128::from(count), u128::from(total)) as u64;
    Some((count / g, total / g))
}

/// Lean `KernelLe O P` for observers given as report tables on the states `0..len`.
pub fn kernel_le(o: &[usize], p: &[usize]) -> bool {
    (0..o.len()).all(|x| (0..o.len()).all(|y| o[x] != o[y] || p[x] == p[y]))
}

/// The largest number of states an observer table keeps pairwise distinct: its number of
/// distinct reports (Lean `visible_classes_le_grammar`).
pub fn visible_classes(f: &[usize]) -> usize {
    let mut v = f.to_vec();
    v.sort_unstable();
    v.dedup();
    v.len()
}

/// Lean `CandidateAugmentation`: (forms, distinguishing instances, arity sum).
pub type Candidate = (u32, u32, u32);

/// Lean `mu1Cost`.
pub fn mu1_cost(c: Candidate) -> u32 {
    c.0 + c.1
}

/// Lean `separatesFromCollapsedBase`.
pub fn separates_from_collapsed_base(c: Candidate) -> bool {
    c.0 >= 1 && c.1 >= 1
}

#[cfg(test)]
mod tests {
    use super::*;

    const B: [bool; 2] = [false, true];

    #[test]
    fn concrete_binary_decoder() {
        // concrete_binary_decoder on all 8 triples; blind_observer_collision.
        for x in B {
            for y in B {
                for z in B {
                    assert!(repair_class((x, y, z), binary_decoder(complete_observer((x, y, z)))));
                }
            }
        }
        assert!(!repair_class((false, false, false), (false, false, true)));
    }

    #[test]
    fn decoder_iff_exhaustive() {
        // decoder_iff / quotient_decoder_iff on 4 states: every observation 4 -> 2 that is
        // onto its listed reports (so a section exists) and every partition of the states.
        let partitions: [[usize; 4]; 15] = [
            [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1, 2], [0, 1, 0, 0], [0, 1, 0, 1],
            [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 2], [0, 1, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2],
            [0, 1, 2, 3],
        ];
        for oc in 1..15usize {
            let obs = |e: usize| (oc >> e) & 1;
            for part in &partitions {
                let equiv = |a: usize, b: usize| part[a] == part[b];
                assert_eq!(decoder_exists(4, 2, &obs, &equiv), fibres_inside_classes(4, &obs, &equiv));
            }
        }
    }

    #[test]
    fn integer_bounds() {
        // abs_le_iff, abs_triangle, common_report_error, triangle_circulation_invariant,
        // conditioning_bound, local_readout_bound on bounded ranges.
        let r = -6i64..=6;
        for a in r.clone() {
            for b in r.clone() {
                assert_eq!(a.abs() <= b, -b <= a && a <= b);
                assert!((a + b).abs() <= a.abs() + b.abs());
                for report in r.clone() {
                    for delta in 0i64..=12 {
                        // no report is within delta/2 of both u and v when |u - v| >= delta
                        assert!(!(delta <= (a - b).abs() && 2 * (a - report).abs() < delta && 2 * (b - report).abs() < delta));
                    }
                }
            }
        }
        for code in 0..4i64.pow(6) {
            let v: Vec<i64> = (0..6).map(|i| code / 4i64.pow(i) % 4 - 1).collect();
            let (a, b, c, x, y, z) = (v[0], v[1], v[2], v[3], v[4], v[5]);
            assert_eq!((a - (y - x)) + (b - (z - y)) + (c - (x - z)), a + b + c);
        }
        for tail in -8i64..=8 {
            for norm in -1i64..=2 {
                for beta in 0i64..=4 {
                    if tail.abs() <= norm * beta {
                        assert!((0 + tail).abs() <= 2 * beta);
                    }
                    for kappa in 0i64..=3 {
                        let (alpha, eta) = (norm, tail);
                        let delta = 2 * alpha + kappa * eta;
                        if eta <= 2 * beta {
                            assert!(delta <= 2 * alpha + 2 * kappa * beta);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn triangle_fixtures() {
        // corrected_triangle_gradient, actual_exchange_product, six_negative_hops_do_not_exchange.
        assert_eq!((0 - 1, 1 - 0, 0 - 0), (-1, 1, 0));
        assert_eq!(1i64 * (-1) * 1 * 1 * (-1) * (-1), -1);
        assert_eq!((-1i64).pow(6), 1);
    }

    #[test]
    fn three_window_frustration() {
        // three_window_frustrated_parity_obstruction: each window is satisfiable and each
        // pair of windows is jointly satisfiable, yet no global section exists.
        let w01 = |g: &[bool]| g[0] == g[1];
        let w12 = |g: &[bool]| g[1] == g[2];
        let w20 = |g: &[bool]| g[2] != g[0];
        assert!(global_section_exists(3, &[&w01]));
        assert!(global_section_exists(3, &[&w12]));
        assert!(global_section_exists(3, &[&w20]));
        assert!(global_section_exists(3, &[&w01, &w12]));
        assert!(global_section_exists(3, &[&w12, &w20]));
        assert!(global_section_exists(3, &[&w01, &w20]));
        assert!(!global_section_exists(3, &[&w01, &w12, &w20]));
    }

    #[test]
    fn normalised_multiplicities() {
        // DER-9142: with the common denominator `total`, the numerators sum to `total`.
        for counts in [vec![1u64, 1], vec![1, 2, 3], vec![0, 0, 5], vec![4], vec![2, 2, 2, 2], vec![7, 0, 1]] {
            let total: u64 = counts.iter().sum();
            let mut acc = 0u64;
            for i in 0..counts.len() {
                let (num, den) = normalized_multiplicity(&counts, i).unwrap();
                assert!(den > 0 && total % den == 0);
                acc += num * (total / den);
            }
            assert_eq!(acc, total);
        }
        // the hypothesis total != 0 is needed
        assert_eq!(normalized_multiplicity(&[0, 0], 0), None);
        assert_eq!(normalized_multiplicity(&[u64::MAX, 1], 0), None);
        assert_eq!(normalized_multiplicity(&[1, 1], 2), None);
        assert_eq!(normalized_multiplicity(&[1, 1], 0), Some((1, 2)));
        assert_eq!(normalized_multiplicity(&[1, 2, 3], 1), Some((1, 3)));
    }

    #[test]
    fn observer_resolution() {
        // TFQ-0553 on all observers 4 -> 3: identity finest, constant coarsest,
        // finest_iff_injective, coarsest_iff_constant, kernel preorder,
        // pigeonhole_resolution_limit and visible_classes_le_grammar (m = 3 < n = 4).
        let all: Vec<Vec<usize>> = (0..81usize).map(|c| (0..4).map(|i| c / 3usize.pow(i) % 3).collect()).collect();
        let ident = vec![0usize, 1, 2, 3];
        let unit = vec![0usize; 4];
        for o in &all {
            assert!(kernel_le(&ident, o) && kernel_le(o, &unit) && kernel_le(o, o));
            let finest = all.iter().all(|p| kernel_le(o, p)) && kernel_le(o, &ident);
            assert_eq!(finest, visible_classes(o) == 4);
            assert!(!finest);
            let coarsest = all.iter().all(|p| kernel_le(p, o));
            assert_eq!(coarsest, visible_classes(o) == 1);
            assert!(visible_classes(o) <= 3);
            assert!((0..4).any(|x| (0..x).any(|y| o[x] == o[y])));
            for p in all.iter().step_by(7) {
                for q in all.iter().step_by(11) {
                    assert!(!(kernel_le(o, p) && kernel_le(p, q)) || kernel_le(o, q));
                }
            }
        }
    }

    #[test]
    fn first_separation_cost_two() {
        // TFQ-0381 first_separation_cost_two_floor on all candidates with entries <= 4,
        // and first_separation_six_mu1_ties_and_two_mu2_unary_minima.
        for f in 0..=4u32 {
            for i in 0..=4u32 {
                for a in 0..=4u32 {
                    if separates_from_collapsed_base((f, i, a)) {
                        assert!(mu1_cost((f, i, a)) >= 2);
                    }
                }
            }
        }
        let six: [Candidate; 6] = [(1, 1, 1), (1, 1, 1), (1, 1, 2), (1, 1, 2), (1, 1, 2), (1, 1, 2)];
        assert_eq!(six.iter().filter(|c| mu1_cost(**c) == 2).count(), 6);
        assert_eq!(six.iter().filter(|c| c.2 == 1).count(), 2);
        assert_eq!(six.iter().filter(|c| c.2 == 2).count(), 4);
    }
}
