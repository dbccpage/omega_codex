//! Finite checks for Test 1c (`H_refinement` Reasoning leg + exploratory
//! `H_participation`, `DER-15020`, `DER-15021`, `DER-15022`), Rust module
//! `omega_codex_kernels::spine::information::residue_refinement`.
//!
//! Scope: Regime A fixed-record monotonicity, separating-step drop `>= 2` and
//! `classCount` rise `>= 1`, `n - 1` sharpness, `(4,4,4,4,1,1,1,1)` multiplicity
//! countercheck (`332`, naive `204 > 166`, alternating `132 <= 166`, `B(8) = 3`),
//! transcript lower bound, Regime B `Option<i128>` sample decoder, worst-case
//! `n - w_min + 1` draws, exact `BigRational` coverage bounds + `c = 2, N = 1`
//! countercheck + without-replacement binomial domination, Regime C one-record
//! residue law, duplicate-channel stall, quadratic drift family `N(N - 1)`,
//! fixed-capacity modulo collision, exploratory `DER-15022` continuation recovery
//! (`OWE-11004` stays open), typed [`Refused`] paths, and zero floats.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::One;

use omega_codex_kernels::spine::information::residue_refinement::{
    audit_distinct_draws_sharpness, audit_drift_return_family, audit_mult20_countercheck,
    audit_probabilistic_coverage, binomial_bigint, ck_add_usize, ck_mul_usize, ck_sub_usize,
    compare_rationals, min_bits, rat_div_checked, rat_from_i128, rat_from_usize, rat_pow,
    run_alternating_schedule, sample_decode, unvisited_record_count,
    verify_without_replacement_grid, ContinuationTable, FamTable, Refused, MAX_BINOM_N,
    MAX_CHANNELS, MAX_RECORDS, MAX_SAMPLE_DRAWS,
};

#[test]
fn der15020_regime_a_monotonicity_sharpness_and_mult20_countercheck() {
    // Boundary cases: n = 0, n = 1, f = 0, r = 1.
    let f0 = FamTable::empty(0, 2).expect("n=0");
    assert_eq!(f0.residue_count(&[]), Ok(0));
    assert_eq!(f0.class_count(), Ok(0));
    assert_eq!(f0.max_fibre_values(&[]), Ok(0));
    assert_eq!(min_bits(0), Ok(0));

    let f1 = FamTable::empty(1, 2).expect("n=1");
    assert_eq!(f1.residue_count(&[42]), Ok(0));
    assert_eq!(f1.class_count(), Ok(1));
    assert_eq!(f1.max_fibre_values(&[42]), Ok(1));
    assert_eq!(min_bits(1), Ok(0));

    let fr1 = FamTable::empty(3, 1).expect("r=1").append(vec![0, 0, 0]).expect("r=1 ch");
    assert_eq!(fr1.residue_count(&[0, 1, 2]), Ok(6));
    assert_eq!(fr1.is_separating_step(&[0, 1, 2], &[0, 0, 0]), Ok(false));

    // Exact ordered vs unordered pair factor of 2 across tables, plus n - 1 sharpness.
    for n in 2..=8usize {
        let readout: Vec<i128> = (0..n).map(|i| i128::try_from(i).unwrap()).collect();
        let mut cur = FamTable::empty(n, 2).expect("empty");
        assert_eq!(cur.class_count(), Ok(1));
        for t in 0..=n {
            let expected_r = (n - t) * (n - t).saturating_sub(1);
            let r_ord = cur.residue_count(&readout).expect("ord");
            let r_unord = cur.unordered_residue_pairs(&readout).expect("unord");
            assert_eq!(r_ord, expected_r);
            assert_eq!(r_ord, 2 * r_unord);
            if t < n - 1 {
                // Premature stopping prefix is NEVER recoverable.
                assert!(r_ord >= 2);
                assert_eq!(cur.is_recoverable(&readout), Ok(false));
            } else {
                assert_eq!(r_ord, 0);
                assert_eq!(cur.is_recoverable(&readout), Ok(true));
            }
            if t < n {
                let mut q = vec![0usize; n];
                q[t] = 1;
                let prev_c = cur.class_count().expect("prev_c");
                let is_sep = cur.is_separating_step(&readout, &q).expect("sep");
                let next = cur.append(q).expect("append");
                let next_r = next.residue_count(&readout).expect("next_r");
                let next_c = next.class_count().expect("next_c");
                assert!(next_r <= r_ord);
                if is_sep {
                    assert!(next_r + 2 <= r_ord);
                    assert!(prev_c + 1 <= next_c && next_c <= n);
                }
                cur = next;
            }
        }
    }

    // First-conflict continuation policy terminates in <= n - classCount(F_0) steps.
    let readout_mix = vec![10, 20, 10, 30, 20, 40, 10];
    let mut pol = FamTable::empty(7, 2)
        .expect("f")
        .append(vec![0, 0, 1, 0, 1, 1, 1])
        .expect("ch0");
    let c0 = pol.class_count().expect("c0");
    let mut steps = 0usize;
    while let Some(q) = pol.first_conflict_indicator(&readout_mix).expect("ind") {
        let prev_r = pol.residue_count(&readout_mix).expect("pr");
        let prev_c = pol.class_count().expect("pc");
        assert_eq!(pol.is_separating_step(&readout_mix, &q), Ok(true));
        pol = pol.append(q).expect("app");
        let next_r = pol.residue_count(&readout_mix).expect("nr");
        let next_c = pol.class_count().expect("nc");
        assert!(next_r + 2 <= prev_r);
        assert!(prev_c + 1 <= next_c);
        steps += 1;
    }
    assert_eq!(pol.is_recoverable(&readout_mix), Ok(true));
    assert!(steps <= 7 - c0);

    // Multiplicity countercheck (4, 4, 4, 4, 1, 1, 1, 1):
    // R_0 = 332, naive heavy/light = 204 > 166, alternating = 132 <= 166, B(8) = 3 -> R_3 = 0.
    let mult20 = audit_mult20_countercheck().expect("mult20");
    assert_eq!(mult20.initial_residue, 332);
    assert_eq!(mult20.naive_heavy_light_residue, 204);
    assert!(2 * mult20.naive_heavy_light_residue > mult20.initial_residue);
    assert_eq!(mult20.alternating_step1_residue, 132);
    assert!(2 * mult20.alternating_step1_residue <= mult20.initial_residue);
    assert_eq!(mult20.alternating_trace.initial_max_values, 8);
    assert_eq!(mult20.alternating_trace.min_bits_bound, 3);
    assert!(mult20.alternating_trace.every_step_halved_residue);
    assert!(mult20.alternating_trace.every_step_halved_values);
    assert!(mult20.alternating_trace.terminal_recoverable);
    assert_eq!(mult20.alternating_trace.residues.last(), Some(&0));
    // Verify 2^t * R_t <= R_0 at every step t = 0..=3.
    for (t, &rt) in mult20.alternating_trace.residues.iter().enumerate() {
        assert!((1usize << t) * rt <= mult20.initial_residue);
    }

    // Multi-fibre optimal binary schedule check (D = 5 -> B(5) = 3 bits; 2 bits cannot recover).
    let readout_d5 = vec![0, 0, 1, 1, 2, 3, 4, 10, 11];
    let init_d5 = FamTable::empty(9, 2)
        .expect("f9")
        .append(vec![0, 0, 0, 0, 0, 0, 0, 1, 1])
        .expect("fib");
    let tr5 = run_alternating_schedule(&init_d5, &readout_d5, 3).expect("tr5");
    assert_eq!(tr5.initial_max_values, 5);
    assert_eq!(tr5.min_bits_bound, 3);
    assert!(tr5.every_step_halved_residue);
    assert!(tr5.every_step_halved_values);
    assert!(tr5.terminal_recoverable);
    assert_eq!(tr5.residues[3], 0);
    // Exhaustive check on the 5 distinct values of fibre 0: no 2-bit assignment separates all 5.
    for code_mask in 0u32..1024 {
        let mut seen = [false; 4];
        let mut injective = true;
        for v in 0..5u32 {
            let bits = ((code_mask >> (2 * v)) & 3) as usize;
            if seen[bits] {
                injective = false;
                break;
            }
            seen[bits] = true;
        }
        assert!(!injective);
    }
}

#[test]
fn der15021_regime_b_sample_coverage_and_regime_c_drift_stalls() {
    // Regime B1: Option<i128> sampled decoder soundness, monotonicity, worst-case n - w_min + 1.
    let q = vec![0, 0, 1, 1, 1, 2, 2, 2, 2]; // n = 9, fibre sizes (2, 3, 4), w_min = 2
    let a = vec![10, 10, 20, 20, 20, 30, 30, 30, 30];
    assert_eq!(sample_decode(&q, &a, &[], 0), Ok(None));
    assert_eq!(sample_decode(&q, &a, &[2, 5], 1), Ok(Some(20)));
    assert_eq!(sample_decode(&q, &a, &[2, 5], 2), Ok(Some(30)));
    assert_eq!(sample_decode(&q, &a, &[2, 5], 0), Ok(None));
    assert_eq!(unvisited_record_count(&q, &[2]), Ok(6));
    assert_eq!(unvisited_record_count(&q, &[2, 5]), Ok(2));
    // Worst-case n - w_min = 7 distinct draws outside smallest fibre (size 2) still misses fibre 0.
    let outside_smallest: Vec<usize> = (2..9).collect();
    assert_eq!(outside_smallest.len(), 7);
    assert_eq!(unvisited_record_count(&q, &outside_smallest), Ok(2));
    // Any 8 = n - w_min + 1 distinct draws must visit all fibres.
    for omit in 0..9usize {
        let s8: Vec<usize> = (0..9).filter(|&i| i != omit).collect();
        assert_eq!(s8.len(), 8);
        assert_eq!(unvisited_record_count(&q, &s8), Ok(0));
    }

    // Regime B2: Division-free core Bernoulli (v - u)^N * (v + N * u) <= v^(N + 1).
    for v in 1..=10usize {
        for u in 0..=v {
            for draws in 0..=8usize {
                let lhs = BigInt::from(v - u).pow(u32::try_from(draws).unwrap())
                    * BigInt::from(v + draws * u);
                let rhs = BigInt::from(v).pow(u32::try_from(draws + 1).unwrap());
                assert!(lhs <= rhs);
            }
        }
    }

    // Two-equiprobable-fibre N = 1 countercheck: exact all-fibre miss = 1 > 2/3 (naive unscaled).
    let half = rat_from_i128(1, 2).unwrap();
    let two_thirds = rat_from_i128(2, 3).unwrap();
    let cov2 = audit_probabilistic_coverage(&[half.clone(), half.clone()], 1).expect("cov2");
    assert!(cov2.all_bounds_hold);
    assert_eq!(cov2.p_min, half);
    assert_eq!(cov2.all_fibre_union_miss, BigRational::one());
    assert_eq!(cov2.single_fibre_inv_bound, two_thirds);
    assert!(cov2.single_fibre_inv_bound < cov2.all_fibre_union_miss);
    assert_eq!(cov2.all_fibre_scaled_bound, BigRational::one());

    // Asymmetric 3-fibre distribution across N = 0..=20.
    let ps3 = vec![
        rat_from_i128(1, 6).unwrap(),
        rat_from_i128(1, 3).unwrap(),
        rat_from_i128(1, 2).unwrap(),
    ];
    for draws in 0..=20usize {
        let cov = audit_probabilistic_coverage(&ps3, draws).expect("cov3");
        assert!(cov.all_bounds_hold);
        assert_eq!(cov.p_min, rat_from_i128(1, 6).unwrap());
    }

    // Without-replacement binomial domination across 1 <= n <= 12, 0 <= w <= n, 0 <= N <= n.
    // Exact count: sum_{n=1}^{12} (n + 1)^2 = (13 * 14 * 27) / 6 - 1 = 818.
    let wr_checked = verify_without_replacement_grid(12).expect("wr grid");
    assert_eq!(wr_checked, 818);

    // Regime C: one-record residue law, duplicate-channel stall, quadratic drift, modulo collision.
    for t in 0..=10usize {
        let mut stall = FamTable::empty(2, 2).expect("s2");
        for _ in 0..t {
            stall = stall.append(vec![0, 0]).expect("dup");
        }
        assert_eq!(stall.residue_count(&[0, 1]), Ok(2));
        assert_eq!(stall.is_recoverable(&[0, 1]), Ok(false));
    }

    for n in 0..=20usize {
        let dr = audit_drift_return_family(n, 7, 3).expect("drift");
        assert_eq!(dr.residue, dr.expected_quadratic);
        assert!(dr.ge_half_when_n_ge_2);
        if n >= 1 {
            // Verify exact one-record increment R_n = R_{n-1} + 2 * (n - 1).
            let prev = audit_drift_return_family(n - 1, 7, 3).expect("prev");
            assert_eq!(dr.residue, prev.residue + 2 * (n - 1));
        }
    }

    // Verify polynomial decay refutation at N = max(2, 2*C + 1) for (C, k) grid.
    for c_val in 0..=12usize {
        for k in 1..=4usize {
            let n = 2usize.max(2 * c_val + 1);
            let dr = audit_drift_return_family(n, 0, 1).expect("dr_ref");
            let norm = dr.normalized_residue.expect("norm");
            let nk = rat_pow(&rat_from_usize(n), k).unwrap();
            let decay = rat_div_checked(&rat_from_usize(c_val), &nk, "decay").unwrap();
            assert!(decay < rat_from_i128(1, 2).unwrap());
            assert!(decay < norm);
        }
    }

    // Fixed-capacity modulo report collision (0, 2^b) for b = 1..=5.
    for b in 1..=5usize {
        let cap = 1usize << b;
        let n = cap + 1;
        let q_mod: Vec<usize> = (0..n).map(|i| i % cap).collect();
        let a_id: Vec<i128> = (0..n).map(|i| i128::try_from(i).unwrap()).collect();
        let fam = FamTable::empty(n, cap).expect("f").append(q_mod).expect("mod");
        assert_eq!(fam.same(0, cap), Ok(true));
        assert_ne!(a_id[0], a_id[cap]);
        assert_eq!(fam.is_recoverable(&a_id), Ok(false));
        assert_eq!(fam.residue_count(&a_id), Ok(2));
    }
}

#[test]
fn der15022_exploratory_finite_continuation_recovery() {
    // 2-state witness: identical transmitted report 0, distinct continuations -> m_min = 2.
    let t2 = ContinuationTable {
        transmitted: vec![0, 0],
        allowed: vec![vec![true, false], vec![false, true]],
    };
    let a2 = t2.audit_minimal_recovery().expect("t2");
    assert!(!a2.descends_through_transmitted);
    assert_eq!(a2.min_supplementary_states, 2);
    assert_eq!(a2.min_supplementary_bits, 1);
    assert!(a2.minimal_channel_recovers);
    assert_eq!(t2.recovers_with_channel(&[0, 0]), Ok(false));

    // 3-state witness: identical transmitted report 0, 3 distinct continuations -> m_min = 3.
    let t3 = ContinuationTable {
        transmitted: vec![0, 0, 0],
        allowed: vec![vec![true, false], vec![false, true], vec![true, true]],
    };
    let a3 = t3.audit_minimal_recovery().expect("t3");
    assert!(!a3.descends_through_transmitted);
    assert_eq!(a3.min_supplementary_states, 3);
    assert_eq!(a3.min_supplementary_bits, 2);
    assert!(a3.minimal_channel_recovers);
    // Exhaustively check every 2-state supplementary channel fails on t3.
    for s0 in 0..2usize {
        for s1 in 0..2usize {
            for s2 in 0..2usize {
                assert_eq!(t3.recovers_with_channel(&[s0, s1, s2]), Ok(false));
            }
        }
    }

    // Multi-fibre witness: fibre 0 has 2 distinct profiles, fibre 1 has 3 distinct profiles -> m_min = 3.
    let t5 = ContinuationTable {
        transmitted: vec![0, 0, 1, 1, 1],
        allowed: vec![
            vec![true, false],
            vec![false, true],
            vec![true, false],
            vec![false, true],
            vec![true, true],
        ],
    };
    let a5 = t5.audit_minimal_recovery().expect("t5");
    assert!(!a5.descends_through_transmitted);
    assert_eq!(a5.min_supplementary_states, 3);
    assert_eq!(a5.min_supplementary_bits, 2);
    assert!(a5.minimal_channel_recovers);
}

#[test]
fn test1c_checked_arithmetic_ordering_and_refusal_paths() {
    // True mathematical rational ordering sanity check.
    let one_third = rat_from_i128(1, 3).unwrap();
    let one_half = rat_from_i128(1, 2).unwrap();
    let neg_half = rat_from_i128(-1, 2).unwrap();
    let neg_third = rat_from_i128(-1, 3).unwrap();
    assert_eq!(compare_rationals(&one_third, &one_half), std::cmp::Ordering::Less);
    assert_eq!(compare_rationals(&neg_half, &neg_third), std::cmp::Ordering::Less);

    // Overflow & division-by-zero refusals.
    assert_eq!(
        ck_add_usize(usize::MAX, 1, "ov_add"),
        Err(Refused::Overflow { op: "ov_add" })
    );
    assert_eq!(
        ck_sub_usize(0, 1, "ov_sub"),
        Err(Refused::Overflow { op: "ov_sub" })
    );
    assert_eq!(
        ck_mul_usize(usize::MAX, 2, "ov_mul"),
        Err(Refused::Overflow { op: "ov_mul" })
    );
    assert_eq!(
        rat_from_i128(1, 0),
        Err(Refused::DivisionByZero { op: "rat_from_i128" })
    );
    assert_eq!(
        rat_div_checked(&one_half, &rat_from_i128(0, 1).unwrap(), "div0"),
        Err(Refused::DivisionByZero { op: "div0" })
    );

    // Domain bounds & invalid models.
    assert_eq!(
        FamTable::empty(MAX_RECORDS + 1, 2),
        Err(Refused::DomainBound {
            param: "n",
            given: MAX_RECORDS + 1,
            max: MAX_RECORDS,
        })
    );
    assert_eq!(
        binomial_bigint(MAX_BINOM_N + 1, 1),
        Err(Refused::DomainBound {
            param: "binom_n",
            given: MAX_BINOM_N + 1,
            max: MAX_BINOM_N,
        })
    );
    assert_eq!(
        rat_pow(&one_half, MAX_SAMPLE_DRAWS + 1),
        Err(Refused::DomainBound {
            param: "exp",
            given: MAX_SAMPLE_DRAWS + 1,
            max: MAX_SAMPLE_DRAWS,
        })
    );
    assert_eq!(
        audit_drift_return_family(4, 0, 0),
        Err(Refused::InvalidModel {
            reason: "drift_delta_zero",
        })
    );
    assert_eq!(
        audit_probabilistic_coverage(&[], 1),
        Err(Refused::InvalidModel {
            reason: "empty_fibre_distribution",
        })
    );
    assert_eq!(
        audit_probabilistic_coverage(&[one_third.clone(), one_third], 1),
        Err(Refused::InvalidModel {
            reason: "fibre_masses_do_not_sum_to_one",
        })
    );
    let mut f_cap = FamTable::empty(2, 2).unwrap();
    for _ in 0..MAX_CHANNELS {
        f_cap = f_cap.append(vec![0, 0]).unwrap();
    }
    assert_eq!(
        f_cap.append(vec![0, 0]),
        Err(Refused::DomainBound {
            param: "f",
            given: MAX_CHANNELS + 1,
            max: MAX_CHANNELS,
        })
    );

    // Finding 3 regressions: is_separating_step must refuse out-of-range channel symbols
    // upfront (even if an earlier pair already separates).
    let fr1_2 = FamTable::empty(2, 1).expect("n=2,r=1");
    assert_eq!(
        fr1_2.is_separating_step(&[10, 20], &[0, 1]),
        Err(Refused::InvalidModel {
            reason: "sep_channel_symbol_out_of_range",
        })
    );
    let fr2_3 = FamTable::empty(3, 2).expect("n=3,r=2");
    assert_eq!(
        fr2_3.is_separating_step(&[10, 20, 30], &[0, 1, 2]),
        Err(Refused::InvalidModel {
            reason: "sep_channel_symbol_out_of_range",
        })
    );

    // Finding 1 regressions: exact worst-case distinct-draw sharpness terms.
    assert_eq!(
        audit_distinct_draws_sharpness(3, 2),
        Err(Refused::InvalidModel {
            reason: "infeasible_min_fibre_size",
        })
    );
    assert_eq!(
        audit_distinct_draws_sharpness(5, 3),
        Err(Refused::InvalidModel {
            reason: "infeasible_min_fibre_size",
        })
    );
    assert_eq!(
        audit_distinct_draws_sharpness(3, 0),
        Err(Refused::InvalidModel {
            reason: "min_fibre_size_zero",
        })
    );
    assert_eq!(
        audit_distinct_draws_sharpness(3, 4),
        Err(Refused::InvalidModel {
            reason: "min_fibre_size_exceeds_n",
        })
    );
    let w42 = audit_distinct_draws_sharpness(4, 2).expect("(4, 2) feasible");
    assert_eq!(w42.draw_count, 2);
    assert_eq!(w42.samples.len(), 2);
    assert_eq!(w42.unvisited_count, 2);
    assert_eq!(w42.min_fibre_size, 2);
    assert!(w42.every_fibre_ge_w_min);

    let w33 = audit_distinct_draws_sharpness(3, 3).expect("(3, 3) single-fibre feasible");
    assert_eq!(w33.draw_count, 0);
    assert!(w33.samples.is_empty());
    assert_eq!(w33.unvisited_count, 3);
    assert_eq!(w33.min_fibre_size, 3);
    assert!(w33.every_fibre_ge_w_min);

    // Improvement 3 regression: cached alternating_bit_channel matches uncached Lean
    // `sortByDesc` right-fold insertion-sort semantics bit-for-bit on multi-fibre tied weights.
    let fam_ties = FamTable::empty(14, 2)
        .expect("f14")
        .append(vec![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1])
        .expect("ch_ties");
    // Fibre 0 indices: [0, 2, 4, 5, 7, 9, 12] -> values [10, 20, 10, 30, 20, 40, 30]
    //   weights: 10->2, 20->2, 30->2, 40->1 (three-way tie at weight 2!).
    // Fibre 1 indices: [1, 3, 6, 8, 10, 11, 13] -> values [5, 6, 7, 5, 8, 6, 5]
    //   weights: 5->3, 6->2, 7->1, 8->1 (two-way tie at weight 1!).
    let readout_ties = vec![10, 5, 20, 6, 10, 30, 7, 20, 5, 40, 8, 6, 30, 5];
    let fast_bits = fam_ties
        .alternating_bit_channel(&readout_ties)
        .expect("cached alt");
    // Direct uncached reference mirroring Lean `sortByDesc` per record `x`.
    let mut ref_bits = Vec::with_capacity(14);
    for x in 0..14usize {
        let fib = fam_ties.fibre_of(x).expect("fib");
        let mut vals: Vec<i128> = Vec::new();
        for &y in &fib {
            let v = readout_ties[y];
            if !vals.contains(&v) {
                vals.push(v);
            }
        }
        let w = |t: i128| fib.iter().filter(|&&y| readout_ties[y] == t).count();
        let mut sorted: Vec<i128> = Vec::new();
        for &v in vals.iter().rev() {
            let wv = w(v);
            let pos = sorted.iter().position(|&u| w(u) < wv).unwrap_or(sorted.len());
            sorted.insert(pos, v);
        }
        let idx = sorted.iter().position(|&v| v == readout_ties[x]).expect("pos");
        ref_bits.push(idx % 2);
    }
    assert_eq!(fast_bits, ref_bits);
}
