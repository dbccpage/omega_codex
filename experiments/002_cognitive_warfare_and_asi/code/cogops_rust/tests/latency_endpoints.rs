use inquiry_boundary::latency_endpoints::{
    audit_binary_comparisons, audit_declared_coverage, audit_finite_comparisons,
    audit_seed_product, classify_comparison_evidence, comparison_components, comparison_entailment,
    earlier_view_witnesses, endpoint_mismatches, first_uniform_sync_stop, minimize_finite_defect,
    minimize_weighted_defect, trace_seed_coverage, verify_odd_binary_walk, BinaryComparison,
    BinaryComparisonError, ComparisonEntailmentError, ComparisonEvidenceError, DeclaredProbe,
    DefectMetric, EndpointError, EndpointMismatch, FiniteComparisonError, InvalidComparison, Probe,
    RequiredComparison, SeedCoverageError, SyncEndpoints, SyncStop, SyncTraceError, SyncWarmup,
    Warmup, WeightedComparison, WeightedDefectError,
};
use inquiry_boundary::report_grounded_ranking::{
    rank_trace, verify_trace_rank, ReportCollision, ReportOrder,
};
use num_bigint::BigUint;
use num_rational::BigRational;
use std::num::NonZeroUsize;

fn rational(numerator: i64, denominator: i64) -> BigRational {
    BigRational::new(numerator.into(), denominator.into())
}

#[test]
fn finite_comparison_audit_matches_all_small_bounded_models() {
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let required: Vec<_> = (0..4).flat_map(|a| (0..4).map(move |b| (a, b))).collect();
    let joint_required = [(0, 1), (1, 2), (2, 3), (0, 3), (0, 1)];
    let scaled = [-1_i64, 0, 2, 6];
    let profiles: Vec<_> = scaled
        .iter()
        .map(|&value| vec![rational(value, 2)])
        .collect();
    let priced: Vec<_> = joint_required
        .iter()
        .copied()
        .zip([
            rational(1, 7),
            rational(2, 3),
            rational(0, 1),
            rational(3, 2),
            rational(1, 7),
        ])
        .map(|(endpoints, weight)| WeightedComparison { endpoints, weight })
        .collect();
    for mut state in 0..3_usize.pow(6) {
        let mut equal = Vec::new();
        let mut different = Vec::new();
        for edge in edges {
            match state % 3 {
                1 => equal.push(edge),
                2 => different.push(edge),
                _ => (),
            }
            state /= 3;
        }
        for colors in 0..=4_usize {
            let color = |model: usize, slot: usize| model / colors.pow(slot as u32) % colors;
            let valid: Vec<_> = (0..colors.pow(4))
                .filter(|&model| {
                    equal
                        .iter()
                        .all(|&(a, b)| color(model, a) == color(model, b))
                        && different
                            .iter()
                            .all(|&(a, b)| color(model, a) != color(model, b))
                })
                .collect();
            let result = audit_finite_comparisons(4, colors, &equal, &different, &required);
            let minimum = minimize_finite_defect(4, colors, &equal, &different, &joint_required);
            let weighted = minimize_weighted_defect(
                4,
                DefectMetric::ProfileL1(&profiles[..colors]),
                &equal,
                &different,
                &priced,
            );
            if valid.is_empty() {
                assert_eq!(result, Err(FiniteComparisonError::NoModel));
                assert_eq!(minimum, Err(FiniteComparisonError::NoModel));
                assert_eq!(
                    weighted,
                    Err(WeightedDefectError::Comparison(
                        FiniteComparisonError::NoModel
                    ))
                );
                continue;
            }
            let score = |at: &dyn Fn(usize) -> usize| -> BigRational {
                priced
                    .iter()
                    .map(|probe| {
                        let (a, b) = probe.endpoints;
                        &probe.weight * rational((scaled[at(a)] - scaled[at(b)]).abs(), 2)
                    })
                    .sum()
            };
            let expected_weighted = valid
                .iter()
                .map(|&model| score(&|slot| color(model, slot)))
                .min()
                .unwrap();
            let actual = weighted.unwrap();
            assert!(actual.model.iter().all(|&value| value < colors));
            assert!(equal
                .iter()
                .all(|&(a, b)| actual.model[a] == actual.model[b]));
            assert!(different
                .iter()
                .all(|&(a, b)| actual.model[a] != actual.model[b]));
            assert_eq!(actual.cost, score(&|slot| actual.model[slot]));
            assert_eq!(actual.cost, expected_weighted);
            let minimum = minimum.unwrap();
            let best = valid
                .iter()
                .map(|&model| {
                    joint_required
                        .iter()
                        .filter(|&&(a, b)| color(model, a) != color(model, b))
                        .count()
                })
                .min()
                .unwrap();
            assert_eq!(minimum.mismatches.len(), best);
            assert!(minimum.model.iter().all(|&value| value < colors));
            assert!(equal
                .iter()
                .all(|&(a, b)| minimum.model[a] == minimum.model[b]));
            assert!(different
                .iter()
                .all(|&(a, b)| minimum.model[a] != minimum.model[b]));
            for (index, &(a, b)) in joint_required.iter().enumerate() {
                assert_eq!(
                    minimum.mismatches.contains(&index),
                    minimum.model[a] != minimum.model[b]
                );
            }
            let audit = result.unwrap();
            assert!(audit.model.iter().all(|&value| value < colors));
            assert!(equal.iter().all(|&(a, b)| audit.model[a] == audit.model[b]));
            assert!(different
                .iter()
                .all(|&(a, b)| audit.model[a] != audit.model[b]));
            for (&(a, b), observed) in required.iter().zip(audit.required_mismatches) {
                let differs = audit.model[a] != audit.model[b];
                let forced = valid
                    .iter()
                    .all(|&m| (color(m, a) != color(m, b)) == differs);
                assert_eq!(observed, forced.then_some(differs));
            }
        }
    }
}

#[test]
fn weighted_profile_defect_uses_exact_distances_and_all_labels() {
    let profiles = [
        vec![rational(0, 1), rational(-1, 2)],
        vec![rational(10, 1), rational(-1, 2)],
        vec![rational(11, 1), rational(-1, 4)],
    ];
    let hard = [(0, 1)];
    let cost = [WeightedComparison {
        endpoints: (0, 1),
        weight: rational(2, 5),
    }];
    let weighted =
        minimize_weighted_defect(2, DefectMetric::ProfileL1(&profiles), &[], &hard, &cost).unwrap();
    assert_eq!(weighted.cost, rational(1, 2));
    assert_eq!(
        weighted
            .model
            .iter()
            .copied()
            .collect::<std::collections::HashSet<_>>(),
        [1, 2].into()
    );
    let unit =
        minimize_weighted_defect(2, DefectMetric::Indicator { colors: 3 }, &[], &hard, &cost)
            .unwrap();
    assert_eq!(unit.cost, rational(2, 5));

    let free = [WeightedComparison {
        endpoints: (0, 1),
        weight: rational(0, 1),
    }];
    let zero =
        minimize_weighted_defect(2, DefectMetric::ProfileL1(&profiles), &[], &hard, &free).unwrap();
    assert_eq!(zero.cost, rational(0, 1));
    assert_ne!(zero.model[0], zero.model[1]);
}

#[test]
fn weighted_profile_defect_validates_costs_and_profile_identity() {
    let negative = [WeightedComparison {
        endpoints: (0, 1),
        weight: rational(-1, 3),
    }];
    assert_eq!(
        minimize_weighted_defect(
            2,
            DefectMetric::Indicator { colors: 2 },
            &[],
            &[],
            &negative
        ),
        Err(WeightedDefectError::NegativeWeight { comparison: 0 })
    );
    let ragged = [vec![rational(0, 1)], vec![]];
    assert_eq!(
        minimize_weighted_defect(2, DefectMetric::ProfileL1(&ragged), &[], &[], &[]),
        Err(WeightedDefectError::ProfileWidth { profile: 1 })
    );
    let duplicates = [vec![rational(1, 2)], vec![rational(2, 4)]];
    assert_eq!(
        minimize_weighted_defect(2, DefectMetric::ProfileL1(&duplicates), &[], &[], &[]),
        Err(WeightedDefectError::DuplicateProfile { first: 0, later: 1 })
    );
}

#[test]
fn individually_possible_agreements_can_force_joint_defect() {
    let different = [(0, 2)];
    let required = [(0, 1), (0, 1), (1, 2)];
    let pairwise = audit_finite_comparisons(3, 2, &[], &different, &required).unwrap();
    assert_eq!(pairwise.required_mismatches, vec![None; 3]);
    let joint = minimize_finite_defect(3, 2, &[], &different, &required).unwrap();
    assert_eq!(joint.mismatches, vec![2]);
    assert_eq!(joint.model[0], joint.model[1]);
    assert_ne!(joint.model[1], joint.model[2]);
    assert!(minimize_finite_defect(0, 0, &[], &[], &[])
        .unwrap()
        .model
        .is_empty());
}

#[test]
fn finite_palette_limits_force_diamond_agreement() {
    let diamond = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)];
    let required = [(2, 3)];
    assert_eq!(
        audit_finite_comparisons(4, 2, &[], &diamond, &required),
        Err(FiniteComparisonError::NoModel)
    );
    assert_eq!(
        audit_finite_comparisons(4, 3, &[], &diamond, &required)
            .unwrap()
            .required_mismatches,
        vec![Some(false)]
    );
    assert_eq!(
        audit_finite_comparisons(4, 4, &[], &diamond, &required)
            .unwrap()
            .required_mismatches,
        vec![None]
    );
    assert!(audit_finite_comparisons(0, 0, &[], &[], &[])
        .unwrap()
        .model
        .is_empty());
    assert_eq!(
        audit_finite_comparisons(1, 0, &[], &[], &[(0, 1)]),
        Err(FiniteComparisonError::Input(
            ComparisonEvidenceError::Required(InvalidComparison { comparison: 0 })
        ))
    );
}

#[test]
fn binary_parity_audit_matches_every_model_on_four_slots() {
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let required: Vec<_> = (0..4).flat_map(|a| (0..4).map(move |b| (a, b))).collect();
    let bit = |model: usize, slot: usize| (model >> slot) & 1 == 1;
    for mut state in 0..3_usize.pow(6) {
        let mut evidence = Vec::new();
        for endpoints in edges {
            let observed = state % 3;
            state /= 3;
            if observed > 0 {
                evidence.push(BinaryComparison {
                    endpoints,
                    mismatch: observed == 2,
                });
            }
        }
        let models: Vec<_> = (0..16)
            .filter(|&model| {
                evidence.iter().all(
                    |&BinaryComparison {
                         endpoints: (a, b),
                         mismatch,
                     }| { (bit(model, a) ^ bit(model, b)) == mismatch },
                )
            })
            .collect();
        match audit_binary_comparisons(4, &evidence, &required) {
            Err(BinaryComparisonError::Contradiction { start, walk }) => {
                assert!(models.is_empty());
                assert!(verify_odd_binary_walk(4, &evidence, start, &walk));
            }
            Ok(audit) => {
                assert!(!models.is_empty());
                for &BinaryComparison {
                    endpoints: (a, b),
                    mismatch,
                } in &evidence
                {
                    assert_eq!(audit.model[a] ^ audit.model[b], mismatch);
                }
                for (&(a, b), observed) in required.iter().zip(audit.required_parities) {
                    let first = bit(models[0], a) ^ bit(models[0], b);
                    let unique = models.iter().all(|&m| (bit(m, a) ^ bit(m, b)) == first);
                    assert_eq!(observed, unique.then_some(first));
                }
            }
            Err(error) => panic!("valid endpoints rejected: {error:?}"),
        }
    }
}

#[test]
fn binary_parity_handles_parallel_constraints_and_self_mismatch() {
    let mismatch = BinaryComparison {
        endpoints: (0, 1),
        mismatch: true,
    };
    let agrees = BinaryComparison {
        mismatch: false,
        ..mismatch
    };
    let self_mismatch = BinaryComparison {
        endpoints: (0, 0),
        ..mismatch
    };
    for evidence in [&[mismatch, agrees][..], &[self_mismatch][..]] {
        let Err(BinaryComparisonError::Contradiction { start, walk }) =
            audit_binary_comparisons(2, evidence, &[])
        else {
            panic!("contradictory input accepted");
        };
        assert!(verify_odd_binary_walk(2, evidence, start, &walk));
        assert!(!verify_odd_binary_walk(
            2,
            evidence,
            start,
            &[evidence.len()]
        ));
    }
    assert_eq!(
        audit_binary_comparisons(1, &[mismatch], &[]),
        Err(BinaryComparisonError::Established(InvalidComparison {
            comparison: 0
        }))
    );
    assert_eq!(
        audit_binary_comparisons(1, &[], &[(1, 0)]),
        Err(BinaryComparisonError::Required(InvalidComparison {
            comparison: 0
        }))
    );
}

#[test]
fn mixed_comparisons_match_every_model_on_four_slots() {
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let required: Vec<_> = (0..4).flat_map(|a| (0..4).map(move |b| (a, b))).collect();
    let color = |model: usize, slot: usize| (model >> (2 * slot)) & 3;
    for mut state in 0..3_usize.pow(6) {
        let mut equal = Vec::new();
        let mut different = Vec::new();
        for edge in edges {
            match state % 3 {
                1 => equal.push(edge),
                2 => different.push(edge),
                _ => (),
            }
            state /= 3;
        }
        let models: Vec<_> = (0..256)
            .filter(|&m| {
                equal.iter().all(|&(a, b)| color(m, a) == color(m, b))
                    && different.iter().all(|&(a, b)| color(m, a) != color(m, b))
            })
            .collect();
        let result = classify_comparison_evidence(4, &equal, &different, &required);
        if models.is_empty() {
            assert!(matches!(
                result,
                Err(ComparisonEvidenceError::ContradictoryMismatch { .. })
            ));
            continue;
        }
        let labels = comparison_components(4, &equal).unwrap();
        for (&(a, b), outcome) in required.iter().zip(result.unwrap()) {
            let can_agree = models.iter().any(|&m| color(m, a) == color(m, b));
            let can_differ = models.iter().any(|&m| color(m, a) != color(m, b));
            match outcome {
                RequiredComparison::ForcedAgreement => assert!(can_agree && !can_differ),
                RequiredComparison::ForcedMismatch { witness } => {
                    assert!(can_differ && !can_agree);
                    let (i, j) = different[witness];
                    assert!(
                        (labels[i] == labels[a] && labels[j] == labels[b])
                            || (labels[i] == labels[b] && labels[j] == labels[a])
                    );
                }
                RequiredComparison::Undetermined => assert!(can_agree && can_differ),
            }
        }
    }
}

#[test]
fn mixed_comparisons_report_conflict_and_input_indices() {
    assert_eq!(
        classify_comparison_evidence(4, &[(0, 1), (1, 2)], &[(2, 3), (0, 2)], &[]),
        Err(ComparisonEvidenceError::ContradictoryMismatch { comparison: 1 })
    );
    assert_eq!(
        classify_comparison_evidence(4, &[(0, 1)], &[(2, 1), (1, 2)], &[(0, 2)]),
        Ok(vec![RequiredComparison::ForcedMismatch { witness: 0 }])
    );
    assert_eq!(
        classify_comparison_evidence(4, &[], &[(0, 4)], &[]),
        Err(ComparisonEvidenceError::Mismatch(InvalidComparison {
            comparison: 0
        }))
    );
    assert_eq!(
        classify_comparison_evidence(4, &[], &[], &[(0, 4)]),
        Err(ComparisonEvidenceError::Required(InvalidComparison {
            comparison: 0
        }))
    );
}

#[test]
fn all_eligible_views_detect_the_first_change_in_a_constant_epoch() {
    for mask in 0..64 {
        let trace: Vec<_> = (0..6).map(|index| (mask >> index) & 1).collect();
        let reports: &[&[_]] = &[&trace, &trace];
        for start in 0..trace.len() {
            let first_change = (start + 1..trace.len()).find(|&tick| trace[tick] != trace[start]);
            for tick in start..trace.len() {
                let witnesses = earlier_view_witnesses(&trace, start, tick).unwrap();
                let mut agreement = None;
                let mut mismatch = None;
                for source_tick in start..tick {
                    let probe = DeclaredProbe {
                        sender: 0,
                        receiver: 1,
                        live: true,
                        source_tick: Some(source_tick),
                    };
                    if audit_declared_coverage(reports, tick, &[probe])
                        .unwrap()
                        .declared
                        .certifies_gluing()
                    {
                        agreement = Some(source_tick);
                    } else {
                        mismatch = Some(source_tick);
                    }
                }
                assert_eq!(witnesses.latest_agreement, agreement);
                assert_eq!(witnesses.latest_mismatch, mismatch);
                if Some(tick) == first_change {
                    assert_eq!(mismatch, Some(tick - 1));
                    assert_eq!(agreement, None);
                } else if first_change.is_none_or(|change| tick < change) {
                    assert_eq!(mismatch, None);
                }
            }
        }
    }
    assert_eq!(earlier_view_witnesses(&[0, 1], 1, 0), None);
    assert_eq!(earlier_view_witnesses(&[0, 1], 0, 2), None);
}

#[test]
fn local_return_can_glue_while_the_joint_report_is_fresh() {
    let a = [0, 1, 0];
    let b = [0, 1, 1];
    let probes = [
        DeclaredProbe {
            sender: 0,
            receiver: 1,
            live: true,
            source_tick: Some(0),
        },
        DeclaredProbe {
            sender: 1,
            receiver: 0,
            live: true,
            source_tick: Some(1),
        },
    ];
    let joint = [(0, 0), (1, 1), (0, 1)];
    assert_eq!(a[0], a[2]);
    assert_ne!(a[1], a[2]);
    assert!(audit_declared_coverage(&[&a, &b], 2, &probes)
        .unwrap()
        .declared
        .certifies_gluing());
    let rank = rank_trace(&joint).unwrap();
    assert!(verify_trace_rank(&joint, &rank));
}

#[test]
fn archived_two_node_trace_refuses_before_joint_collision() {
    let a = [1, 2, 2, 1, 1];
    let b = [1, 1, 2, 2, 1];
    let reports: &[&[_]] = &[&a, &b];
    let first_mismatch = |lag| {
        (1..a.len()).find(|&tick| {
            let probes = [
                DeclaredProbe {
                    sender: 0,
                    receiver: 1,
                    live: true,
                    source_tick: Some(tick - lag),
                },
                DeclaredProbe {
                    sender: 1,
                    receiver: 0,
                    live: true,
                    source_tick: Some(tick - lag),
                },
            ];
            !audit_declared_coverage(reports, tick, &probes)
                .unwrap()
                .declared
                .certifies_gluing()
        })
    };
    assert_eq!(first_mismatch(1), Some(1));
    assert_eq!(first_mismatch(0), None);
    let collision = audit_seed_product(reports, a.len(), &[&[], &[]]).unwrap();
    assert_eq!(collision.joint_capacity, BigUint::from(4_u8));
    assert_eq!(
        collision.first_collision,
        Some(ReportCollision {
            earlier: 0,
            later: 4
        })
    );
}

#[test]
fn declared_coverage_replays_every_three_probe_status_partition() {
    let reports: &[&[u8]] = &[&[0, 1], &[0, 1], &[0, 1]];
    for case in 0..6_usize.pow(3) {
        let states: Vec<_> = (0..3).map(|i| case / 6_usize.pow(i) % 6).collect();
        let probes: Vec<_> = states
            .iter()
            .enumerate()
            .map(|(i, &state)| DeclaredProbe {
                sender: i,
                receiver: (i + 1) % 3,
                live: state >= 3,
                source_tick: [None, Some(0), Some(1)][state % 3],
            })
            .collect();
        let audit = audit_declared_coverage(reports, 1, &probes).unwrap();
        let missing: Vec<_> = (0..3).filter(|&i| states[i] % 3 == 0).collect();
        let mismatches: Vec<_> = (0..3)
            .filter(|&i| states[i] % 3 == 1)
            .map(|probe| EndpointMismatch {
                probe,
                source_tick: 0,
            })
            .collect();
        assert_eq!(audit.declared.missing, missing);
        assert_eq!(audit.declared.mismatches, mismatches);
        assert_eq!(
            audit.live.missing,
            missing
                .into_iter()
                .filter(|&i| states[i] >= 3)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            audit.live.mismatches,
            mismatches
                .into_iter()
                .filter(|w| states[w.probe] >= 3)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            audit.declared.certifies_gluing(),
            states.iter().all(|s| s % 3 == 2)
        );
        assert_eq!(
            audit.live.certifies_gluing(),
            states.iter().all(|&s| s < 3 || s == 5)
        );
    }
}

#[test]
fn removed_probe_keeps_its_view_and_older_view_can_agree() {
    let reports: &[&[u8]] = &[&[0, 1, 0], &[0, 0, 0], &[0, 0, 0]];
    let mut probes = [
        DeclaredProbe {
            sender: 0,
            receiver: 1,
            live: false,
            source_tick: Some(1),
        },
        DeclaredProbe {
            sender: 0,
            receiver: 2,
            live: true,
            source_tick: Some(2),
        },
    ];
    let audit = audit_declared_coverage(reports, 2, &probes).unwrap();
    assert!(audit.live.certifies_gluing());
    assert_eq!(
        audit.declared.mismatches,
        vec![EndpointMismatch {
            probe: 0,
            source_tick: 1
        }]
    );
    probes[0].source_tick = None;
    let missing = audit_declared_coverage(reports, 2, &probes).unwrap();
    assert_eq!(missing.declared.missing, vec![0]);
    assert!(missing.declared.mismatches.is_empty());
    assert!(!missing.declared.certifies_gluing());
    probes[0].source_tick = Some(0);
    assert!(audit_declared_coverage(reports, 2, &probes)
        .unwrap()
        .declared
        .certifies_gluing());
    probes[0].source_tick = Some(3);
    assert_eq!(
        audit_declared_coverage(reports, 2, &probes),
        Err(EndpointError::FutureSource {
            probe: 0,
            source_tick: 3
        })
    );
}

#[test]
fn seed_product_uses_observed_values_and_certifies_joint_repeats() {
    let constant = [0; 7];
    let binary = [0, 1, 0, 1, 0, 1, 0];
    let ternary = [0, 1, 2, 0, 1, 2, 0];
    let reports: &[&[usize]] = &[&constant, &binary, &ternary];
    let sources: &[&[usize]] = &[&[2, 3, 4, 5], &[1, 2, 3, 4], &[0, 1, 2, 3]];
    let observed = audit_seed_product(reports, 3, sources).unwrap();
    assert_eq!(observed.coverage.distinct_seed_reports, vec![1, 2, 3]);
    assert_eq!(observed.joint_capacity, BigUint::from(6_u8));
    assert_eq!(
        observed.first_collision,
        Some(ReportCollision {
            earlier: 0,
            later: 6
        })
    );
    let prefix: Vec<_> = reports.iter().map(|r| &r[..6]).collect();
    let links: Vec<_> = sources.iter().map(|r| &r[..3]).collect();
    let distinct = audit_seed_product(&prefix, 3, &links).unwrap();
    assert_eq!(distinct.joint_capacity, observed.joint_capacity);
    assert_eq!(distinct.first_collision, None);
}

#[test]
fn seed_product_preserves_empty_and_large_cartesian_counts() {
    let reports = vec![&[false, true][..]; 128];
    let empty_schedule = vec![&[][..]; reports.len()];
    let large = audit_seed_product(&reports, 2, &empty_schedule).unwrap();
    assert_eq!(large.joint_capacity, BigUint::from(1_u8) << 128_u32);
    assert_eq!(large.first_collision, None);
    let no_streams = audit_seed_product::<bool>(&[], 2, &[]).unwrap();
    assert_eq!(no_streams.joint_capacity, BigUint::from(1_u8));
    assert_eq!(
        no_streams.first_collision,
        Some(ReportCollision {
            earlier: 0,
            later: 1
        })
    );
    let empty_stream = audit_seed_product::<bool>(&[&[]], 0, &[&[]]).unwrap();
    assert_eq!(empty_stream.joint_capacity, BigUint::from(0_u8));
    assert_eq!(empty_stream.first_collision, None);
    assert_eq!(
        audit_seed_product(&[&[false, true]], 1, &[&[0]]),
        Err(SeedCoverageError::Mismatch { stream: 0, tick: 1 })
    );
}

#[test]
fn uniform_sync_deadline_is_sharp_with_skipped_warmup() {
    for capacity in 1..=8 {
        let carrier: Vec<_> = (0..capacity).map(|value| vec![0, value]).collect();
        let table: Vec<Vec<_>> = carrier
            .iter()
            .map(|a| carrier.iter().map(|b| a > b).collect())
            .collect();
        let order = ReportOrder::from_state_table(&carrier, &table).unwrap();
        for lag in 1..=8 {
            let stop = capacity.min(lag);
            let reports: Vec<_> = (0..=stop)
                .map(|tick| vec![0, tick.min(capacity - 1)])
                .collect();
            let lag = NonZeroUsize::new(lag).unwrap();
            let replay = |prefix: &[Vec<usize>], warmup| {
                first_uniform_sync_stop(&order, prefix, lag, warmup)
            };
            let skip = SyncWarmup::Compare(Warmup::SkipIncomplete);
            assert_eq!(replay(&reports[..stop], skip), Ok(None));
            let first = replay(&reports, skip).unwrap().unwrap();
            assert_eq!(first.destination_tick, stop);
            assert_eq!(first.improves, stop < capacity);
            let endpoints = if stop < lag.get() {
                SyncEndpoints::Skipped
            } else if capacity == 1 {
                SyncEndpoints::Agree
            } else {
                SyncEndpoints::Mismatch {
                    stream: 1,
                    source_tick: 0,
                }
            };
            assert_eq!(first.endpoints, endpoints);
            let clipped = replay(&reports, SyncWarmup::Compare(Warmup::ClipToZero))
                .unwrap()
                .unwrap();
            assert_eq!(clipped.destination_tick, 1);
        }
    }
}

#[test]
fn uniform_sync_distinguishes_unresolved_views_and_order_failures() {
    let carrier = [vec![0], vec![1]];
    let order =
        ReportOrder::from_state_table(&carrier, &[vec![false, false], vec![true, false]]).unwrap();
    let lag = NonZeroUsize::new(2).unwrap();
    let replay =
        |reports: &[Vec<usize>], warmup| first_uniform_sync_stop(&order, reports, lag, warmup);
    assert_eq!(
        replay(&carrier, SyncWarmup::RequireDelivery),
        Ok(Some(SyncStop {
            destination_tick: 1,
            improves: true,
            endpoints: SyncEndpoints::Undefined
        }))
    );
    let skip = SyncWarmup::Compare(Warmup::SkipIncomplete);
    assert_eq!(
        replay(&[vec![0], vec![0], vec![1]], skip),
        Ok(Some(SyncStop {
            destination_tick: 1,
            improves: false,
            endpoints: SyncEndpoints::Skipped
        }))
    );
    assert_eq!(
        replay(&[vec![0], vec![2]], skip),
        Err(SyncTraceError::UnknownReport { tick: 1 })
    );
    assert_eq!(
        replay(&[vec![0], vec![0, 1]], skip),
        Err(SyncTraceError::WidthChanged { tick: 1 })
    );
}

#[test]
fn heterogeneous_lag_at_most_three_allows_three_strict_steps() {
    let a = [0, 1, 0, 0, 1, 1];
    let b = [0, 1, 0, 1, 0, 1];
    let source_a = [2, 1, 4];
    let source_b = [1, 2, 3];
    let reports: &[&[usize]] = &[&a, &b];
    let outcome = trace_seed_coverage(reports, 3, &[&source_a, &source_b]).unwrap();
    assert_eq!(outcome.distinct_seed_reports, vec![2, 2]);
    assert_eq!(
        outcome.origins,
        vec![vec![0, 1, 2, 2, 1, 1], vec![0, 1, 2, 1, 2, 1]]
    );
    for tick in 3..6 {
        let lag_a = tick - source_a[tick - 3];
        let lag_b = tick - source_b[tick - 3];
        assert!((1..=3).contains(&lag_a) && (1..=3).contains(&lag_b));
        let probes = [
            Probe {
                sender: 0,
                receiver: 1,
                lag: lag_a,
            },
            Probe {
                sender: 1,
                receiver: 0,
                lag: lag_b,
            },
        ];
        assert!(
            endpoint_mismatches(reports, tick, &probes, Warmup::SkipIncomplete)
                .unwrap()
                .is_empty()
        );
        assert!(2 * a[tick - 1] + b[tick - 1] < 2 * a[tick] + b[tick]);
    }
}

#[test]
fn seed_coverage_surfaces_shape_earlier_source_and_mismatch_failures() {
    assert_eq!(
        trace_seed_coverage(&[&[0]], 2, &[&[]]),
        Err(SeedCoverageError::Shape)
    );
    assert_eq!(
        trace_seed_coverage(&[&[0, 0]], 1, &[&[1]]),
        Err(SeedCoverageError::NonEarlierSource { stream: 0, tick: 1 })
    );
    assert_eq!(
        trace_seed_coverage(&[&[0, 1]], 1, &[&[0]]),
        Err(SeedCoverageError::Mismatch { stream: 0, tick: 1 })
    );
}

#[test]
fn all_small_comparison_graphs_match_universal_binary_agreement() {
    let ticks = 4;
    let edges: Vec<_> = (0..ticks)
        .flat_map(|a| (a + 1..ticks).map(move |b| (a, b)))
        .collect();
    let required: Vec<_> = (0..ticks)
        .flat_map(|a| (0..ticks).map(move |b| (a, b)))
        .collect();
    for graph in 0..(1 << edges.len()) {
        let tested: Vec<_> = edges
            .iter()
            .enumerate()
            .filter(|(i, _)| graph & (1 << i) != 0)
            .map(|(_, &pair)| pair)
            .collect();
        let audit = comparison_entailment(ticks, &tested, &required).unwrap();
        let labels = &audit.component_labels;
        let color = |mask: usize, tick| (mask >> tick) & 1_usize;
        let mut augmented = tested.clone();
        for (index, &(a, b)) in required.iter().enumerate() {
            let forced = (0..(1 << ticks)).all(|mask| {
                color(mask, a) == color(mask, b)
                    || tested
                        .iter()
                        .any(|&(i, j)| color(mask, i) != color(mask, j))
            });
            assert_eq!(labels[a] == labels[b], forced);
            assert_eq!(audit.unforced_required.contains(&index), !forced);
            if forced {
                augmented.push((a, b));
            }
        }
        assert_eq!(comparison_components(ticks, &augmented).unwrap(), *labels);
    }
}

#[test]
fn distinct_stream_paths_can_entail_the_same_joint_endpoints() {
    // Slots 0..4 and 4..8 are two separate streams on ticks 0..4.
    let established = [(0, 3), (4, 5), (5, 7)];
    let required = [(0, 3), (4, 7)];
    let complete = comparison_entailment(8, &established, &required).unwrap();
    assert!(complete.unforced_required.is_empty());
    let incomplete = comparison_entailment(8, &established[..2], &required).unwrap();
    assert_eq!(incomplete.unforced_required, vec![1]);
    assert_ne!(
        incomplete.component_labels[4],
        incomplete.component_labels[7]
    );
}

#[test]
fn entailed_equality_leaves_missing_delivery_unresolved() {
    let implied = comparison_entailment(3, &[(0, 1), (1, 2)], &[(0, 2)]).unwrap();
    assert!(implied.unforced_required.is_empty());
    let data: &[&[u8]] = &[&[0, 0, 0], &[0, 0, 0]];
    let required = DeclaredProbe {
        sender: 0,
        receiver: 1,
        live: true,
        source_tick: None,
    };
    let missing = audit_declared_coverage(data, 2, &[required]).unwrap();
    assert_eq!(missing.declared.missing, vec![0]);
    assert!(!missing.declared.certifies_gluing());
    let delivered = DeclaredProbe {
        source_tick: Some(0),
        ..required
    };
    assert!(audit_declared_coverage(data, 2, &[delivered])
        .unwrap()
        .declared
        .certifies_gluing());
    assert_eq!(
        comparison_entailment(3, &[(0, 3)], &[]),
        Err(ComparisonEntailmentError::Established(InvalidComparison {
            comparison: 0
        }))
    );
    assert_eq!(
        comparison_entailment(3, &[(0, 1)], &[(0, 1), (1, 3)]),
        Err(ComparisonEntailmentError::Required(InvalidComparison {
            comparison: 1
        }))
    );
}

#[test]
fn changing_even_lags_leave_complete_window_components_disconnected() {
    let ticks = 10;
    let lag = |tick| if tick % 2 == 0 { 2 } else { 4 };
    for (policy, expected) in [
        (Warmup::SkipIncomplete, vec![0, 1, 0, 3, 0, 1, 0, 3, 0, 1]),
        (Warmup::ClipToZero, vec![0; ticks]),
    ] {
        let tested: Vec<_> = (0..ticks)
            .filter_map(|t| policy.source_tick(t, lag(t)).map(|s| (s, t)))
            .collect();
        let labels = comparison_components(ticks, &tested).unwrap();
        assert_eq!(labels, expected);
        for tick in 0..ticks {
            let probes = [Probe {
                sender: 0,
                receiver: 0,
                lag: lag(tick),
            }];
            assert!(endpoint_mismatches(&[&labels], tick, &probes, policy)
                .unwrap()
                .is_empty());
        }
    }
}

#[test]
fn components_include_isolated_ticks_and_validate_edges() {
    assert_eq!(
        comparison_components(5, &[(3, 1), (1, 3), (2, 2)]),
        Ok(vec![0, 1, 2, 1, 4])
    );
    assert_eq!(comparison_components(0, &[]), Ok(vec![]));
    assert_eq!(
        comparison_components(2, &[(0, 1), (1, 2)]),
        Err(InvalidComparison { comparison: 1 })
    );
}

#[test]
fn lag_two_detects_the_clipped_warmup_but_misses_alternation_in_full_windows() {
    let alternating = [0, 1, 0, 1, 0];
    let steady = [7; 5];
    let reports: &[&[usize]] = &[&alternating, &steady];
    let probes = [
        Probe {
            sender: 0,
            receiver: 1,
            lag: 2,
        },
        Probe {
            sender: 1,
            receiver: 0,
            lag: 1,
        },
    ];
    assert!(alternating.windows(2).all(|pair| pair[0] != pair[1]));
    for tick in 0..5 {
        assert_eq!(
            endpoint_mismatches(reports, tick, &probes, Warmup::SkipIncomplete),
            Ok(vec![])
        );
        let clipped = if tick == 1 {
            vec![EndpointMismatch {
                probe: 0,
                source_tick: 0,
            }]
        } else {
            vec![]
        };
        assert_eq!(
            endpoint_mismatches(reports, tick, &probes, Warmup::ClipToZero),
            Ok(clipped)
        );
    }
}

#[test]
fn every_binary_trace_matches_the_direct_window_specification() {
    for mask in 0..64 {
        let trace: Vec<_> = (0..6).map(|i| (mask >> i) & 1).collect();
        for lag in 0..=7 {
            let probe = [Probe {
                sender: 0,
                receiver: 0,
                lag,
            }];
            for tick in 0_usize..6 {
                for warmup in [Warmup::ClipToZero, Warmup::SkipIncomplete] {
                    let source = tick
                        .checked_sub(lag)
                        .or_else(|| (warmup == Warmup::ClipToZero).then_some(0));
                    let expected: Vec<_> = source
                        .filter(|&i| trace[i] != trace[tick])
                        .into_iter()
                        .map(|source_tick| EndpointMismatch {
                            probe: 0,
                            source_tick,
                        })
                        .collect();
                    assert_eq!(
                        endpoint_mismatches(&[&trace], tick, &probe, warmup),
                        Ok(expected)
                    );
                }
            }
        }
    }
}

#[test]
fn missing_reports_and_sites_are_reported() {
    let reports: &[&[usize]] = &[&[0], &[0, 1]];
    let probe = Probe {
        sender: 0,
        receiver: 1,
        lag: 1,
    };
    assert_eq!(
        endpoint_mismatches(reports, 1, &[probe], Warmup::ClipToZero),
        Err(EndpointError::MissingReport { probe: 0, tick: 1 })
    );
    assert_eq!(
        endpoint_mismatches(
            reports,
            0,
            &[Probe {
                receiver: 2,
                ..probe
            }],
            Warmup::SkipIncomplete
        ),
        Err(EndpointError::UnknownSite { probe: 0 })
    );
}
