use inquiry_boundary::archived_born_support::{
    archived_born_gluing, WeightedVector, ARCHIVED_ENDPOINTS,
};
use inquiry_boundary::finite_support_gluing::{
    glue_join_forest, minimum_support_gluing, partial_support_is_locally_admitted, GluingOptimum,
    JoinGluingError, SupportGluingError, SupportedContext,
};
use std::collections::BTreeMap;

#[test]
fn agrees_with_the_archived_born_support_minimizer() {
    let rational = |n: i32| num_rational::BigRational::from_integer(n.into());
    let sparse = archived_born_gluing(&[WeightedVector {
        weight: rational(1),
        real: [0, 0, 1, 0].map(rational),
        imaginary: [0, 0, 0, 0].map(rational),
    }])
    .unwrap();
    for allowed in [[true; 18], sparse.allowed_rays] {
        let contexts: Vec<_> = (0..9)
            .map(|index| {
                let measurements: Vec<_> = ARCHIVED_ENDPOINTS
                    .iter()
                    .enumerate()
                    .filter_map(|(ray, &(a, b))| (index == a || index == b).then_some(ray))
                    .collect();
                let sections = measurements
                    .iter()
                    .filter(|&&ray| allowed[ray])
                    .map(|selected| {
                        measurements
                            .iter()
                            .map(|ray| usize::from(ray == selected))
                            .collect()
                    })
                    .collect();
                SupportedContext {
                    measurements,
                    sections,
                }
            })
            .collect();
        let result = minimum_support_gluing(&contexts).unwrap().unwrap();
        assert_eq!(
            result.mismatch_count,
            sparse.optimum.defect.mismatched_rays.len() as u128
        );
        assert_eq!(result.global, None);
    }
}

fn context(measurements: &[usize], sections: &[&[usize]]) -> SupportedContext {
    SupportedContext {
        measurements: measurements.to_vec(),
        sections: sections.iter().map(|row| row.to_vec()).collect(),
    }
}

#[test]
fn join_forest_replays_every_binary_chain_support() {
    let rows = [[0, 0], [0, 1], [1, 0], [1, 1]];
    let mut accepted = 0;
    for mask in 0..(1 << 12) {
        let contexts: Vec<_> = [[0, 1], [2, 1], [3, 2]]
            .into_iter()
            .enumerate()
            .map(|(i, measurements)| SupportedContext {
                measurements: measurements.to_vec(),
                sections: rows
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| mask & (1 << (4 * i + j)) != 0)
                    .map(|(_, row)| row.to_vec())
                    .collect(),
            })
            .collect();
        let [root, middle, end] = contexts.as_slice() else {
            unreachable!();
        };
        let transfers = !root.sections.is_empty()
            && root
                .sections
                .iter()
                .all(|a| middle.sections.iter().any(|b| a[1] == b[1]))
            && middle
                .sections
                .iter()
                .all(|b| end.sections.iter().any(|c| b[0] == c[1]));
        let result = glue_join_forest(&contexts, &[None, Some(0), Some(1)]);
        assert_eq!(result.is_ok(), transfers, "support mask {mask}");
        if let Ok(result) = result {
            accepted += 1;
            let exact = minimum_support_gluing(&contexts).unwrap().unwrap();
            assert_eq!(result.mismatch_count, exact.mismatch_count);
            assert_eq!(result.mismatch_count, 0);
            let global = result.global.unwrap();
            assert_eq!(global.len(), 4);
            for (ctx, index) in contexts.iter().zip(result.choices) {
                let restriction: Vec<_> = ctx.measurements.iter().map(|x| global[x]).collect();
                assert_eq!(restriction, ctx.sections[index]);
            }
        }
    }
    assert!(accepted > 0);
}

#[test]
fn join_forest_preserves_reordered_multi_measurement_overlaps() {
    let contexts = [
        context(&[3, 5, 7], &[&[10, 20, 30]]),
        context(&[7, 3, 8], &[&[30, 11, 0], &[30, 10, 40]]),
        context(&[9, 7, 5], &[&[50, 30, 20]]),
        context(&[2], &[&[60]]),
        context(&[], &[&[]]),
        context(&[1], &[&[70]]),
    ];
    let result =
        glue_join_forest(&contexts, &[None, Some(0), Some(0), None, None, Some(4)]).unwrap();
    assert_eq!(result.choices, [0, 1, 0, 0, 0, 0]);
    assert_eq!(
        result.global,
        Some(BTreeMap::from([
            (1, 70),
            (2, 60),
            (3, 10),
            (5, 20),
            (7, 30),
            (8, 40),
            (9, 50),
        ]))
    );
    assert_eq!(
        glue_join_forest(&[], &[]).unwrap().global,
        Some(BTreeMap::new())
    );
}

#[test]
fn join_forest_rejects_invalid_certificates() {
    let contexts = [context(&[0], &[&[0], &[1]]), context(&[0, 1], &[&[0, 0]])];
    assert_eq!(
        glue_join_forest(&contexts, &[None, Some(0)]),
        Err(JoinGluingError::MissingTransfer {
            context: 1,
            parent_section: 1
        })
    );
    assert_eq!(
        minimum_support_gluing(&contexts)
            .unwrap()
            .unwrap()
            .mismatch_count,
        0
    );
    assert_eq!(
        glue_join_forest(&contexts, &[None, None]),
        Err(JoinGluingError::UncoveredOverlap {
            context: 1,
            measurement: 0
        })
    );
    assert_eq!(
        glue_join_forest(&contexts, &[Some(1), None]),
        Err(JoinGluingError::ParentNotEarlier {
            context: 0,
            parent: 1
        })
    );
    assert_eq!(
        glue_join_forest(&contexts, &[None]),
        Err(JoinGluingError::ParentCount {
            expected: 2,
            actual: 1
        })
    );
    assert_eq!(
        glue_join_forest(&[context(&[], &[])], &[None]),
        Err(JoinGluingError::EmptyRoot { context: 0 })
    );
    assert_eq!(
        glue_join_forest(&[context(&[1], &[&[]])], &[None]),
        Err(JoinGluingError::InvalidSupport(
            SupportGluingError::SectionLength {
                context: 0,
                section: 0,
                expected: 1,
                actual: 0,
            }
        ))
    );
}

#[test]
fn checks_every_binary_support_on_a_three_context_cycle() {
    let pairs = [[0, 1], [1, 2], [2, 0]];
    let assignments = [[0, 0], [0, 1], [1, 0], [1, 1]];
    let mut feasible = 0;
    for mask in 0..(1 << 12) {
        let contexts: Vec<_> = pairs
            .iter()
            .enumerate()
            .map(|(i, pair)| SupportedContext {
                measurements: pair.to_vec(),
                sections: assignments
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| mask & (1 << (4 * i + j)) != 0)
                    .map(|(_, row)| row.to_vec())
                    .collect(),
            })
            .collect();
        let result = minimum_support_gluing(&contexts).unwrap();
        if contexts.iter().any(|local| local.sections.is_empty()) {
            assert_eq!(result, None);
            continue;
        }
        let result = result.unwrap();
        feasible += 1;
        let disagreements = |a: &[usize], b: &[usize], c: &[usize]| {
            u128::from(a[1] != b[0]) + u128::from(b[1] != c[0]) + u128::from(c[1] != a[0])
        };
        let mut reference = u128::MAX;
        for a in &contexts[0].sections {
            for b in &contexts[1].sections {
                for c in &contexts[2].sections {
                    reference = reference.min(disagreements(a, b, c));
                }
            }
        }
        assert_eq!(result.mismatch_count, reference);
        assert_eq!(
            disagreements(
                &contexts[0].sections[result.choices[0]],
                &contexts[1].sections[result.choices[1]],
                &contexts[2].sections[result.choices[2]]
            ),
            reference
        );
        if let Some(global) = result.global {
            assert_eq!(reference, 0);
            assert_eq!(global.len(), 3);
            for (i, ctx) in contexts.iter().enumerate() {
                for (&measurement, &outcome) in ctx
                    .measurements
                    .iter()
                    .zip(&ctx.sections[result.choices[i]])
                {
                    assert_eq!(global[&measurement], outcome);
                }
            }
        } else {
            assert_ne!(reference, 0);
        }
    }
    assert_eq!(feasible, 15_usize.pow(3));
}

#[test]
fn pairwise_consistent_projections_can_leave_a_positive_defect() {
    let contexts = [
        context(&[0, 1], &[&[0, 0], &[1, 1]]),
        context(&[1, 2], &[&[0, 0], &[1, 1]]),
        context(&[2, 0], &[&[0, 1], &[1, 0]]),
    ];
    let result = minimum_support_gluing(&contexts).unwrap().unwrap();
    assert_eq!(result.mismatch_count, 1);
    assert_eq!(result.global, None);
    for (parent, uncovered_measurement) in [(0, 2), (1, 0)] {
        assert_eq!(
            glue_join_forest(&contexts, &[None, Some(0), Some(parent)]),
            Err(JoinGluingError::UncoveredOverlap {
                context: 2,
                measurement: uncovered_measurement
            })
        );
    }
    for measurement in 0..3 {
        for outcome in 0..2 {
            assert!(partial_support_is_locally_admitted(
                &contexts,
                &BTreeMap::from([(measurement, outcome)])
            )
            .unwrap());
        }
    }
    for mask in 0..8 {
        let assignment = (0..3).map(|m| (m, (mask >> m) & 1)).collect();
        assert!(!partial_support_is_locally_admitted(&contexts, &assignment).unwrap());
    }
}

#[test]
fn counts_shared_measurements_by_pair_and_preserves_scope_order() {
    let contexts = [
        context(&[300, 42], &[&[1, 2]]),
        context(&[42, 300], &[&[0, 1]]),
        context(&[300, 42], &[&[1, 0]]),
        context(&[7], &[&[9]]),
    ];
    let result = minimum_support_gluing(&contexts).unwrap().unwrap();
    assert_eq!(result.mismatch_count, 2);
    assert_eq!(result.global, None);
    let consistent = [
        context(&[300, 42], &[&[1, 0]]),
        context(&[42, 300], &[&[0, 1]]),
        context(&[7], &[&[9]]),
    ];
    let result = minimum_support_gluing(&consistent).unwrap().unwrap();
    assert_eq!(result.mismatch_count, 0);
    assert_eq!(
        result.global,
        Some(BTreeMap::from([(7, 9), (42, 0), (300, 1)]))
    );
}

#[test]
fn admission_on_the_cover_can_hold_without_any_context_containing_it() {
    let contexts = [
        context(&[2, 4], &[&[0, 1], &[1, 0]]),
        context(&[5], &[&[9]]),
    ];
    let assignment = BTreeMap::from([(2, 0), (4, 1), (5, 9)]);
    assert!(partial_support_is_locally_admitted(&contexts, &assignment).unwrap());
    assert!(partial_support_is_locally_admitted(&contexts, &BTreeMap::from([(4, 0)])).unwrap());
    assert!(
        !partial_support_is_locally_admitted(&contexts, &BTreeMap::from([(2, 0), (4, 0)])).unwrap()
    );
}

#[test]
fn validates_context_shapes_and_distinguishes_empty_inputs() {
    assert_eq!(
        minimum_support_gluing(&[]),
        Ok(Some(GluingOptimum {
            choices: vec![],
            mismatch_count: 0,
            global: Some(BTreeMap::new())
        }))
    );
    assert_eq!(minimum_support_gluing(&[context(&[0], &[])]), Ok(None));
    assert_eq!(
        minimum_support_gluing(&[context(&[0], &[]), context(&[1, 1], &[&[0, 0]])]),
        Err(SupportGluingError::DuplicateMeasurement {
            context: 1,
            measurement: 1
        })
    );
    assert_eq!(
        minimum_support_gluing(&[context(&[1, 2], &[&[0]])]),
        Err(SupportGluingError::SectionLength {
            context: 0,
            section: 0,
            expected: 2,
            actual: 1
        })
    );
    let empty_scope = minimum_support_gluing(&[context(&[], &[&[]])])
        .unwrap()
        .unwrap();
    assert_eq!(empty_scope.choices, [0]);
    assert_eq!(empty_scope.global, Some(BTreeMap::new()));
}
