use inquiry_boundary::deficiency_lp::{
    elimination_bags, fill_free_bags, probabilistic_join_forest,
    repair_probabilistic_common_separator, repair_probabilistic_pair, search_elimination_bags,
    solve_componentwise_gluing, BagDecomposition, Certificate, CommonSeparatorError,
    EliminationError, ForestRepairError, ForestRepairLp, GluingContext, JoinLawError,
    ProbabilisticGluingError, ProbabilisticGluingLp, SeparatorPackingError,
    SeparatorPackingProblem, SolveError, SolveLimits,
};
use inquiry_boundary::BigInt;
use num_rational::BigRational;

const LIMITS: SolveLimits = SolveLimits {
    tableau_cells: 50_000,
    pivots: 500,
};

fn q(n: i32, d: i32) -> BigRational {
    BigRational::new(n.into(), d.into())
}

fn ctx(measurements: &[usize], probabilities: Vec<BigRational>) -> GluingContext {
    GluingContext {
        measurements: measurements.to_vec(),
        probabilities,
    }
}

#[test]
fn fractional_separator_packing_improves_on_every_integral_matching() {
    let contexts = [
        ctx(&[0], vec![q(1, 1), q(0, 1), q(0, 1)]),
        ctx(&[0], vec![q(0, 1), q(1, 1), q(0, 1)]),
        ctx(&[0], vec![q(0, 1), q(0, 1), q(1, 1)]),
    ];
    let capacities = [q(1, 1), q(1, 1), q(1, 1)];
    let pairs = [(0, 1), (1, 2), (0, 2)];
    let packing = SeparatorPackingProblem::new(1, 3, &contexts, &capacities, &pairs).unwrap();
    assert_eq!(packing.discrepancies(), &[q(2, 1), q(2, 1), q(2, 1)]);
    let optimum = packing.solve(LIMITS).unwrap();
    assert_eq!(optimum.weights, [q(1, 2), q(1, 2), q(1, 2)]);
    assert_eq!(optimum.covering_prices, capacities);
    assert_eq!(optimum.bound.loads, capacities);
    assert_eq!(optimum.bound.lower_bound, q(3, 1));
    assert_eq!(
        packing.verify_optimum(&optimum.weights, &optimum.covering_prices),
        Ok(optimum.bound)
    );
    for edge in 0..pairs.len() {
        let mut weights = vec![BigRational::ZERO; pairs.len()];
        weights[edge] = q(1, 1);
        assert_eq!(packing.evaluate(&weights).unwrap().lower_bound, q(2, 1));
    }
    let full = ProbabilisticGluingLp::new(1, 3, &contexts, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(full.optimum.unweighted_l1, q(4, 1));
}

#[test]
fn separator_packing_replays_rational_capacities_and_rejects_invalid_certificates() {
    let contexts = [
        ctx(&[0], vec![q(1, 3), q(2, 3)]),
        ctx(&[0, 1], vec![q(2, 3), q(0, 1), q(1, 3), q(0, 1)]),
    ];
    let capacities = [q(1, 4), q(3, 5)];
    let packing = SeparatorPackingProblem::new(2, 2, &contexts, &capacities, &[(1, 0)]).unwrap();
    let optimum = packing.solve(LIMITS).unwrap();
    assert_eq!(optimum.weights, [q(1, 4)]);
    assert_eq!(optimum.covering_prices, [q(2, 3), q(0, 1)]);
    assert_eq!(optimum.bound.lower_bound, q(1, 6));
    assert_eq!(
        packing.evaluate(&[q(1, 3)]),
        Err(SeparatorPackingError::CapacityExceeded(0))
    );
    assert_eq!(
        packing.evaluate(&[q(-1, 4)]),
        Err(SeparatorPackingError::NegativeWeight(0))
    );
    assert_eq!(
        packing.verify_optimum(&optimum.weights, &[q(1, 3), q(0, 1)]),
        Err(SeparatorPackingError::UncoveredEdge(0))
    );
    assert_eq!(
        packing.verify_optimum(&[q(0, 1)], &optimum.covering_prices),
        Err(SeparatorPackingError::ValueMismatch)
    );
    assert_eq!(
        packing.solve(SolveLimits {
            tableau_cells: 1,
            pivots: LIMITS.pivots
        }),
        Err(SeparatorPackingError::Solver(SolveError::TableauSizeLimit))
    );
    assert!(matches!(
        SeparatorPackingProblem::new(2, 2, &contexts, &capacities, &[(0, 2)]),
        Err(SeparatorPackingError::InvalidEndpoint {
            edge: 0,
            context: 2
        })
    ));
    assert!(matches!(
        SeparatorPackingProblem::new(2, 2, &contexts, &capacities, &[(1, 1)]),
        Err(SeparatorPackingError::SelfEdge(0))
    ));
    let zero_capacity = [q(0, 1), q(0, 1)];
    let packing = SeparatorPackingProblem::new(2, 2, &contexts, &zero_capacity, &[(1, 0)]).unwrap();
    assert_eq!(packing.solve(LIMITS).unwrap().bound.lower_bound, q(0, 1));
}

#[test]
fn separator_packing_only_prices_marginal_discrepancies() {
    let equal = vec![q(1, 2), q(0, 1), q(0, 1), q(1, 2)];
    let different = vec![q(0, 1), q(1, 2), q(1, 2), q(0, 1)];
    let contexts = [
        ctx(&[0, 1], equal.clone()),
        ctx(&[1, 2], equal),
        ctx(&[2, 0], different),
    ];
    let capacities = [q(1, 1), q(1, 1), q(1, 1)];
    let pairs = [(0, 1), (1, 2), (0, 2)];
    let packing = SeparatorPackingProblem::new(130, 2, &contexts, &capacities, &pairs).unwrap();
    assert_eq!(
        packing.solve(LIMITS).unwrap().bound.lower_bound,
        BigRational::ZERO
    );
    let empty = SeparatorPackingProblem::new(130, 2, &contexts, &capacities, &[]).unwrap();
    assert_eq!(empty.solve(LIMITS).unwrap().pivots, 0);
    let full = ProbabilisticGluingLp::new(3, 2, &contexts, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert!(full.optimum.unweighted_l1 > BigRational::ZERO);
}

#[test]
fn common_separator_matches_the_full_lp_even_when_cell_medians_sum_to_zero() {
    let point = |cell| {
        let mut law = vec![BigRational::ZERO; 9];
        law[cell] = q(1, 1);
        law
    };
    let contexts = [
        ctx(&[2, 0], point(1)),
        ctx(&[1, 2], point(7)),
        ctx(&[3, 2], point(5)),
    ];
    let repair =
        repair_probabilistic_common_separator(4, 3, &contexts, &[q(1, 1), q(1, 1), q(1, 1)])
            .unwrap();
    assert_eq!(repair.separator, [2]);
    assert_eq!(repair.separator_marginal, [q(1, 1), q(0, 1), q(0, 1)]);
    assert_eq!(repair.weighted_l1, q(4, 1));
    let joint: Vec<_> = (0..81)
        .map(|mut cell| {
            let mut word = [0; 4];
            for coordinate in word.iter_mut().rev() {
                *coordinate = cell % 3;
                cell /= 3;
            }
            repair.joint.probability(&word).unwrap()
        })
        .collect();
    assert_eq!(joint.iter().sum::<BigRational>(), q(1, 1));
    assert_eq!(
        direct_marginals(4, 3, &joint, &contexts),
        repair.marginals.concat()
    );
    let full = ProbabilisticGluingLp::new(4, 3, &contexts, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(full.optimum.unweighted_l1, repair.weighted_l1);

    let weighted =
        repair_probabilistic_common_separator(4, 3, &contexts, &[q(1, 1), q(2, 1), q(5, 2)])
            .unwrap();
    assert_eq!(weighted.separator_marginal, [q(0, 1), q(0, 1), q(1, 1)]);
    assert_eq!(weighted.weighted_l1, q(6, 1));
    assert_eq!(weighted.joint.probability(&[0, 0, 2, 1]), Some(q(1, 1)));
}

#[test]
fn common_separator_checks_private_overlap_and_handles_large_ambient_spaces() {
    let contexts = [
        ctx(&[129, 0], vec![q(1, 4), q(1, 4), q(1, 2), q(0, 1)]),
        ctx(&[1, 129], vec![q(1, 8), q(1, 2), q(1, 8), q(1, 4)]),
        ctx(&[129], vec![q(1, 4), q(3, 4)]),
    ];
    let weights = [q(0, 1), q(1, 3), q(1, 2)];
    let repair = repair_probabilistic_common_separator(130, 2, &contexts, &weights).unwrap();
    assert_eq!(repair.separator, [129]);
    assert_eq!(repair.separator_marginal, [q(1, 4), q(3, 4)]);
    assert_eq!(repair.weighted_l1, q(0, 1));
    assert_eq!(repair.marginals[0], [q(1, 8), q(1, 8), q(3, 4), q(0, 1)]);
    let mut word = [0; 130];
    word[129] = 1;
    assert_eq!(repair.joint.probability(&word), Some(q(1, 2)));
    word[2] = 1;
    assert_eq!(repair.joint.probability(&word), Some(BigRational::ZERO));
    let invalid = [
        contexts[0].clone(),
        contexts[0].clone(),
        contexts[2].clone(),
    ];
    assert!(matches!(
        repair_probabilistic_common_separator(130, 2, &invalid, &weights),
        Err(CommonSeparatorError::SharedPrivateMeasurement {
            context: 1,
            measurement: 0
        })
    ));
    let empty = repair_probabilistic_common_separator(0, 1, &[], &[]).unwrap();
    assert_eq!(empty.separator_marginal, [q(1, 1)]);
    assert_eq!(empty.joint.probability(&[]), Some(q(1, 1)));
}

#[test]
fn local_forest_lp_matches_full_repair_on_distinct_separators() {
    let point = |size, cell| {
        let mut law = vec![BigRational::ZERO; size];
        law[cell] = q(1, 1);
        law
    };
    let contexts = [
        ctx(&[2, 0, 1], point(8, 6)),
        ctx(&[3, 1, 2], point(8, 4)),
        ctx(&[3, 4], point(4, 1)),
        ctx(&[5], vec![q(1, 3), q(2, 3)]),
    ];
    let parents = [None, Some(0), Some(1), None];
    let unit = [1, 1, 1, 1].map(|n| q(n, 1));
    let lp = ForestRepairLp::new(6, 2, &contexts, &parents, &unit, LIMITS).unwrap();
    let optimum = lp.solve(LIMITS).unwrap();
    let global = ProbabilisticGluingLp::new(6, 2, &contexts, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(optimum.optimum.weighted_l1, q(2, 1));
    assert_eq!(optimum.optimum.weighted_l1, global.optimum.unweighted_l1);
    let verified = lp.verify(optimum.certificate()).unwrap();
    assert_eq!(verified.marginals, optimum.optimum.marginals);
    let joint: Vec<_> = (0..64)
        .map(|index| {
            let word = [5, 4, 3, 2, 1, 0].map(|shift| (index >> shift) & 1);
            verified.joint.probability(&word).unwrap()
        })
        .collect();
    assert_eq!(joint.iter().sum::<BigRational>(), q(1, 1));
    assert_eq!(
        direct_marginals(6, 2, &joint, &contexts),
        verified
            .marginals
            .iter()
            .flat_map(|c| c.probabilities.clone())
            .collect::<Vec<_>>()
    );
    let certificate = optimum.certificate();
    let mut tampered = certificate.primal.to_vec();
    tampered[0] += 1;
    assert!(matches!(
        lp.verify(Certificate {
            primal: &tampered,
            ..certificate
        }),
        Err(ForestRepairError::Solver(SolveError::Certificate(_)))
    ));

    let weights = [q(1, 3), q(1, 1), q(1, 2), q(0, 1)];
    let weighted = ForestRepairLp::new(130, 2, &contexts, &parents, &weights, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    // The two conflicting edges charge weights 1/3 and 1/2 and share a
    // middle context of weight 1. Keeping that context attains their bound.
    assert_eq!(weighted.optimum.weighted_l1, q(5, 3));
    assert_eq!(weighted.optimum.marginals[1], contexts[1]);
    assert_eq!(
        weighted.optimum.joint.probability(&[0; 130]),
        Some(BigRational::ZERO)
    );
}

#[test]
fn local_forest_lp_validates_topology_and_resource_bounds() {
    let point = vec![q(1, 1), q(0, 1), q(0, 1), q(0, 1)];
    let cycle = [
        ctx(&[0, 1], point.clone()),
        ctx(&[1, 2], point.clone()),
        ctx(&[2, 0], point),
    ];
    let weights = [1, 1, 1].map(|n| q(n, 1));
    assert!(matches!(
        ForestRepairLp::new(3, 2, &cycle, &[None, Some(0), Some(1)], &weights, LIMITS),
        Err(ForestRepairError::Order(JoinLawError::UncoveredOverlap {
            context: 2,
            measurement: 0
        }))
    ));
    let empty = ForestRepairLp::new(0, 1, &[], &[], &[], LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(empty.optimum.joint.probability(&[]), Some(q(1, 1)));
    assert_eq!(empty.optimum.weighted_l1, BigRational::ZERO);
    let small = SolveLimits {
        tableau_cells: 1,
        pivots: LIMITS.pivots,
    };
    assert!(matches!(
        ForestRepairLp::new(3, 2, &cycle[..2], &[None, Some(0)], &weights[..2], small),
        Err(ForestRepairError::Solver(SolveError::TableauSizeLimit))
    ));
    let exhausted = SolveLimits {
        tableau_cells: LIMITS.tableau_cells,
        pivots: 0,
    };
    let feasible = ForestRepairLp::new(
        3,
        2,
        &cycle[..2],
        &[None, Some(0)],
        &weights[..2],
        exhausted,
    )
    .unwrap();
    assert!(matches!(
        feasible.solve(exhausted),
        Err(ForestRepairError::Solver(SolveError::PivotLimit))
    ));
}

fn chsh(losses: [BigRational; 4]) -> Vec<GluingContext> {
    losses
        .into_iter()
        .enumerate()
        .map(|(setting, lose)| {
            let lose = lose / q(2, 1);
            let win = q(1, 2) - &lose;
            let probabilities = if setting == 3 {
                vec![lose.clone(), win.clone(), win, lose]
            } else {
                vec![win.clone(), lose.clone(), lose, win]
            };
            ctx(&[setting / 2, 2 + setting % 2], probabilities)
        })
        .collect()
}

#[test]
fn containing_bags_recover_both_cyclic_chsh_optima_and_replay_the_joint() {
    let weights = [1, 1, 1, 1].map(|n| q(n, 1));
    for (contexts, expected) in [
        (chsh(std::array::from_fn(|_| q(3, 20))), q(4, 5)),
        (chsh([q(1, 10), q(1, 10), q(1, 10), q(81, 250)]), q(94, 125)),
    ] {
        let problem = ForestRepairLp::with_bags(
            130,
            2,
            &contexts,
            &weights,
            BagDecomposition {
                scopes: vec![&[3, 0, 2], &[2, 3, 1]],
                parents: &[None, Some(0)],
                assigned_bags: vec![0, 0, 1, 1],
            },
            LIMITS,
        )
        .unwrap();
        let solved = problem.solve(LIMITS).unwrap();
        let verified = problem.verify(solved.certificate()).unwrap();
        let full_lp = ProbabilisticGluingLp::new(4, 2, &contexts, LIMITS)
            .unwrap()
            .solve(LIMITS)
            .unwrap();
        assert_eq!(verified.weighted_l1, expected);
        assert_eq!(verified.weighted_l1, full_lp.optimum.unweighted_l1);
        let joint: Vec<_> = (0..16)
            .map(|index| {
                let mut word = [0; 130];
                word[..4].copy_from_slice(&[3, 2, 1, 0].map(|shift| (index >> shift) & 1));
                verified.joint.probability(&word).unwrap()
            })
            .collect();
        assert_eq!(joint.iter().sum::<BigRational>(), q(1, 1));
        assert_eq!(
            direct_marginals(4, 2, &joint, &contexts),
            verified
                .marginals
                .iter()
                .flat_map(|local| local.probabilities.clone())
                .collect::<Vec<_>>()
        );
        let mut outside = [0; 130];
        outside[129] = 1;
        assert_eq!(
            verified.joint.probability(&outside),
            Some(BigRational::ZERO)
        );
    }
}

#[test]
fn containing_bags_validate_assignment_and_score_each_observation() {
    let contexts = [
        ctx(&[0], vec![q(1, 1), q(0, 1)]),
        ctx(&[0], vec![q(0, 1), q(1, 1)]),
    ];
    let weights = [q(1, 4), q(2, 3)];
    let build = |assigned_bags| {
        ForestRepairLp::with_bags(
            2,
            2,
            &contexts,
            &weights,
            BagDecomposition {
                scopes: vec![&[1, 0]],
                parents: &[None],
                assigned_bags,
            },
            LIMITS,
        )
    };
    let optimum = build(vec![0, 0]).unwrap().solve(LIMITS).unwrap();
    assert_eq!(optimum.optimum.weighted_l1, q(1, 2));
    assert_eq!(optimum.optimum.marginals, vec![contexts[1].clone(); 2]);
    assert!(matches!(
        build(vec![0]),
        Err(ForestRepairError::AssignmentCount {
            expected: 2,
            actual: 1
        })
    ));
    assert!(matches!(
        build(vec![0, 1]),
        Err(ForestRepairError::UnknownBag { target: 1, bag: 1 })
    ));
    assert!(matches!(
        ForestRepairLp::with_bags(
            2,
            2,
            &contexts,
            &weights,
            BagDecomposition {
                scopes: vec![&[1]],
                parents: &[None],
                assigned_bags: vec![0, 0]
            },
            LIMITS
        ),
        Err(ForestRepairError::TargetOutsideBag {
            target: 0,
            bag: 0,
            measurement: 0
        })
    ));
}

#[test]
fn elimination_order_builds_chsh_bags_and_exact_repair() {
    let contexts = chsh([q(1, 10), q(1, 10), q(1, 10), q(81, 250)]);
    let weights = [1, 1, 1, 1].map(|n| q(n, 1));
    let bags = elimination_bags(130, &contexts, &[0, 1, 2, 3], 3).unwrap();
    assert_eq!(bags.max_bag_size(), 3);
    let decomposition = bags.as_decomposition();
    assert_eq!(
        decomposition.scopes,
        [&[3][..], &[2, 3], &[1, 2, 3], &[0, 2, 3]]
    );
    assert_eq!(decomposition.parents, &[None, Some(0), Some(1), Some(1)]);
    assert_eq!(decomposition.assigned_bags, [3, 3, 2, 2]);
    let lp = ForestRepairLp::with_bags(130, 2, &contexts, &weights, decomposition, LIMITS).unwrap();
    let solution = lp.solve(LIMITS).unwrap();
    let optimum = lp.verify(solution.certificate()).unwrap();
    assert_eq!(optimum.weighted_l1, q(94, 125));
    let joint: Vec<_> = (0..16)
        .map(|index| {
            let mut word = [0; 130];
            word[..4].copy_from_slice(&[3, 2, 1, 0].map(|shift| (index >> shift) & 1));
            optimum.joint.probability(&word).unwrap()
        })
        .collect();
    assert_eq!(joint.iter().sum::<BigRational>(), q(1, 1));
    assert_eq!(
        direct_marginals(4, 2, &joint, &contexts),
        optimum
            .marginals
            .iter()
            .flat_map(|local| local.probabilities.clone())
            .collect::<Vec<_>>()
    );
}

#[test]
fn elimination_checks_order_coverage_size_and_empty_observations() {
    let contexts: Vec<_> = (1..5)
        .map(|leaf| ctx(&[0, leaf], vec![q(1, 4); 4]))
        .collect();
    let small = elimination_bags(6, &contexts, &[1, 2, 3, 4, 0, 5], 2).unwrap();
    assert_eq!(small.max_bag_size(), 2);
    assert_eq!(
        small
            .as_decomposition()
            .parents
            .iter()
            .filter(|p| p.is_none())
            .count(),
        2
    );
    assert!(matches!(
        elimination_bags(6, &contexts, &[0, 1, 2, 3, 4], 2),
        Err(EliminationError::BagSizeLimit {
            measurement: 0,
            size: 5,
            limit: 2
        })
    ));
    assert!(matches!(
        elimination_bags(6, &contexts, &[0, 1, 2, 4], 5),
        Err(EliminationError::MissingOrderMeasurement {
            context: 2,
            measurement: 3
        })
    ));
    assert!(matches!(
        elimination_bags(6, &contexts, &[1, 2, 2], 5),
        Err(EliminationError::DuplicateOrderMeasurement {
            position: 2,
            measurement: 2
        })
    ));
    assert!(matches!(
        elimination_bags(6, &contexts, &[6], 5),
        Err(EliminationError::UnknownOrderMeasurement {
            position: 0,
            measurement: 6
        })
    ));

    let empty = [ctx(&[], vec![q(1, 1)])];
    let empty_bag = elimination_bags(0, &empty, &[], 0).unwrap();
    let weights = [q(2, 3)];
    let solution =
        ForestRepairLp::with_bags(0, 2, &empty, &weights, empty_bag.as_decomposition(), LIMITS)
            .unwrap()
            .solve(LIMITS)
            .unwrap();
    assert_eq!(solution.optimum.weighted_l1, BigRational::ZERO);
    assert_eq!(solution.optimum.joint.probability(&[]), Some(q(1, 1)));
}

#[test]
fn every_four_vertex_graph_and_order_builds_a_valid_decomposition() {
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let orders: Vec<_> = (0..256)
        .map(|word| [0, 2, 4, 6].map(|shift| (word >> shift) & 3))
        .filter(|order| order.iter().fold(0, |mask, vertex| mask | (1 << vertex)) == 15)
        .collect();
    assert_eq!(orders.len(), 24);
    for mask in 0..64 {
        let observed: Vec<_> = edges
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, &(a, b))| ctx(&[a, b], vec![q(1, 1)]))
            .collect();
        for order in &orders {
            let generated = elimination_bags(4, &observed, order, 4).unwrap();
            let decomp = generated.as_decomposition();
            let bag_laws: Vec<_> = decomp
                .scopes
                .iter()
                .map(|scope| ctx(scope, vec![q(1, 1)]))
                .collect();
            probabilistic_join_forest(4, 1, &bag_laws, decomp.parents).unwrap();
            for (observed, host) in observed.iter().zip(decomp.assigned_bags) {
                assert!(observed
                    .measurements
                    .iter()
                    .all(|m| decomp.scopes[host].contains(m)));
            }
        }
    }
}

#[test]
fn fill_free_recognition_matches_all_orders_on_four_vertices() {
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let orders: Vec<_> = (0..256)
        .map(|word| [0, 2, 4, 6].map(|shift| (word >> shift) & 3))
        .filter(|order| order.iter().fold(0, |mask, vertex| mask | (1 << vertex)) == 15)
        .collect();
    for mask in 0..64 {
        let mut graph = [[false; 4]; 4];
        let mut contexts: Vec<_> = (0..4).map(|m| ctx(&[m], vec![q(1, 1)])).collect();
        for (i, &(a, b)) in edges.iter().enumerate() {
            if mask & (1 << i) != 0 {
                graph[a][b] = true;
                graph[b][a] = true;
                contexts.push(ctx(&[a, b], vec![q(1, 1)]));
            }
        }
        let exists = orders.iter().any(|order| {
            order.iter().enumerate().all(|(i, &v)| {
                let later = &order[i + 1..];
                later.iter().all(|&a| {
                    later
                        .iter()
                        .all(|&b| a == b || !graph[v][a] || !graph[v][b] || graph[a][b])
                })
            })
        });
        let result = fill_free_bags(4, &contexts, 4);
        assert_eq!(result.is_ok(), exists, "graph mask {mask}");
        if let Ok(result) = result {
            let best = orders
                .iter()
                .map(|order| {
                    elimination_bags(4, &contexts, order, 4)
                        .unwrap()
                        .max_bag_size()
                })
                .min()
                .unwrap();
            assert_eq!(result.max_bag_size(), best, "graph mask {mask}");
            let layout = result.as_decomposition();
            let weights = vec![q(1, 1); contexts.len()];
            ForestRepairLp::with_bags(4, 1, &contexts, &weights, layout, LIMITS).unwrap();
        } else {
            assert!(matches!(
                result,
                Err(EliminationError::NoFillFreeOrder { .. })
            ));
        }
    }
}

#[test]
fn fill_free_reports_scope_obstruction_and_clique_size() {
    let cycle = chsh(std::array::from_fn(|_| q(3, 20)));
    assert!(matches!(fill_free_bags(130, &cycle, 4),
        Err(EliminationError::NoFillFreeOrder { remaining }) if remaining == [0, 1, 2, 3]));
    let triangle = [
        ctx(&[0, 1], vec![]),
        ctx(&[1, 2], vec![]),
        ctx(&[0, 2], vec![]),
    ];
    assert!(matches!(
        fill_free_bags(3, &triangle, 2),
        Err(EliminationError::BagSizeLimit {
            size: 3,
            limit: 2,
            ..
        })
    ));
}

#[test]
fn exact_elimination_finds_fill_at_the_minimum_cycle_cap() {
    let cycle = chsh(std::array::from_fn(|_| q(3, 20)));
    let (order, bags) = search_elimination_bags(130, &cycle, 3).unwrap();
    assert_eq!(order, [0, 1, 2, 3]);
    assert_eq!(bags.max_bag_size(), 3);
    assert!(matches!(
        search_elimination_bags(130, &cycle, 2),
        Err(EliminationError::NoOrderWithinBagSize { limit: 2 })
    ));
}

#[test]
fn exact_elimination_advances_past_an_order_that_exceeds_the_cap() {
    let star = [
        ctx(&[0, 1], vec![]),
        ctx(&[0, 2], vec![]),
        ctx(&[0, 3], vec![]),
    ];
    let (order, bags) = search_elimination_bags(4, &star, 2).unwrap();
    assert_eq!(order, [1, 2, 0, 3]);
    assert_eq!(bags.max_bag_size(), 2);
    assert!(elimination_bags(4, &star, &order, 2).is_ok());
}

#[test]
fn exact_elimination_distinguishes_empty_and_invalid_scopes() {
    let (order, bags) = search_elimination_bags(130, &[ctx(&[], vec![])], 0).unwrap();
    assert!(order.is_empty());
    assert_eq!(bags.max_bag_size(), 0);
    assert!(matches!(
        search_elimination_bags(1, &[ctx(&[1], vec![])], 0),
        Err(EliminationError::InvalidScope(_))
    ));
}

fn direct_marginals(
    measurements: usize,
    outcomes: usize,
    joint: &[BigRational],
    contexts: &[GluingContext],
) -> Vec<BigRational> {
    let mut cells: Vec<Vec<BigRational>> = contexts
        .iter()
        .map(|scope| vec![BigRational::ZERO; scope.probabilities.len()])
        .collect();
    for (index, mass) in joint.iter().enumerate() {
        let mut word = vec![0; measurements];
        let mut remaining = index;
        for coordinate in word.iter_mut().rev() {
            *coordinate = remaining % outcomes;
            remaining /= outcomes;
        }
        for (target, context) in cells.iter_mut().zip(contexts) {
            let selected = context
                .measurements
                .iter()
                .fold(0, |cell, &m| cell * outcomes + word[m]);
            target[selected] += mass;
        }
    }
    cells.into_iter().flatten().collect()
}

#[test]
fn componentwise_repair_matches_the_full_lp_and_replays_each_certificate() {
    let contexts = [
        ctx(&[3, 0], vec![q(1, 4), q(1, 4), q(0, 1), q(1, 2)]),
        ctx(&[2], vec![q(2, 5), q(3, 5)]),
        ctx(&[], vec![q(1, 1)]),
        ctx(&[0, 4], vec![q(1, 4), q(0, 1), q(1, 4), q(1, 2)]),
        ctx(&[4], vec![q(4, 5), q(1, 5)]),
        ctx(&[2], vec![q(3, 5), q(2, 5)]),
    ];
    let repair = solve_componentwise_gluing(5, 2, &contexts, LIMITS).unwrap();
    let full = ProbabilisticGluingLp::new(5, 2, &contexts, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(repair.unweighted_l1, full.optimum.unweighted_l1);
    assert_eq!(repair.unweighted_l1, q(1, 1));
    let blocks = repair.components();
    assert_eq!(blocks.len(), 2);
    assert_eq!(blocks[0].measurements, [0, 3, 4]);
    assert_eq!(blocks[0].contexts, [0, 3, 4]);
    assert_eq!(blocks[1].measurements, [2]);
    assert_eq!(blocks[1].contexts, [1, 5]);
    for block in blocks {
        let local: Vec<_> = block
            .contexts
            .iter()
            .map(|&i| {
                let local_scope: Vec<_> = contexts[i]
                    .measurements
                    .iter()
                    .map(|m| block.measurements.iter().position(|v| v == m).unwrap())
                    .collect();
                ctx(&local_scope, contexts[i].probabilities.clone())
            })
            .collect();
        let problem =
            ProbabilisticGluingLp::new(block.measurements.len(), 2, &local, LIMITS).unwrap();
        assert_eq!(
            problem.verify(block.solution.certificate()).unwrap(),
            block.solution.optimum
        );
    }
    assert_eq!(
        repair.pivots,
        blocks
            .iter()
            .map(|block| block.solution.pivots)
            .sum::<usize>()
    );
    let joint: Vec<_> = (0..32)
        .map(|n| {
            let word: Vec<_> = (0..5).rev().map(|bit| (n >> bit) & 1).collect();
            repair.probability(&word).unwrap()
        })
        .collect();
    assert_eq!(joint.iter().sum::<BigRational>(), q(1, 1));
    assert!(joint.iter().all(|mass| *mass >= BigRational::ZERO));
    assert_eq!(direct_marginals(5, 2, &joint, &contexts), repair.marginals);
    let cost: BigRational = repair
        .marginals
        .iter()
        .zip(contexts.iter().flat_map(|row| &row.probabilities))
        .map(|(a, b)| {
            let error = a - b;
            error.clone().max(-error)
        })
        .sum();
    assert_eq!(cost, repair.unweighted_l1);
    assert_eq!(
        repair.probability(&[0, 1, 0, 0, 0]),
        Some(BigRational::ZERO)
    );
    assert_eq!(repair.probability(&[0, 2, 0, 0, 0]), None);
    assert_eq!(repair.probability(&[0; 4]), None);
}

#[test]
fn independent_components_avoid_global_enumeration_and_share_the_pivot_limit() {
    let n = 130;
    let contexts: Vec<_> = (0..n).map(|i| ctx(&[i], vec![q(1, 2), q(1, 2)])).collect();
    let limits = SolveLimits {
        tableau_cells: 1_000,
        pivots: 20_000,
    };
    assert!(matches!(
        ProbabilisticGluingLp::new(n, 2, &contexts, limits),
        Err(ProbabilisticGluingError::Solver(
            SolveError::TableauSizeLimit
        ))
    ));
    let repair = solve_componentwise_gluing(n, 2, &contexts, limits).unwrap();
    assert_eq!(repair.components().len(), n);
    assert_eq!(repair.unweighted_l1, BigRational::ZERO);
    assert_eq!(repair.marginals, vec![q(1, 2); 2 * n]);
    assert_eq!(
        repair.probability(&vec![1; n]),
        Some(BigRational::new(1.into(), BigInt::from(1) << n))
    );
    assert!(repair.pivots > 0);
    assert!(matches!(
        solve_componentwise_gluing(
            n,
            2,
            &contexts,
            SolveLimits {
                pivots: repair.pivots - 1,
                ..limits
            }
        ),
        Err(ProbabilisticGluingError::Solver(SolveError::PivotLimit))
    ));
}

#[test]
fn empty_contexts_are_repaired_without_a_tableau_and_input_is_still_validated() {
    let limits = SolveLimits {
        tableau_cells: 0,
        pivots: 0,
    };
    let repair = solve_componentwise_gluing(2, 2, &[ctx(&[], vec![q(1, 1)])], limits).unwrap();
    assert!(repair.components().is_empty());
    assert_eq!(repair.marginals, [q(1, 1)]);
    assert_eq!(repair.unweighted_l1, BigRational::ZERO);
    assert_eq!(repair.pivots, 0);
    assert_eq!(repair.probability(&[0, 0]), Some(q(1, 1)));
    assert_eq!(repair.probability(&[1, 0]), Some(BigRational::ZERO));
    assert!(matches!(
        solve_componentwise_gluing(0, 0, &[], limits),
        Err(ProbabilisticGluingError::EmptyAlphabet)
    ));
    assert!(matches!(
        solve_componentwise_gluing(2, 2, &[ctx(&[], vec![q(1, 2)])], limits),
        Err(ProbabilisticGluingError::NonunitContext { context: 0 })
    ));
    assert!(matches!(
        solve_componentwise_gluing(2, 2, &[ctx(&[0], vec![q(1, 2), q(1, 2)])], limits),
        Err(ProbabilisticGluingError::Solver(
            SolveError::TableauSizeLimit
        ))
    ));
}

#[test]
fn join_recovers_reordered_multi_measurement_marginals_and_zero_fibers() {
    let scopes = [vec![2, 0, 1], vec![3, 1, 2], vec![0, 4, 2], vec![], vec![5]];
    let targets = scopes
        .into_iter()
        .map(|measurements| {
            let mut probabilities = vec![BigRational::ZERO; 3_usize.pow(measurements.len() as u32)];
            for (word, mass) in [
                ([0, 0, 0, 1, 2, 1], q(1, 6)),
                ([1, 0, 0, 2, 0, 2], q(1, 3)),
                ([2, 1, 2, 0, 1, 1], q(1, 2)),
            ] {
                let cell = measurements.iter().fold(0, |i, &m| 3 * i + word[m]);
                probabilities[cell] += mass;
            }
            ctx(&measurements, probabilities)
        })
        .collect::<Vec<_>>();
    let law = probabilistic_join_forest(7, 3, &targets, &[None, Some(0), Some(0), None, Some(3)])
        .unwrap();
    let joint: Vec<_> = (0..3_usize.pow(7))
        .map(|mut cell| {
            let mut word = [0; 7];
            for x in word.iter_mut().rev() {
                *x = cell % 3;
                cell /= 3;
            }
            law.probability(&word).unwrap()
        })
        .collect();
    assert_eq!(joint.iter().sum::<BigRational>(), q(1, 1));
    assert!(joint.iter().all(|p| *p >= BigRational::ZERO));
    assert_eq!(
        direct_marginals(7, 3, &joint, &targets),
        targets
            .iter()
            .flat_map(|c| c.probabilities.clone())
            .collect::<Vec<_>>()
    );
    assert_eq!(law.probability(&[0, 0, 0, 2, 2, 1, 0]), Some(q(2, 27)));
    assert_eq!(law.probability(&[0, 0, 0, 2, 2, 1, 1]), Some(q(0, 1)));
    assert_eq!(law.probability(&[0, 2, 0, 0, 0, 0, 0]), Some(q(0, 1)));
    assert_eq!(law.probability(&[3; 7]), None);
    assert_eq!(law.probability(&[0; 6]), None);
}

#[test]
fn join_reports_separator_mismatch_even_when_supports_glue() {
    let targets = [
        ctx(&[0], vec![q(1, 4), q(3, 4)]),
        ctx(&[0, 1], vec![q(1, 4); 4]),
    ];
    assert_eq!(
        probabilistic_join_forest(2, 2, &targets, &[None, Some(0)]).unwrap_err(),
        JoinLawError::SeparatorMismatch {
            context: 1,
            parent: 0,
            cell: 0
        }
    );
    let optimum = ProbabilisticGluingLp::new(2, 2, &targets, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(optimum.optimum.unweighted_l1, q(1, 2));
}

#[test]
fn pair_repair_attains_separator_bound_with_reordered_and_zero_fibers() {
    let left = [1, 1, 1, 0, 1, 0, 0, 0].map(|n| q(n, 4));
    let right = [1, 0, 2, 2, 1, 0, 2, 0].map(|n| q(n, 8));
    let contexts = [
        ctx(&[0, 1, 2], left.to_vec()),
        ctx(&[3, 2, 0], right.to_vec()),
    ];
    let repaired = repair_probabilistic_pair(4, 2, &contexts).unwrap();
    let expected = [2, 2, 1, 0, 2, 0, 1, 0].map(|n| q(n, 8));
    assert_eq!(repaired.right_marginal, expected);
    assert_eq!(repaired.unweighted_l1, q(1, 1));
    let joint: Vec<_> = (0..16)
        .map(|word| {
            let bits = [3, 2, 1, 0].map(|shift| (word >> shift) & 1);
            repaired.joint.probability(&bits).unwrap()
        })
        .collect();
    assert_eq!(joint.iter().sum::<BigRational>(), q(1, 1));
    assert!(joint.iter().all(|mass| *mass >= BigRational::ZERO));
    assert_eq!(
        direct_marginals(4, 2, &joint, &contexts),
        [left, expected].concat()
    );
    let exact_lp = ProbabilisticGluingLp::new(4, 2, &contexts, LIMITS)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(exact_lp.optimum.unweighted_l1, repaired.unweighted_l1);
}

#[test]
fn pair_repair_handles_empty_and_full_separators_without_a_global_table() {
    let disjoint = [ctx(&[], vec![q(1, 1)]), ctx(&[129], vec![q(2, 3), q(1, 3)])];
    let repaired = repair_probabilistic_pair(130, 2, &disjoint).unwrap();
    assert_eq!(repaired.unweighted_l1, BigRational::ZERO);
    assert_eq!(repaired.right_marginal, disjoint[1].probabilities);
    let mut word = [0; 130];
    word[129] = 1;
    assert_eq!(repaired.joint.probability(&word), Some(q(1, 3)));
    word[1] = 1;
    assert_eq!(repaired.joint.probability(&word), Some(BigRational::ZERO));

    let same_scope = [
        ctx(&[129], vec![q(0, 1), q(1, 1)]),
        ctx(&[129], vec![q(1, 1), q(0, 1)]),
    ];
    let repaired = repair_probabilistic_pair(130, 2, &same_scope).unwrap();
    assert_eq!(repaired.unweighted_l1, q(2, 1));
    assert_eq!(repaired.right_marginal, same_scope[0].probabilities);
    assert!(matches!(
        repair_probabilistic_pair(129, 2, &same_scope),
        Err(ProbabilisticGluingError::UnknownMeasurement {
            context: 0,
            measurement: 129
        })
    ));
}

#[test]
fn join_certificate_rejects_cycles_and_invalid_inputs() {
    let equal = vec![q(1, 2), q(0, 1), q(0, 1), q(1, 2)];
    let different = vec![q(0, 1), q(1, 2), q(1, 2), q(0, 1)];
    let cycle = [
        ctx(&[0, 1], equal.clone()),
        ctx(&[1, 2], equal),
        ctx(&[2, 0], different),
    ];
    for (parent, measurement) in [(0, 2), (1, 0)] {
        assert_eq!(
            probabilistic_join_forest(3, 2, &cycle, &[None, Some(0), Some(parent)]).unwrap_err(),
            JoinLawError::UncoveredOverlap {
                context: 2,
                measurement
            },
        );
    }
    assert_eq!(
        probabilistic_join_forest(3, 2, &cycle, &[None]).unwrap_err(),
        JoinLawError::ParentCount {
            expected: 3,
            actual: 1
        }
    );
    assert_eq!(
        probabilistic_join_forest(3, 2, &cycle, &[Some(1), None, None]).unwrap_err(),
        JoinLawError::ParentNotEarlier {
            context: 0,
            parent: 1
        }
    );
    assert_eq!(
        probabilistic_join_forest(1, 2, &[ctx(&[0], vec![q(0, 1); 2])], &[None]).unwrap_err(),
        JoinLawError::InvalidTable(ProbabilisticGluingError::NonunitContext { context: 0 })
    );
    assert_eq!(
        probabilistic_join_forest(0, 0, &[], &[]).unwrap_err(),
        JoinLawError::InvalidTable(ProbabilisticGluingError::EmptyAlphabet)
    );
    assert_eq!(
        probabilistic_join_forest(0, 1, &[], &[])
            .unwrap()
            .probability(&[]),
        Some(q(1, 1))
    );
}

#[test]
fn compact_joint_handles_more_words_than_a_global_index_can_represent() {
    let measurements = 130;
    let contexts: Vec<_> = (0..measurements - 1)
        .map(|i| ctx(&[i, i + 1], vec![q(1, 4); 4]))
        .collect();
    let parents: Vec<_> = (0_usize..contexts.len())
        .map(|i| i.checked_sub(1))
        .collect();
    let joint = probabilistic_join_forest(measurements, 2, &contexts, &parents).unwrap();
    let expected = BigRational::new(1.into(), inquiry_boundary::BigInt::from(1) << measurements);
    assert_eq!(joint.probability(&vec![1; measurements]), Some(expected));
}

#[test]
fn exact_generic_lp_reproduces_both_archived_chsh_repairs() {
    for (contexts, cost) in [
        (chsh(std::array::from_fn(|_| q(3, 20))), q(4, 5)),
        (chsh([q(1, 10), q(1, 10), q(1, 10), q(81, 250)]), q(94, 125)),
    ] {
        let problem = ProbabilisticGluingLp::new(4, 2, &contexts, LIMITS).unwrap();
        let solution = problem.solve(LIMITS).unwrap();
        assert_eq!(solution.optimum.unweighted_l1, cost);
        assert_eq!(
            problem.verify(solution.certificate()).unwrap(),
            solution.optimum
        );
        let independent = direct_marginals(4, 2, &solution.optimum.joint, &contexts);
        assert_eq!(solution.optimum.marginals, independent);
        assert!(solution
            .optimum
            .joint
            .iter()
            .all(|p| *p >= BigRational::ZERO));
        assert_eq!(solution.optimum.joint.iter().sum::<BigRational>(), q(1, 1));
        let distance: BigRational = independent
            .into_iter()
            .zip(contexts.iter().flat_map(|context| &context.probabilities))
            .map(|(made, wanted)| {
                let error = made - wanted;
                error.clone().max(-error)
            })
            .sum();
        assert_eq!(distance, cost);
    }
}

#[test]
fn joint_witness_recovers_ordered_ternary_marginals_at_zero_cost() {
    let scopes = vec![
        ctx(&[2, 0], vec![q(0, 1); 9]),
        ctx(&[1, 2], vec![q(0, 1); 9]),
        ctx(&[0], vec![q(0, 1); 3]),
    ];
    let mut joint = vec![BigRational::ZERO; 27];
    joint[2] = q(1, 3);
    joint[19] = q(2, 3);
    let target = direct_marginals(3, 3, &joint, &scopes);
    let mut offset = 0;
    let contexts: Vec<_> = scopes
        .into_iter()
        .map(|scope| {
            let count = scope.probabilities.len();
            let prepared = ctx(&scope.measurements, target[offset..offset + count].to_vec());
            offset += count;
            prepared
        })
        .collect();
    let problem = ProbabilisticGluingLp::new(3, 3, &contexts, LIMITS).unwrap();
    let solution = problem.solve(LIMITS).unwrap();
    assert_eq!(solution.optimum.unweighted_l1, q(0, 1));
    assert_eq!(solution.optimum.marginals, target);
    assert_eq!(
        direct_marginals(3, 3, &solution.optimum.joint, &contexts),
        target
    );
}

#[test]
fn repair_accounts_for_contexts_with_inconsistent_marginals() {
    let contexts = [
        ctx(&[0], vec![q(1, 4), q(3, 4)]),
        ctx(&[0], vec![q(1, 2), q(1, 2)]),
    ];
    let problem = ProbabilisticGluingLp::new(1, 2, &contexts, LIMITS).unwrap();
    let solution = problem.solve(LIMITS).unwrap();
    assert_eq!(solution.optimum.unweighted_l1, q(1, 2));
    assert_eq!(
        solution.optimum.marginals[..2],
        solution.optimum.marginals[2..]
    );
}

#[test]
fn replay_rejects_a_modified_primal_or_dual() {
    let contexts = [ctx(&[0], vec![q(1, 3), q(2, 3)])];
    let problem = ProbabilisticGluingLp::new(1, 2, &contexts, LIMITS).unwrap();
    let solution = problem.solve(LIMITS).unwrap();
    let cert = solution.certificate();
    let mut primal = cert.primal.to_vec();
    primal[0] += 1;
    assert!(problem
        .verify(Certificate {
            primal: &primal,
            ..solution.certificate()
        })
        .is_err());
    let mut dual = cert.dual.to_vec();
    dual[0] += 1;
    assert!(problem
        .verify(Certificate {
            dual: &dual,
            ..solution.certificate()
        })
        .is_err());
}

#[test]
fn validates_inputs_and_applies_resource_limits_before_enumeration() {
    use ProbabilisticGluingError as Error;
    assert!(matches!(
        ProbabilisticGluingLp::new(0, 0, &[], LIMITS),
        Err(Error::EmptyAlphabet)
    ));
    assert!(matches!(
        ProbabilisticGluingLp::new(2, 2, &[ctx(&[2], vec![q(0, 1), q(1, 1)])], LIMITS),
        Err(Error::UnknownMeasurement {
            context: 0,
            measurement: 2
        })
    ));
    assert!(matches!(
        ProbabilisticGluingLp::new(2, 2, &[ctx(&[0, 0], vec![])], LIMITS),
        Err(Error::DuplicateMeasurement {
            context: 0,
            measurement: 0
        })
    ));
    assert!(matches!(
        ProbabilisticGluingLp::new(1, 2, &[ctx(&[0], vec![q(1, 1)])], LIMITS),
        Err(Error::ProbabilityCount {
            context: 0,
            expected: 2,
            actual: 1
        })
    ));
    assert!(matches!(
        ProbabilisticGluingLp::new(1, 2, &[ctx(&[0], vec![q(-1, 2), q(3, 2)])], LIMITS),
        Err(Error::NegativeProbability {
            context: 0,
            cell: 0
        })
    ));
    assert!(matches!(
        ProbabilisticGluingLp::new(1, 2, &[ctx(&[0], vec![q(0, 1), q(1, 2)])], LIMITS),
        Err(Error::NonunitContext { context: 0 })
    ));
    assert!(matches!(
        ProbabilisticGluingLp::new(usize::MAX, 2, &[], LIMITS),
        Err(Error::Solver(SolveError::TableauSizeLimit))
    ));
    assert!(matches!(
        ProbabilisticGluingLp::new(
            10,
            2,
            &[],
            SolveLimits {
                tableau_cells: 32,
                pivots: 1
            }
        ),
        Err(Error::Solver(SolveError::TableauSizeLimit))
    ));
    let problem = ProbabilisticGluingLp::new(0, 1, &[], LIMITS).unwrap();
    assert!(matches!(
        problem.solve(SolveLimits {
            pivots: 0,
            ..LIMITS
        }),
        Err(Error::Solver(SolveError::PivotLimit))
    ));
}

#[test]
fn handles_empty_cover_and_empty_context() {
    for contexts in [vec![], vec![ctx(&[], vec![q(1, 1)])]] {
        let problem = ProbabilisticGluingLp::new(0, 2, &contexts, LIMITS).unwrap();
        let solution = problem.solve(LIMITS).unwrap();
        assert_eq!(solution.optimum.joint, [q(1, 1)]);
        assert_eq!(solution.optimum.unweighted_l1, q(0, 1));
        assert_eq!(solution.optimum.marginals, vec![q(1, 1); contexts.len()]);
    }
}
