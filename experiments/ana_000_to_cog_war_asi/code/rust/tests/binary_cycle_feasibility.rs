use inquiry_boundary::binary_cycle_feasibility::{
    decompose_symmetric_cycle, repair_symmetric_cycle, symmetric_cycle_law,
    CycleContextualDecomposition, CycleFeasibilityError, CycleRepairError, SymmetricCycleLaw,
};
use inquiry_boundary::deficiency_lp::{GluingContext, ProbabilisticGluingLp, SolveLimits};
use inquiry_boundary::rational_chsh_gluing::certify_losing_masses;
use inquiry_boundary::BigInt;
use num_rational::BigRational;

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

fn target(p: &[BigRational]) -> Vec<GluingContext> {
    p.iter()
        .enumerate()
        .map(|(i, disagreement)| {
            let different = disagreement / q(2, 1);
            let equal = q(1, 2) - &different;
            GluingContext {
                measurements: vec![i, (i + 1) % p.len()],
                probabilities: vec![equal.clone(), different.clone(), different, equal],
            }
        })
        .collect()
}

fn replay(law: &SymmetricCycleLaw, rows: &[GluingContext]) {
    let n = rows.len();
    let mut total = BigRational::ZERO;
    let mut marginals = vec![vec![BigRational::ZERO; 4]; n];
    for mask in 0..(1 << n) {
        let word: Vec<_> = (0..n).map(|i| mask & (1 << i) != 0).collect();
        let mass = law.probability(&word).unwrap();
        assert_eq!(
            law.probability(&word.iter().map(|b| !b).collect::<Vec<_>>()),
            Some(mass.clone())
        );
        assert!(mass >= BigRational::ZERO);
        total += &mass;
        for (row, scope) in marginals.iter_mut().zip(rows) {
            let a = usize::from(word[scope.measurements[0]]);
            let b = usize::from(word[scope.measurements[1]]);
            row[2 * a + b] += &mass;
        }
    }
    assert_eq!(total, q(1, 1));
    for (got, want) in marginals.iter().zip(rows) {
        assert_eq!(got, &want.probabilities);
    }
}

fn replay_decomposition(p: &[BigRational], split: &CycleContextualDecomposition) {
    let one = q(1, 1);
    let local_mass = &one - &split.contextual_fraction;
    assert!(local_mass >= BigRational::ZERO && split.contextual_fraction >= BigRational::ZERO);
    let local_rows = target(&split.local_disagreements);
    let residual_rows = target(&split.residual_disagreements);
    replay(&split.local, &local_rows);
    for ((observed, local), residual) in target(p).iter().zip(local_rows).zip(residual_rows) {
        let r = &residual.probabilities;
        assert!(r.iter().all(|p| p >= &BigRational::ZERO));
        assert_eq!(&r[0] + &r[1], q(1, 2));
        assert_eq!(&r[0] + &r[2], q(1, 2));
        assert_eq!(&r[2] + &r[3], q(1, 2));
        assert_eq!(&r[1] + &r[3], q(1, 2));
        for ((original, l), r) in observed
            .probabilities
            .iter()
            .zip(local.probabilities)
            .zip(r)
        {
            assert_eq!(*original, &local_mass * l + &split.contextual_fraction * r);
        }
    }
}

#[test]
fn complete_against_the_generic_exact_lp_on_every_quarter_grid_triangle() {
    const LIMITS: SolveLimits = SolveLimits {
        tableau_cells: 50_000,
        pivots: 500,
    };
    for a in 0..=4 {
        for b in 0..=4 {
            for c in 0..=4 {
                let p = [q(a, 4), q(b, 4), q(c, 4)];
                let rows = target(&p);
                let exact = ProbabilisticGluingLp::new(3, 2, &rows, LIMITS)
                    .unwrap()
                    .solve(LIMITS)
                    .unwrap();
                let repair = repair_symmetric_cycle(&p, &[1; 3].map(|w| q(w, 1))).unwrap();
                assert_eq!(
                    repair.weighted_l1_distance, exact.optimum.unweighted_l1,
                    "{p:?}"
                );
                replay(&repair.joint, &target(&repair.repaired_disagreements));
                let decomposition = decompose_symmetric_cycle(&p).unwrap();
                assert_eq!(
                    decomposition.contextual_fraction,
                    &exact.optimum.unweighted_l1 / q(2, 1)
                );
                replay_decomposition(&p, &decomposition);
                match symmetric_cycle_law(&p) {
                    Ok(law) => {
                        assert_eq!(exact.optimum.unweighted_l1, BigRational::ZERO, "{p:?}");
                        replay(&law, &rows);
                    }
                    Err(CycleFeasibilityError::Infeasible { minimum_odd_mass }) => {
                        assert!(minimum_odd_mass > BigRational::ZERO, "{p:?}");
                        assert!(exact.optimum.unweighted_l1 > BigRational::ZERO, "{p:?}");
                    }
                    Err(unexpected) => panic!("{p:?}: {unexpected:?}"),
                }
            }
        }
    }
}

#[test]
fn contextual_fraction_agrees_with_the_specialized_archived_chsh_witnesses() {
    for (losses, want) in [
        ([q(3, 20), q(3, 20), q(3, 20), q(3, 20)], q(2, 5)),
        ([q(1, 10), q(1, 10), q(1, 10), q(81, 250)], q(47, 125)),
    ] {
        let (_, chsh) = certify_losing_masses(&losses).unwrap();
        let p = [
            losses[0].clone(),
            losses[2].clone(),
            q(1, 1) - &losses[3],
            losses[1].clone(),
        ];
        let split = decompose_symmetric_cycle(&p).unwrap();
        assert_eq!(split.contextual_fraction, want);
        assert_eq!(split.contextual_fraction, chsh.contextual_fraction);
        assert_eq!(
            split.residual_disagreements,
            [q(0, 1), q(0, 1), q(1, 1), q(0, 1)]
        );
        replay_decomposition(&p, &split);
    }
}

#[test]
fn contextual_fraction_handles_both_zero_weight_endpoints() {
    let even = [q(0, 1), q(1, 1), q(1, 1)];
    let odd = [q(1, 1), q(1, 1), q(1, 1)];
    let no_residual = decompose_symmetric_cycle(&even).unwrap();
    assert_eq!(no_residual.contextual_fraction, BigRational::ZERO);
    assert_eq!(no_residual.local_disagreements, even);
    replay_decomposition(&even, &no_residual);
    let no_local_weight = decompose_symmetric_cycle(&odd).unwrap();
    assert_eq!(no_local_weight.contextual_fraction, q(1, 1));
    assert_eq!(no_local_weight.residual_disagreements, odd);
    assert_eq!(no_local_weight.local_disagreements, even);
    replay_decomposition(&odd, &no_local_weight);
    assert_eq!(
        decompose_symmetric_cycle(&[q(0, 1), q(1, 1), q(-1, 2)]),
        Err(CycleFeasibilityError::InvalidDisagreement { edge: 2 })
    );
}

#[test]
fn priced_repair_changes_a_cheapest_edge_and_reports_the_odd_template() {
    for (p, price, template, gap, distance) in [
        (
            [q(1, 1), q(1, 1), q(1, 1)],
            [q(5, 1), q(2, 1), q(3, 1)],
            [true; 3],
            q(1, 1),
            q(4, 1),
        ),
        (
            [q(0, 1), q(0, 1), q(1, 2)],
            [q(1, 1), q(0, 1), q(2, 1)],
            [false, false, true],
            q(1, 2),
            q(0, 1),
        ),
        (
            [q(1, 20), q(1, 10), q(3, 4)],
            [q(9, 1), q(4, 3), q(2, 1)],
            [false, false, true],
            q(3, 5),
            q(8, 5),
        ),
    ] {
        let repair = repair_symmetric_cycle(&p, &price).unwrap();
        let obstruction = repair.obstruction.as_ref().unwrap();
        assert_eq!(obstruction.template, template);
        assert_eq!(obstruction.minimum_odd_mass, gap);
        assert_eq!(obstruction.changed_edge, 1);
        assert_eq!(repair.repaired_disagreements[0], p[0]);
        assert_eq!(
            repair.repaired_disagreements[1],
            if template[1] {
                &p[1] - &gap
            } else {
                &p[1] + &gap
            }
        );
        assert_eq!(repair.repaired_disagreements[2], p[2]);
        assert_eq!(repair.weighted_l1_distance, distance);
        replay(&repair.joint, &target(&repair.repaired_disagreements));
    }
}

#[test]
fn feasible_profiles_are_reproduced_and_invalid_prices_are_rejected() {
    let p = [q(0, 1), q(1, 1), q(1, 1)];
    let prices = [q(0, 1), q(1, 1), q(3, 1)];
    let repair = repair_symmetric_cycle(&p, &prices).unwrap();
    assert!(repair.obstruction.is_none());
    assert_eq!(repair.repaired_disagreements, p);
    assert_eq!(repair.weighted_l1_distance, BigRational::ZERO);
    replay(&repair.joint, &target(&p));
    assert_eq!(
        repair_symmetric_cycle(&p, &prices[..2]),
        Err(CycleRepairError::PriceCount {
            expected: 3,
            actual: 2
        })
    );
    assert_eq!(
        repair_symmetric_cycle(&p, &[q(1, 1), q(-1, 2), q(3, 1)]),
        Err(CycleRepairError::NegativePrice { edge: 1 })
    );
    assert_eq!(
        repair_symmetric_cycle(&[q(0, 1), q(1, 1), q(3, 2)], &prices),
        Err(CycleRepairError::InvalidCycle(
            CycleFeasibilityError::InvalidDisagreement { edge: 2 }
        ))
    );
}

#[test]
fn pure_cycle_words_are_feasible_exactly_when_their_xor_is_even() {
    for n in 3..=8 {
        for mask in 0_u32..(1 << n) {
            let p: Vec<_> = (0..n)
                .map(|i| q(i64::from(mask & (1 << i) != 0), 1))
                .collect();
            let law = symmetric_cycle_law(&p);
            if mask.count_ones() % 2 != 0 {
                assert_eq!(
                    law,
                    Err(CycleFeasibilityError::Infeasible {
                        minimum_odd_mass: q(1, 1)
                    })
                );
            } else {
                replay(&law.unwrap(), &target(&p));
            }
        }
    }
}

#[test]
fn admits_a_nonuniform_fractional_cycle_and_excludes_both_archived_chsh_tables() {
    let p = [q(1, 5), q(4, 5), q(2, 5), q(3, 5)];
    let law = symmetric_cycle_law(&p).unwrap();
    replay(&law, &target(&p));
    assert_eq!(law.probability(&[false; 3]), None);
    for (table, gap) in [
        ([q(3, 20), q(3, 20), q(17, 20), q(3, 20)], q(2, 5)),
        ([q(1, 10), q(1, 10), q(169, 250), q(1, 10)], q(47, 125)),
    ] {
        assert_eq!(
            symmetric_cycle_law(&table),
            Err(CycleFeasibilityError::Infeasible {
                minimum_odd_mass: gap
            })
        );
    }
}

#[test]
fn factored_solver_handles_a_130_vertex_cycle_and_checks_inputs() {
    let n = 130;
    let law = symmetric_cycle_law(&vec![q(1, 2); n]).unwrap();
    let expected = BigRational::new(1.into(), BigInt::from(1) << (n / 2 + 1));
    assert_eq!(law.probability(&vec![false; n]), Some(expected));
    assert_eq!(
        symmetric_cycle_law(&[]),
        Err(CycleFeasibilityError::TooFewEdges)
    );
    assert_eq!(
        symmetric_cycle_law(&[q(0, 1), q(3, 2), q(0, 1)]),
        Err(CycleFeasibilityError::InvalidDisagreement { edge: 1 })
    );
}
