use inquiry_boundary::deficiency_lp::{
    biased_cycle_law, minimum_closing_disagreement, BiasedCycleError, BiasedCycleLaw,
    GluingContext, ProbabilisticGluingLp, SolveLimits,
};
use num_rational::BigRational;

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

fn edge(row: [i64; 4], denominator: i64) -> [BigRational; 4] {
    row.map(|n| q(n, denominator))
}

fn replay(law: &BiasedCycleLaw, rows: &[[BigRational; 4]]) {
    let n = rows.len();
    let mut actual = vec![edge([0; 4], 1); n];
    let mut total = BigRational::ZERO;
    for bits in 0..(1 << n) {
        let word: Vec<_> = (0..n).map(|i| bits & (1 << i) != 0).collect();
        let weight = law.probability(&word).unwrap();
        assert!(weight >= BigRational::ZERO);
        total += &weight;
        for (i, row) in actual.iter_mut().enumerate() {
            row[2 * usize::from(word[i]) + usize::from(word[(i + 1) % n])] += &weight;
        }
    }
    assert_eq!(total, q(1, 1));
    assert_eq!(actual, rows);
}

#[test]
fn agrees_with_the_generic_exact_lp_on_the_consistent_half_grid() {
    let mut rows = Vec::new();
    for a in 0..=2 {
        for b in 0..=2 - a {
            for c in 0..=2 - a - b {
                rows.push([a, b, c, 2 - a - b - c]);
            }
        }
    }
    let limits = SolveLimits {
        tableau_cells: 50_000,
        pivots: 500,
    };
    let mut cases = 0;
    for a in &rows {
        for b in &rows {
            for c in &rows {
                if a[1] + a[3] != b[2] + b[3]
                    || b[1] + b[3] != c[2] + c[3]
                    || c[1] + c[3] != a[2] + a[3]
                {
                    continue;
                }
                cases += 1;
                let table = [edge(*a, 2), edge(*b, 2), edge(*c, 2)];
                let mismatch = minimum_closing_disagreement(&table).unwrap();
                let symmetric = table.each_ref().map(|t| {
                    let d = (&t[1] + &t[2]) / q(2, 1);
                    let a = q(1, 2) - &d;
                    [a.clone(), d.clone(), d, a]
                });
                assert_eq!(minimum_closing_disagreement(&symmetric).unwrap(), mismatch);
                assert_eq!(
                    biased_cycle_law(&symmetric).is_ok(),
                    mismatch == BigRational::ZERO
                );
                let contexts: Vec<_> = table
                    .iter()
                    .enumerate()
                    .map(|(i, row)| GluingContext {
                        measurements: vec![i, (i + 1) % 3],
                        probabilities: row.to_vec(),
                    })
                    .collect();
                let exact = ProbabilisticGluingLp::new(3, 2, &contexts, limits)
                    .unwrap()
                    .solve(limits)
                    .unwrap();
                match biased_cycle_law(&table) {
                    Ok(law) => {
                        assert_eq!(mismatch, BigRational::ZERO);
                        assert_eq!(
                            exact.optimum.unweighted_l1,
                            BigRational::ZERO,
                            "{a:?} {b:?} {c:?}"
                        );
                        replay(&law, &table);
                    }
                    Err(BiasedCycleError::ClosingMass { required, interval }) => {
                        assert!(required < interval[0] || required > interval[1]);
                        assert_eq!(mismatch, q(2, 1) * (required - &interval[1]));
                        assert!(
                            exact.optimum.unweighted_l1 > BigRational::ZERO,
                            "{a:?} {b:?} {c:?}"
                        );
                    }
                    Err(error) => panic!("{error:?} for {a:?} {b:?} {c:?}"),
                }
            }
        }
    }
    assert_eq!(cases, 40);
}

#[test]
fn biased_singletons_can_agree_while_the_cycle_cannot_close() {
    let equal = edge([2, 0, 0, 1], 3);
    let table = [equal.clone(), equal, edge([1, 1, 1, 0], 3)];
    assert_eq!(minimum_closing_disagreement(&table), Ok(q(2, 3)));
    assert_eq!(
        biased_cycle_law(&table).unwrap_err(),
        BiasedCycleError::ClosingMass {
            required: q(1, 3),
            interval: Box::new([q(0, 1), q(0, 1)]),
        }
    );
}

#[test]
fn realizes_heterogeneous_biased_marginals_and_a_large_cycle() {
    let words = [
        ([false, false, true, false], 1),
        ([true, false, false, true], 2),
        ([true, true, true, false], 4),
    ];
    let mut rows = [0; 4].map(|_| edge([0; 4], 1));
    for (word, mass) in words {
        for (i, row) in rows.iter_mut().enumerate() {
            row[2 * usize::from(word[i]) + usize::from(word[(i + 1) % 4])] += q(mass, 7);
        }
    }
    replay(&biased_cycle_law(&rows).unwrap(), &rows);

    let n = 130;
    let law = biased_cycle_law(&vec![edge([2, 0, 0, 1], 3); n]).unwrap();
    assert_eq!(law.probability(&vec![false; n]), Some(q(2, 3)));
    assert_eq!(law.probability(&vec![true; n]), Some(q(1, 3)));
    let mut mixed = vec![true; n];
    mixed[5] = false;
    assert_eq!(law.probability(&mixed), Some(BigRational::ZERO));
    assert_eq!(law.probability(&mixed[..n - 1]), None);
}

#[test]
fn validates_every_input_before_solving() {
    let pure = edge([1, 0, 0, 0], 1);
    assert_eq!(
        minimum_closing_disagreement(&[]),
        Err(BiasedCycleError::TooFewEdges)
    );
    assert_eq!(
        minimum_closing_disagreement(&[pure.clone(), edge([0, 0, 0, 1], 1), pure.clone()]),
        Err(BiasedCycleError::SingletonMismatch { vertex: 1 })
    );
    assert_eq!(
        biased_cycle_law(&[]).unwrap_err(),
        BiasedCycleError::TooFewEdges
    );
    assert_eq!(
        biased_cycle_law(&[pure.clone(), edge([2, 0, 0, -1], 1), pure.clone()]).unwrap_err(),
        BiasedCycleError::NegativeCell { edge: 1, cell: 3 }
    );
    assert_eq!(
        biased_cycle_law(&[pure.clone(), edge([2, 0, 0, 0], 1), pure.clone()]).unwrap_err(),
        BiasedCycleError::NonunitEdge { edge: 1 }
    );
    assert_eq!(
        biased_cycle_law(&[pure.clone(), edge([0, 0, 0, 1], 1), pure]).unwrap_err(),
        BiasedCycleError::SingletonMismatch { vertex: 1 }
    );
}
