use inquiry_boundary::rational_chsh_gluing::{
    certify_losing_masses, marginalize, ChshError, ChshTable, ChshWeights,
};
use num_rational::BigRational;
use std::array;

fn q(num: i32, den: i32) -> BigRational {
    BigRational::new(num.into(), den.into())
}

fn score(p: &ChshTable) -> BigRational {
    p.iter()
        .zip([[1, -1, -1, 1]; 3].into_iter().chain([[-1, 1, 1, -1]]))
        .flat_map(|(row, signs)| {
            row.iter()
                .zip(signs)
                .map(|(entry, sign)| entry * q(sign, 1))
        })
        .sum()
}

fn distance(p: &ChshTable, local: &ChshTable) -> BigRational {
    p.iter()
        .flatten()
        .zip(local.iter().flatten())
        .map(|(left, right)| {
            let difference = left - right;
            difference.clone().max(-difference)
        })
        .sum()
}

fn check_certificate(losses: &[BigRational; 4]) -> (BigRational, BigRational) {
    let (p, certificate) = certify_losing_masses(losses).unwrap();
    let repair = marginalize(&certificate.nearest_weights);
    let sublocal = marginalize(&certificate.local_subweights);
    let fraction = certificate.contextual_fraction;
    let cost = certificate.unweighted_l1_distance;
    let pr = [
        [q(1, 2), q(0, 1), q(0, 1), q(1, 2)],
        [q(1, 2), q(0, 1), q(0, 1), q(1, 2)],
        [q(1, 2), q(0, 1), q(0, 1), q(1, 2)],
        [q(0, 1), q(1, 2), q(1, 2), q(0, 1)],
    ];
    assert!(certificate
        .nearest_weights
        .iter()
        .chain(&certificate.local_subweights)
        .all(|weight| *weight >= q(0, 1)));
    assert_eq!(
        certificate.nearest_weights.iter().sum::<BigRational>(),
        q(1, 1)
    );
    assert_eq!(
        certificate.local_subweights.iter().sum::<BigRational>(),
        q(1, 1) - &fraction
    );
    for (context, row) in p.iter().enumerate() {
        assert_eq!(row.iter().sum::<BigRational>(), q(1, 1));
        assert_eq!(&row[0] + &row[1], q(1, 2));
        assert_eq!(&row[0] + &row[2], q(1, 2));
        for (outcome, p_entry) in row.iter().enumerate() {
            assert_eq!(
                *p_entry,
                &sublocal[context][outcome] + &fraction * &pr[context][outcome]
            );
        }
    }
    assert_eq!(score(&repair), q(2, 1));
    assert_eq!(score(&p) - q(2, 1), cost);
    assert_eq!(distance(&p, &repair), cost);
    (fraction, cost)
}

#[test]
fn reproduces_both_archived_values_and_the_uniform_boundary_mixture() {
    let symmetric = array::from_fn(|_| q(3, 20));
    let asymmetric = [q(1, 10), q(1, 10), q(1, 10), q(81, 250)];
    assert_eq!(check_certificate(&symmetric), (q(2, 5), q(4, 5)));
    assert_eq!(check_certificate(&asymmetric), (q(47, 125), q(94, 125)));

    let uniform_witness: ChshWeights = array::from_fn(|i| {
        if [0, 1, 4, 6, 9, 11, 14, 15].contains(&i) {
            q(1, 8)
        } else {
            q(0, 1)
        }
    });
    let (table, _) = certify_losing_masses(&symmetric).unwrap();
    assert_eq!(distance(&table, &marginalize(&uniform_witness)), q(4, 5));
    let archived_four: ChshWeights = array::from_fn(|i| {
        if [0, 3, 12, 15].contains(&i) {
            q(1, 4)
        } else {
            q(0, 1)
        }
    });
    assert_eq!(
        marginalize(&archived_four),
        array::from_fn(|_| array::from_fn(|_| q(1, 4)))
    );
}

#[test]
fn independently_checks_all_deterministic_scores() {
    let mut positive = 0;
    for single in 0..16 {
        let weights = array::from_fn(|i| q(i32::from(i == single), 1));
        let s = score(&marginalize(&weights));
        assert!(s == q(2, 1) || s == q(-2, 1));
        positive += usize::from(s == q(2, 1));
    }
    assert_eq!(positive, 8);
}

#[test]
fn repairs_the_whole_tenth_grid_below_and_on_the_local_boundary() {
    for a in 0..=10 {
        for b in 0..=10 - a {
            for c in 0..=10 - a - b {
                for d in 0..=10 - a - b - c {
                    let (contextual, l1) =
                        check_certificate(&[q(a, 10), q(b, 10), q(c, 10), q(d, 10)]);
                    assert_eq!(contextual, q(10 - a - b - c - d, 10));
                    assert_eq!(l1, q(10 - a - b - c - d, 5));
                }
            }
        }
    }
}

#[test]
fn rejects_inputs_outside_the_certificate_domain() {
    assert_eq!(
        certify_losing_masses(&[q(0, 1), q(-1, 2), q(0, 1), q(0, 1)]),
        Err(ChshError::InvalidLosingMass { context: 1 })
    );
    assert_eq!(
        certify_losing_masses(&[q(0, 1), q(0, 1), q(3, 2), q(0, 1)]),
        Err(ChshError::InvalidLosingMass { context: 2 })
    );
    assert_eq!(
        certify_losing_masses(&array::from_fn(|_| q(1, 3))),
        Err(ChshError::TotalLosingMassAboveOne)
    );
}
