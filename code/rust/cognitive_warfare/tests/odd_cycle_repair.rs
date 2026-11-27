use inquiry_boundary::deficiency_lp::{ProbabilisticGluingLp, SolveLimits};
use inquiry_boundary::odd_cycle_repair::{repair_odd_cycle, CycleRepair, CycleRepairError};
use num_rational::BigRational;

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

fn replay(certificate: &CycleRepair, parity: &[bool], price: &[BigRational]) {
    let n = parity.len();
    assert_eq!(
        certificate
            .joint
            .iter()
            .map(|atom| &atom.mass)
            .sum::<BigRational>(),
        q(1, 1)
    );
    let mut marginals = vec![vec![q(0, 1); 4]; n];
    for atom in &certificate.joint {
        assert!(atom.mass > BigRational::ZERO);
        assert_eq!(atom.outcomes.len(), n);
        let mut losses = 0;
        for i in 0..n {
            let a = atom.outcomes[i];
            let b = atom.outcomes[(i + 1) % n];
            losses += usize::from((a ^ b) != parity[i]);
            marginals[i][2 * usize::from(a) + usize::from(b)] += &atom.mass;
        }
        assert_eq!(losses, 1);
    }
    assert_eq!(
        marginals,
        certificate
            .repaired
            .iter()
            .map(|ctx| ctx.probabilities.clone())
            .collect::<Vec<_>>()
    );
    for (i, (target, repaired)) in certificate
        .target
        .iter()
        .zip(&certificate.repaired)
        .enumerate()
    {
        assert_eq!(target.measurements, [i, (i + 1) % n]);
        assert_eq!(target.measurements, repaired.measurements);
        if i != certificate.repair_edge {
            assert_eq!(target, repaired);
        }
    }
    let cost: BigRational = certificate
        .target
        .iter()
        .zip(&marginals)
        .zip(price)
        .flat_map(|((row, fitted), price)| {
            row.probabilities.iter().zip(fitted).map(move |(p, m)| {
                let residual = p - m;
                residual.clone().max(-residual) * price
            })
        })
        .sum();
    assert_eq!(cost, certificate.weighted_l1_distance);
}

#[test]
fn sharp_certificate_replays_every_odd_word_on_cycles_through_eight_edges() {
    for n in 3..=8 {
        for mask in 0_u32..(1 << n) {
            if mask.count_ones() % 2 == 0 {
                continue;
            }
            let parity: Vec<_> = (0..n).map(|i| mask & (1 << i) != 0).collect();
            let losses: Vec<_> = (0..n).map(|i| q(i, n * n)).collect();
            let price: Vec<_> = (0..n).map(|i| q(2 + (i + 2) % n, 3)).collect();
            let certificate = repair_odd_cycle(&parity, &losses, &price).unwrap();
            assert_eq!(certificate.repair_edge, n as usize - 2);
            assert_eq!(certificate.weighted_l1_distance, q(2 * (n + 1), 3 * n));
            replay(&certificate, &parity, &price);
        }
    }
}

#[test]
fn unweighted_specialization_reproduces_the_archived_chsh_optima_and_triangle() {
    let limits = SolveLimits {
        tableau_cells: 50_000,
        pivots: 500,
    };
    let chsh = vec![false, false, true, false];
    for (parity, losses, expected) in [
        (vec![false, false, true], vec![q(0, 1); 3], q(2, 1)),
        (chsh.clone(), vec![q(3, 20); 4], q(4, 5)),
        (
            chsh,
            vec![q(1, 10), q(1, 10), q(81, 250), q(1, 10)],
            q(94, 125),
        ),
    ] {
        let price = vec![q(1, 1); parity.len()];
        let certificate = repair_odd_cycle(&parity, &losses, &price).unwrap();
        assert_eq!(certificate.repair_edge, 0);
        assert_eq!(certificate.weighted_l1_distance, expected);
        let exact_lp = ProbabilisticGluingLp::new(parity.len(), 2, &certificate.target, limits)
            .unwrap()
            .solve(limits)
            .unwrap();
        assert_eq!(exact_lp.optimum.unweighted_l1, expected);
        replay(&certificate, &parity, &price);
    }
}

#[test]
fn accepts_the_boundary_and_a_zero_price_for_genuine_repair() {
    let parity = [false, false, true];
    let price = [q(5, 1), q(0, 1), q(3, 1)];
    for (losses, changed) in [(vec![q(1, 3); 3], false), (vec![q(0, 1); 3], true)] {
        let certificate = repair_odd_cycle(&parity, &losses, &price).unwrap();
        assert_eq!(certificate.repair_edge, 1);
        assert_eq!(certificate.weighted_l1_distance, q(0, 1));
        assert_eq!(certificate.target != certificate.repaired, changed);
        replay(&certificate, &parity, &price);
    }
}

#[test]
fn archived_chsh_contexts_form_a_square_with_disjoint_opposites() {
    let parity = [false, false, true, false];
    let certificate =
        repair_odd_cycle(&parity, &[0; 4].map(|x| q(x, 1)), &[1; 4].map(|x| q(x, 1))).unwrap();
    for (i, a) in certificate.target.iter().enumerate() {
        for (j, b) in certificate.target.iter().enumerate().skip(i + 1) {
            let overlap: Vec<_> = a
                .measurements
                .iter()
                .filter(|m| b.measurements.contains(m))
                .collect();
            assert_eq!(overlap.len(), usize::from(j - i != 2));
            for c in certificate.target.iter().skip(j + 1) {
                assert!(overlap.iter().all(|&&m| !c.measurements.contains(&m)));
            }
        }
    }
}

#[test]
fn rejects_inputs_outside_the_proved_domain() {
    let odd = [true, true, true];
    let zero = [q(0, 1), q(0, 1), q(0, 1)];
    let one = [q(1, 1), q(1, 1), q(1, 1)];
    for (parity, loss, price, expected) in [
        (
            &odd[..2],
            &zero[..2],
            &one[..2],
            CycleRepairError::TooFewEdges,
        ),
        (
            &odd[..],
            &zero[..2],
            &one[..],
            CycleRepairError::LengthMismatch,
        ),
        (
            &[false; 3][..],
            &zero[..],
            &one[..],
            CycleRepairError::EvenTarget,
        ),
        (
            &odd[..],
            &[q(-1, 1), q(0, 1), q(0, 1)][..],
            &one[..],
            CycleRepairError::NegativeLosingMass { edge: 0 },
        ),
        (
            &odd[..],
            &one[..],
            &one[..],
            CycleRepairError::LosingMassAboveOne,
        ),
        (
            &odd[..],
            &zero[..],
            &[q(0, 1), q(0, 1), q(-1, 1)][..],
            CycleRepairError::NegativePrice { edge: 2 },
        ),
    ] {
        assert_eq!(repair_odd_cycle(parity, loss, price), Err(expected));
    }
}
