//! Cross-checks for finite graph repair and rational gate error certificates.

mod forest_repair {
    use num_bigint::BigInt;
    use omega_codex_kernels::spine::information::forest_repair::*;
    use omega_codex_kernels::spine::information::repair_pieces::{
        diamond, figure_eight, max_piece, pieces, theta, words, Graph,
    };

    #[test]
    fn forests_and_dual_pieces_agree() {
        let disconnected = Graph {
            n: 5,
            edges: vec![(0, 0), (1, 2), (2, 1), (3, 4)],
        };
        for (g, cactus) in [
            (figure_eight(), true),
            (diamond(), false),
            (theta(), false),
            (disconnected, true),
            (
                Graph {
                    n: 0,
                    edges: vec![],
                },
                true,
            ),
        ] {
            assert_eq!(balanced_is_universally_optimal(&g), Some(cactus));
            let dual = pieces(&g);
            for w in words(&[-1, 0, 1], g.edges.len()) {
                let load: Vec<_> = w.iter().copied().map(BigInt::from).collect();
                let r = minimum_on_forest(&g, &load).unwrap();
                assert_eq!(r.cost, BigInt::from(max_piece(&dual, &w).unwrap()));
                for &i in &r.forest {
                    let (u, v) = g.edges[i];
                    assert_eq!(&r.potential[v] - &r.potential[u], load[i]);
                }
            }
        }
    }
}

mod rational_circuit {
    use num_rational::BigRational;
    use num_traits::{One, Zero};
    use omega_codex_kernels::spine::information::phase_kernels::qi_matrix_cayley::{
        qi_from_i64, qi_zero, QiMat,
    };
    use omega_codex_kernels::spine::information::rational_circuit::*;
    #[test]
    fn entangled_readout_and_error_budget() {
        let mut state = vec![qi_zero(); 4];
        let circuit = [
            Gate::Rotate(0),
            Gate::Phase(0),
            Gate::ControlledFlip {
                control: 0,
                target: 1,
            },
        ];
        assert_eq!(
            accept_probability(&mut state, 0, &circuit, 1),
            Some(BigRational::new(16.into(), 25.into()))
        );
        assert_eq!(state[1], qi_zero());
        assert_eq!(state[2], qi_zero());
        let ident = QiMat::identity(2);
        let mut phase = ident.clone();
        phase.rows[1][1] = qi_from_i64(0, 1);
        let upper = BigRational::new(3.into(), 2.into());
        let pairs = [
            (ident.clone(), phase.clone(), upper.clone()),
            (phase.clone(), ident.clone(), upper.clone()),
        ];
        assert!(certifies_product_error(&pairs, &(&upper + &upper)));
        assert!(!certifies_product_error(&pairs, &upper));
        assert!(!certifies_product_error(
            &[(ident.clone(), phase, BigRational::one())],
            &upper
        ));
        let mut bad = ident.clone();
        bad.rows[0][0] = qi_zero();
        assert!(!certifies_product_error(
            &[(ident, bad, upper.clone())],
            &upper
        ));
        assert!(certifies_product_error(&[], &BigRational::zero()));
    }
}

mod place_orbits {
    use omega_codex_kernels::spine::information::phase_kernels::{
        place_cost_p5::{keeps_mass, self_composes, square_counts, Table},
        place_orbits::{representative, visit_representatives},
        ring::{eq_prime, is_zero_prime, rotate},
    };
    use std::collections::BTreeSet;

    #[test]
    fn prime_orbits_and_onsite_equivalence() {
        for (p, expected) in [(2, 0), (3, 6), (5, 12)] {
            let mut seen = BTreeSet::new();
            visit_representatives(p, |rep| {
                assert!(keeps_mass(rep, p) && self_composes(rep, p));
                assert!(seen.insert(rep.clone()));
                let perm = |x| (x + 1) % p;
                let changed: Table = (0..p)
                    .map(|x| {
                        (0..p)
                            .map(|y| (rep[perm(x)][perm(y)] + x * x + p * p - y * y + 1) % p)
                            .collect()
                    })
                    .collect();
                assert_eq!(representative(&changed).as_ref(), Some(rep));
            })
            .unwrap();
            assert_eq!(seen.len(), expected);
        }
        let zero = vec![vec![0; 3]; 3];
        let mut onsite = zero.clone();
        onsite[1][1] = 1;
        assert_ne!(representative(&onsite), representative(&zero));
        assert_eq!(representative(&vec![vec![0; 4]; 4]), None);
    }

    #[test]
    fn seven_site_factor_squares_to_reversal() {
        let p = 7;
        let kernel: Table = (0..p)
            .map(|x| (0..p).map(|y| (x * y + 2 * y * y) % p).collect())
            .collect();
        let factor: Table = (0..p)
            .map(|x| {
                (0..p)
                    .map(|y| (4 * p * p + y * y - x * x - 2 * x * y) % p)
                    .collect()
            })
            .collect();
        assert!(keeps_mass(&kernel, p) && self_composes(&kernel, p));
        assert!(keeps_mass(&factor, p) && !self_composes(&factor, p));
        let gauss = square_counts(&kernel, p, 0, 0);
        assert!(!is_zero_prime(&gauss));
        for x in 0..p {
            for y in 0..p {
                assert!(eq_prime(
                    &square_counts(&kernel, p, x, y),
                    &rotate(&gauss, factor[x][y])
                ));
                let h = square_counts(&factor, p, x, y);
                if (x + y) % p == 0 {
                    assert_eq!(h, [7, 0, 0, 0, 0, 0, 0]);
                } else {
                    assert!(is_zero_prime(&h));
                }
            }
        }
    }
}
