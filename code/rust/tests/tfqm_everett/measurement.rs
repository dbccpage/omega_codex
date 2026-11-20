//! Finite measurement examples from the TFQM Everett archive.
use num_rational::Ratio;
use std::f64::consts::TAU;
use tfqm_chsh_norm_admission::{q, Qsqrt2};

type R = Ratio<i64>;
type Density = [[R; 2]; 2];

#[test]
fn galois_conjugate_squares_give_distinct_normalized_weights() {
    let conjugate = |x: &Qsqrt2| Qsqrt2::new(x.a.clone(), -x.b.clone());
    let a = Qsqrt2::new(q(-3, 17), q(-8, 17));
    let c = Qsqrt2::new(q(12, 17), q(-2, 17));
    let aa = &a * &a;
    let cc = &c * &c;
    assert_eq!(aa, Qsqrt2::new(q(137, 289), q(48, 289)));
    assert_eq!(&aa + &cc, Qsqrt2::one());
    let (ca, cb) = (conjugate(&aa), conjugate(&cc));
    assert_eq!(&ca + &cb, Qsqrt2::one());
    assert!(ca >= Qsqrt2::zero() && cb >= Qsqrt2::zero());
    assert!((&aa - &ca).abs() > Qsqrt2::rational(q(2, 5)));
    assert_eq!(conjugate(&(&aa * &cc)), &ca * &cb);
    let w = Qsqrt2::new(q(-1, 1), q(1, 1));
    assert!(w > Qsqrt2::zero() && conjugate(&w) < Qsqrt2::zero());
}

#[test]
fn fringe_visibility_depends_on_path_priors_and_marker_overlap() {
    for w in [0.0_f64, 0.1, 0.5, 0.9, 1.0] {
        for gamma in [0.0_f64, 0.3, 0.6, 1.0] {
            for phase in [0.0_f64, 0.7] {
                let v = 1.0 - w;
                let other = (1.0 - gamma * gamma).sqrt();
                let mut max = f64::NEG_INFINITY;
                let mut min = f64::INFINITY;
                for k in 0..=64 {
                    let theta = TAU * f64::from(k) / 64.0 - phase;
                    // Coordinates of the joint state projected onto the plus exit.
                    let re0 = w.sqrt() + v.sqrt() * gamma * (theta + phase).cos();
                    let im0 = v.sqrt() * gamma * (theta + phase).sin();
                    let re1 = v.sqrt() * other * theta.cos();
                    let im1 = v.sqrt() * other * theta.sin();
                    let prob = (re0 * re0 + im0 * im0 + re1 * re1 + im1 * im1) / 2.0;
                    min = min.min(prob);
                    max = max.max(prob);
                }
                let visibility = (max - min) / (max + min);
                // Eigenvalues of w|e0><e0| - v|e1><e1| from its two diagonal
                // entries and the modulus of its off-diagonal entry.
                let a = w - v * gamma * gamma;
                let d = -v * other * other;
                let off = v * gamma * other;
                let gap = ((a - d).powi(2) + 4.0 * off * off).sqrt();
                let distinguishability = ((a + d + gap).abs() + (a + d - gap).abs()) / 2.0;
                assert!((visibility - 2.0 * (w * v).sqrt() * gamma).abs() < 1e-12);
                assert!(
                    (distinguishability - (1.0 - 4.0 * w * v * gamma * gamma).sqrt()).abs() < 1e-12
                );
                assert!((visibility.powi(2) + distinguishability.powi(2) - 1.0).abs() < 1e-12);
            }
        }
    }
    let max = R::new((3 + 1_i64).pow(2), 20);
    let min = R::new((3 - 1_i64).pow(2), 20);
    assert_eq!((max - min) / (max + min), R::new(3, 5));
    assert_eq!(R::new(9, 10) - R::new(1, 10), R::new(4, 5));
}

// Five times the joint unitary, ordered by (system, environment).
const U5: [[i64; 4]; 4] = [[5, 0, 0, 0], [0, 5, 0, 0], [0, 0, 3, -4], [0, 0, 4, 3]];

fn dilate_and_trace(rho: Density) -> Density {
    std::array::from_fn(|s| {
        std::array::from_fn(|t| {
            let mut sum = R::from_integer(0);
            for e in 0..2 {
                for k in 0..2 {
                    for l in 0..2 {
                        sum += rho[k][l] * R::new(U5[2 * s + e][2 * k] * U5[2 * t + e][2 * l], 25);
                    }
                }
            }
            sum
        })
    })
}

#[test]
fn partial_trace_matches_kraus_map_on_all_matrix_units() {
    for i in 0..4 {
        for j in 0..4 {
            assert_eq!(
                U5.iter().map(|row| row[i] * row[j]).sum::<i64>(),
                25 * i64::from(i == j)
            );
        }
    }
    let kraus = [[[5, 0], [0, 3]], [[0, 0], [0, 4]]];
    for e in 0..2 {
        for i in 0..2 {
            for j in 0..2 {
                assert_eq!(U5[2 * i + e][2 * j], kraus[e][i][j]);
            }
        }
    }
    for i in 0..2 {
        for j in 0..2 {
            let mut unit = [[R::from_integer(0); 2]; 2];
            unit[i][j] = R::from_integer(1);
            let expected = std::array::from_fn(|s| {
                std::array::from_fn(|t| R::new(kraus.iter().map(|k| k[s][i] * k[t][j]).sum(), 25))
            });
            assert_eq!(dilate_and_trace(unit), expected);
        }
    }
}

#[test]
fn fresh_environments_reduce_coherence_in_three_steps() {
    let mut rho = [[R::new(1, 2); 2]; 2];
    for expected in [R::new(3, 10), R::new(9, 50), R::new(27, 250)] {
        rho = dilate_and_trace(rho);
        assert_eq!(rho[0][1], expected);
        assert_eq!(rho[0][0] + rho[1][1], R::from_integer(1));
        assert_eq!(rho.iter().flatten().sum::<R>() / 2, R::new(1, 2) + expected);
        let purity = rho[0][0].pow(2) + rho[1][1].pow(2) + rho[0][1] * rho[1][0] * 2;
        assert!(purity < R::from_integer(1));
    }
}

// The first path has real amplitudes and the second has purely imaginary
// amplitudes. A record move permutes only the second path's environment.
fn flip_records(branch: &[i64], mask: usize) -> Vec<i64> {
    (0..branch.len()).map(|e| branch[e ^ mask]).collect()
}

fn reduced(real: &[i64], imaginary: &[i64]) -> [R; 3] {
    let norm = |x: &[i64]| x.iter().map(|a| a * a).sum::<i64>();
    let total = norm(real) + norm(imaginary);
    let cross = real.iter().zip(imaginary).map(|(a, b)| -a * b).sum();
    [
        R::new(norm(real), total),
        R::new(norm(imaginary), total),
        R::new(cross, total),
    ]
}

#[test]
fn partial_reversal_full_reversal_and_discarded_records() {
    for n in [1, 3, 5] {
        let dim = 1 << n;
        let mut first = vec![0; dim];
        let mut second = vec![0; dim];
        first[0] = 3;
        second[0] = 4;
        let recorded = flip_records(&second, dim - 1);
        let mixed = [R::new(9, 25), R::new(16, 25), R::from_integer(0)];
        assert_eq!(reduced(&first, &recorded), mixed);
        let partial = flip_records(&recorded, dim - 2);
        assert_eq!(reduced(&first, &partial), mixed);
        let restored = flip_records(&partial, 1);
        assert_eq!(restored, second);
        assert_eq!(reduced(&first, &restored)[2], R::new(-12, 25));

        // Discard the old records, attach a fresh environment at 0, then
        // apply the inverse permutation to both indices of the density.
        let joint = |s: usize, e: usize, t: usize, f: usize| {
            if e == 0 && f == 0 && s == t {
                mixed[s]
            } else {
                R::from_integer(0)
            }
        };
        let after: Density = std::array::from_fn(|s| {
            std::array::from_fn(|t| {
                (0..dim)
                    .map(|e| joint(s, e ^ (s * (dim - 1)), t, e ^ (t * (dim - 1))))
                    .sum()
            })
        });
        assert_eq!(after, [[mixed[0], mixed[2]], [mixed[2], mixed[1]]]);
    }
}

#[test]
fn distributed_partial_markers_retain_nonzero_overlap() {
    for n in [1, 3, 5] {
        let mut second = vec![R::from_integer(1)];
        for _ in 0..n {
            second = second
                .iter()
                .flat_map(|&a| [a * R::new(3, 5), a * R::new(4, 5)])
                .collect();
        }
        assert_eq!(second.iter().map(|q| q * q).sum::<R>(), R::from_integer(1));
        // The first marker is the basis vector at 0. Equal path priors
        // contribute a factor of 1/2 to the reduced off-diagonal entry.
        let coherence = second[0] / 2;
        assert!(coherence > R::from_integer(0));
        assert_eq!(coherence * 2, R::new(3, 5).pow(n));
    }
}
