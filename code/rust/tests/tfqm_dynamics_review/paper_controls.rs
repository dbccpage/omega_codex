use num_rational::BigRational;
use tfqm_dynamics_review::{euler_step, qi_from_i64, vec_norm_sq, QiMat};

fn rational(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

fn matrix(rows: [[i64; 2]; 2], imaginary: bool) -> QiMat {
    QiMat {
        n: 2,
        rows: rows
            .into_iter()
            .map(|row| {
                row.into_iter()
                    .map(|v| {
                        if imaginary {
                            qi_from_i64(0, v)
                        } else {
                            qi_from_i64(v, 0)
                        }
                    })
                    .collect()
            })
            .collect(),
    }
}

#[test]
fn square_minus_identity_does_not_imply_norm_preservation() {
    let rows = [[1, -2], [1, -1]];
    let j = matrix(rows, false);
    assert_eq!(j.mul(&j), matrix([[-1, 0], [0, -1]], false));

    // The kernel uses I - i*t*H. Setting H = i*J gives the paper's I + t*J.
    let h = matrix(rows, true);
    let t = rational(1, 1);
    let e1 = [qi_from_i64(1, 0), qi_from_i64(0, 0)];
    let step = h.cayley_step(&t).unwrap();
    assert_eq!(step, j);
    let image = step.apply(&e1);
    assert_eq!(image, [qi_from_i64(1, 0), qi_from_i64(1, 0)]);
    assert_eq!(vec_norm_sq(&image), rational(2, 1));
    let euler = euler_step(&h, &t, &e1);
    assert_eq!(euler, [qi_from_i64(2, 0), qi_from_i64(1, 0)]);
    assert_eq!(vec_norm_sq(&euler), rational(5, 1));
}

#[test]
fn skew_generators_preserve_cayley_norm_and_scale_the_euler_defect() {
    let e1 = [qi_from_i64(1, 0), qi_from_i64(0, 0)];
    for k in [1, 2] {
        let h = matrix([[0, -k], [k, 0]], true);
        for t in [rational(1, 1), rational(2, 1), rational(1, 3)] {
            let step = h.cayley_step(&t).unwrap();
            assert_eq!(step.adjoint().mul(&step), QiMat::identity(2));
            let euler = euler_step(&h, &t, &e1);
            assert_eq!(
                vec_norm_sq(&euler),
                rational(1, 1) + rational(k * k, 1) * &t * &t
            );
        }
    }
    let h = matrix([[0, -2], [2, 0]], true);
    assert_eq!(
        euler_step(&h, &rational(1, 1), &e1),
        [qi_from_i64(1, 0), qi_from_i64(2, 0)]
    );
}

#[test]
fn decoherence_trace_and_total_for_two_scalar_histories() {
    for (a, b, trace, total) in [
        (
            rational(1, 2),
            rational(1, 2),
            rational(1, 2),
            rational(1, 1),
        ),
        (
            rational(3, 5),
            rational(4, 5),
            rational(1, 1),
            rational(49, 25),
        ),
    ] {
        // For C1 = aI and C2 = bI on a normalized state, D_ij = a_i*a_j.
        let d = [[&a * &a, &a * &b], [&b * &a, &b * &b]];
        assert_eq!(&d[0][0] + &d[1][1], trace);
        assert_eq!(d.iter().flatten().sum::<BigRational>(), total);
    }
}
