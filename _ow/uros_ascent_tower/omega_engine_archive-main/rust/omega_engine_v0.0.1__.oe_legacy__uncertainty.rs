
use nalgebra::SMatrix;
use num_complex::Complex;

pub use crate::ascent::algebra::lambdas::l013_1::bloch::{identity_2x2, pauli_x, pauli_y, pauli_z};

pub type Mat2x2 = SMatrix<Complex<f64>, 2, 2>;

pub type Vec2x1 = SMatrix<Complex<f64>, 2, 1>;

pub fn commutator_2x2(a: &Mat2x2, b: &Mat2x2) -> Mat2x2 {
    a * b - b * a
}

pub fn expectation_value_2x2(state: &Vec2x1, obs: &Mat2x2) -> Complex<f64> {
    let o_psi = obs * state;
    let psi_dagger = state.adjoint();
    (psi_dagger * o_psi)[(0, 0)]
}

pub fn variance_2x2(state: &Vec2x1, obs: &Mat2x2) -> f64 {
    let expect_o = expectation_value_2x2(state, obs);
    let o_sq = obs * obs;
    let expect_o_sq = expectation_value_2x2(state, &o_sq);

    let variance = expect_o_sq - expect_o * expect_o;

    variance.re.max(0.0)
}

pub fn robertson_bound_2x2(state: &Vec2x1, a: &Mat2x2, b: &Mat2x2) -> f64 {
    let comm = commutator_2x2(a, b);
    let expect_comm = expectation_value_2x2(state, &comm);

    expect_comm.norm() / 2.0
}

const EPSILON: f64 = 1e-10;

pub fn h1_obstruction_2x2(a: &Mat2x2, b: &Mat2x2) -> f64 {
    let comm = commutator_2x2(a, b);

    let max_entry = comm
        .iter()
        .map(|c| c.norm())
        .fold(0.0f64, |acc, x| acc.max(x));

    if max_entry < EPSILON {
        return 0.0;
    }

    let i_comm = comm * Complex::new(0.0, 1.0);

    let det = (i_comm[(0, 0)] * i_comm[(1, 1)] - i_comm[(0, 1)] * i_comm[(1, 0)]).re;

    let eigenvalue_mag = (-det).max(0.0).sqrt();

    eigenvalue_mag / 2.0
}

pub fn verify_uncertainty_2x2(state: &Vec2x1, a: &Mat2x2, b: &Mat2x2) -> bool {
    let var_a = variance_2x2(state, a);
    let var_b = variance_2x2(state, b);
    let delta_a = var_a.sqrt();
    let delta_b = var_b.sqrt();

    let bound = robertson_bound_2x2(state, a, b);

    delta_a * delta_b >= bound - EPSILON
}

pub fn normalize_state(state: &Vec2x1) -> Vec2x1 {
    let norm = state.norm();
    if norm < EPSILON {
        Vec2x1::new(Complex::new(1.0, 0.0), Complex::new(0.0, 0.0))
    } else {
        state / Complex::new(norm, 0.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l013_1::bloch::{identity_2x2, pauli_x, pauli_y, pauli_z};
    use std::f64::consts::PI;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_commuting_observables_h1_zero() {
        let sz = pauli_z();
        let comm = commutator_2x2(&sz, &sz);

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        comm[(i, j)].norm() < EPSILON,
                                        "[sigma_z, sigma_z] should be zero. Entry ({},{}): {:?}",
                                        i,
                                        j,
                                        comm[(i, j)]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        let h1 = h1_obstruction_2x2(&sz, &sz);
        assert!(
            h1 < EPSILON,
            "H1 for commuting observables should be 0. Got: {}",
            h1
        );
    }

    #[test]
    fn test_identity_commutes_with_everything() {
        let id = identity_2x2();
        let sx = pauli_x();
        let sy = pauli_y();
        let sz = pauli_z();

        {
            let mut __iter = ([&sx, &sy, &sz]).into_iter();
            loop {
                match __iter.next() {
                    Some(obs) => {
                        let h1 = h1_obstruction_2x2(&id, obs);
                        assert!(h1 < EPSILON, "Identity should commute with all Paulis");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_noncommuting_observables_h1_positive() {
        let sx = pauli_x();
        let sz = pauli_z();

        let comm = commutator_2x2(&sx, &sz);

        let max_entry = comm.iter().map(|x| x.norm()).fold(0.0f64, |a, b| a.max(b));
        assert!(max_entry > EPSILON, "[sigma_x, sigma_z] should be non-zero");

        let h1 = h1_obstruction_2x2(&sx, &sz);
        assert!(
            h1 > EPSILON,
            "H1 for non-commuting observables should be positive. Got: {}",
            h1
        );

        assert!(
            (h1 - 1.0).abs() < EPSILON,
            "H1 for [sigma_x, sigma_z] should be 1.0. Got: {}",
            h1
        );
    }

    #[test]
    fn test_pauli_commutation_relations() {

        let sx = pauli_x();
        let sy = pauli_y();
        let sz = pauli_z();

        [(&sx, &sy, "x,y"), (&sy, &sz, "y,z"), (&sz, &sx, "z,x")]
            .into_iter()
            .for_each(|(a, b, name)| {
                let h1 = h1_obstruction_2x2(a, b);
                assert!(
                    (h1 - 1.0).abs() < EPSILON,
                    "H1 for [sigma_{name}] should be 1.0. Got: {h1}"
                );
            });
    }

    #[test]
    fn test_robertson_bound_position_momentum() {

        let x_like = pauli_x();
        let p_like = pauli_y();

        let s = 1.0 / 2.0f64.sqrt();
        let plus_state = Vec2x1::new(c(s, 0.0), c(s, 0.0));

        let bound = robertson_bound_2x2(&plus_state, &x_like, &p_like);

        let zero_state = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));

        let bound_zero = robertson_bound_2x2(&zero_state, &x_like, &p_like);

        assert!(
            (bound_zero - 1.0).abs() < EPSILON,
            "Robertson bound for |0> with sigma_x, sigma_y should be 1.0. Got: {}",
            bound_zero
        );

        let var_x = variance_2x2(&zero_state, &x_like);
        let var_p = variance_2x2(&zero_state, &p_like);

        assert!(
            (var_x - 1.0).abs() < EPSILON,
            "Variance of sigma_x in |0> should be 1. Got: {}",
            var_x
        );
        assert!(
            (var_p - 1.0).abs() < EPSILON,
            "Variance of sigma_y in |0> should be 1. Got: {}",
            var_p
        );

        assert!(
            var_x.sqrt() * var_p.sqrt() >= bound_zero - EPSILON,
            "Uncertainty relation should be satisfied"
        );
    }

    #[test]
    fn test_uncertainty_always_satisfied() {
        let sx = pauli_x();
        let sz = pauli_z();

        let states = [
            Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0)),
            Vec2x1::new(c(0.0, 0.0), c(1.0, 0.0)),
            Vec2x1::new(c(1.0 / 2.0f64.sqrt(), 0.0), c(1.0 / 2.0f64.sqrt(), 0.0)),
            Vec2x1::new(c(1.0 / 2.0f64.sqrt(), 0.0), c(-1.0 / 2.0f64.sqrt(), 0.0)),
            Vec2x1::new(c(1.0 / 2.0f64.sqrt(), 0.0), c(0.0, 1.0 / 2.0f64.sqrt())),
            Vec2x1::new(c(0.6, 0.0), c(0.0, 0.8)),
        ];

        {
            let mut __iter = (states.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((idx, state)) => {
                        let state_normalized = normalize_state(state);
                        let satisfied = verify_uncertainty_2x2(&state_normalized, &sx, &sz);
                        assert!(
                            satisfied,
                            "Robertson uncertainty should be satisfied for state {}",
                            idx
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_uncertainty_random_states() {
        let sx = pauli_x();
        let sy = pauli_y();
        let sz = pauli_z();

        {
            let mut __iter = (0..=10).into_iter();
            loop {
                match __iter.next() {
                    Some(theta_num) => {
                        {
                            let mut __iter = (0..=10).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(phi_num) => {
                                        let theta = PI * theta_num as f64 / 10.0;
                                        let phi = 2.0 * PI * phi_num as f64 / 10.0;

                                        let state = Vec2x1::new(
                                            c((theta / 2.0).cos(), 0.0),
                                            c(
                                                (theta / 2.0).sin() * phi.cos(),
                                                (theta / 2.0).sin() * phi.sin(),
                                            ),
                                        );

                                        {
                                            let mut __iter = ([
                                                (&sx, &sy, "x,y"),
                                                (&sy, &sz, "y,z"),
                                                (&sz, &sx, "z,x"),
                                            ])
                                            .into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some((a, b, name)) => {
                                                        let satisfied =
                                                            verify_uncertainty_2x2(&state, a, b);
                                                        assert!(
                        satisfied,
                        "Uncertainty should hold for ({}, {}) at theta={}, phi={}",
                        name,
                        name,
                        theta,
                        phi
                    );
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_commuting_noncommuting_exclusive() {

        let sx = pauli_x();
        let sy = pauli_y();
        let sz = pauli_z();
        let id = identity_2x2();

        let commuting_pairs = [(&sz, &sz), (&sx, &sx), (&sy, &sy), (&id, &sx), (&id, &sy)];

        {
            let mut __iter = (commuting_pairs).into_iter();
            loop {
                match __iter.next() {
                    Some((a, b)) => {
                        let h1 = h1_obstruction_2x2(a, b);
                        assert!(
                            h1 < EPSILON,
                            "Commuting pair should have H1 = 0. Got: {}",
                            h1
                        );

                        let state = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));
                        let bound = robertson_bound_2x2(&state, a, b);
                        assert!(
                            bound < EPSILON,
                            "Robertson bound for commuting observables should be 0"
                        );
                    }
                    None => break,
                }
            }
        }

        let noncommuting_pairs = [(&sx, &sy), (&sy, &sz), (&sz, &sx)];

        {
            let mut __iter = (noncommuting_pairs).into_iter();
            loop {
                match __iter.next() {
                    Some((a, b)) => {
                        let h1 = h1_obstruction_2x2(a, b);
                        assert!(h1 > EPSILON, "Non-commuting pair should have H1 > 0");

                        let state = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));
                        let bound = robertson_bound_2x2(&state, a, b);
                        assert!(
                bound > EPSILON,
                "Robertson bound for non-commuting observables should be positive in |0>"
            );
                    }
                    None => break,
                }
            }
        }

    }

    #[test]
    fn test_expectation_value_eigenstates() {
        let sz = pauli_z();

        let zero = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));
        let expect_zero = expectation_value_2x2(&zero, &sz);
        assert!(
            (expect_zero.re - 1.0).abs() < EPSILON && expect_zero.im.abs() < EPSILON,
            "<0|sigma_z|0> should be 1. Got: {:?}",
            expect_zero
        );

        let one = Vec2x1::new(c(0.0, 0.0), c(1.0, 0.0));
        let expect_one = expectation_value_2x2(&one, &sz);
        assert!(
            (expect_one.re + 1.0).abs() < EPSILON && expect_one.im.abs() < EPSILON,
            "<1|sigma_z|1> should be -1. Got: {:?}",
            expect_one
        );
    }

    #[test]
    fn test_variance_zero_for_eigenstates() {
        let sz = pauli_z();

        let zero = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));
        let var = variance_2x2(&zero, &sz);
        assert!(
            var < EPSILON,
            "Variance should be 0 for eigenstate. Got: {}",
            var
        );

        let one = Vec2x1::new(c(0.0, 0.0), c(1.0, 0.0));
        let var_one = variance_2x2(&one, &sz);
        assert!(
            var_one < EPSILON,
            "Variance should be 0 for eigenstate. Got: {}",
            var_one
        );
    }

    #[test]
    fn test_variance_nonzero_for_superposition() {
        let sz = pauli_z();

        let s = 1.0 / 2.0f64.sqrt();
        let plus = Vec2x1::new(c(s, 0.0), c(s, 0.0));

        let var = variance_2x2(&plus, &sz);

        assert!(
            (var - 1.0).abs() < EPSILON,
            "Variance of sigma_z in |+> should be 1. Got: {}",
            var
        );
    }

    #[test]
    fn test_commutator_antisymmetric() {
        let sx = pauli_x();
        let sy = pauli_y();

        let comm_xy = commutator_2x2(&sx, &sy);
        let comm_yx = commutator_2x2(&sy, &sx);

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let sum = comm_xy[(i, j)] + comm_yx[(i, j)];
                                    assert!(
                                        sum.norm() < EPSILON,
                                        "[A,B] + [B,A] should be zero. Entry ({},{}): {:?}",
                                        i,
                                        j,
                                        sum
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_commutator_anti_hermitian() {
        let sx = pauli_x();
        let sy = pauli_y();

        let comm = commutator_2x2(&sx, &sy);
        let comm_dag = comm.adjoint();

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let sum = comm[(i, j)] + comm_dag[(i, j)];
                                    assert!(
                                        sum.norm() < EPSILON,
                                        "[A,B] + [A,B]^dagger should be zero. Entry ({},{}): {:?}",
                                        i,
                                        j,
                                        sum
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }
}
