// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__uncertainty.rs bytes=29103 sha256=cb6751fe159b98dbacfa9b5fe76b95bc55432ec34e3f1cd677527d0f57e2e2b8
//! # L058 --- Uncertainty: Robertson Bound as H1 Obstruction
//! status: Diamond
//! invariance_level: Tier 8
//! logic_system: Topos Theory (H1 Obstruction)
//! substrate: Rust
//!
//! The Robertson uncertainty relation encodes non-commutativity of observables
//! as a categorical obstruction. When observables A, B fail to commute,
//! there exists no simultaneous eigenstate --- this is an H1 obstruction
//! in the presheaf topos of quantum observables.
//!
//! ## Physics
//!
//! The Robertson inequality:
//!   Delta_A * Delta_B >= (1/2) |<[A,B]>|
//!
//! where [A,B] = AB - BA is the commutator.
//!
//! Key insight:
//! - H1 = 0 when observables commute (simultaneous eigenstates exist)
//! - H1 > 0 when they don't (irreducible uncertainty)
//!
//! The canonical example: position and momentum satisfy [x,p] = i*hbar,
//! yielding the Heisenberg bound Delta_x * Delta_p >= hbar/2.
//!
//! ## Category Theory
//!
//! Observable functors F_A, F_B: Hilb -> Meas assign measurement outcomes.
//! Non-commutativity means these functors cannot factor through a common
//! classical limit --- the obstruction lives in H1(Obs; Z_2).
//!
//! Tower bridges:
//!   down -> l013_1 (Pauli matrices, qubit observables)
//!   side -> l058 quantum_mech (Schrodinger evolution, correlation functions)
//!   up   -> l059 (QFT uncertainty relations)
//!   up   -> l071 (topos formulation of QM)

use nalgebra::SMatrix;
use num_complex::Complex;

// Re-export Pauli matrices from L013_1
pub use crate::ascent::algebra::lambdas::l013_1::bloch::{identity_2x2, pauli_x, pauli_y, pauli_z};

/// Type alias for 2x2 complex matrix (qubit observable)
pub type Mat2x2 = SMatrix<Complex<f64>, 2, 2>;

/// Type alias for 2x1 complex column vector (qubit state)
pub type Vec2x1 = SMatrix<Complex<f64>, 2, 1>;

// ============================================================================
// Commutator
// ============================================================================

/// Compute the commutator [A, B] = A*B - B*A for 2x2 matrices.
///
/// The commutator measures the failure of observables to commute.
/// For Hermitian operators, [A,B] is anti-Hermitian (purely imaginary eigenvalues).
///
/// # Physics
///
/// The commutator encodes the algebraic structure of the observable algebra.
/// - [sigma_x, sigma_y] = 2*i*sigma_z (and cyclic permutations)
/// - [sigma_z, sigma_z] = 0 (self-commutation)
/// - [x, p] = i*hbar (canonical commutation relation)
pub fn commutator_2x2(a: &Mat2x2, b: &Mat2x2) -> Mat2x2 {
    a * b - b * a
}

// ============================================================================
// Expectation Values
// ============================================================================

/// Compute the expectation value <psi|O|psi> for a 2x2 observable.
///
/// For a normalized state |psi> and Hermitian operator O, this gives
/// the expected measurement outcome.
///
/// # Arguments
/// * `state` - Normalized column vector |psi> in C^2
/// * `obs` - Hermitian 2x2 matrix (observable)
///
/// # Returns
/// Complex expectation value (real for Hermitian observables)
pub fn expectation_value_2x2(state: &Vec2x1, obs: &Mat2x2) -> Complex<f64> {
    // <psi|O|psi> = psi^dagger * O * psi
    let o_psi = obs * state;
    let psi_dagger = state.adjoint();
    (psi_dagger * o_psi)[(0, 0)]
}

/// Compute the variance Delta_O^2 = <O^2> - <O>^2 for a 2x2 observable.
///
/// The variance measures the spread of measurement outcomes around the mean.
/// For an eigenstate of O, the variance is zero.
///
/// # Arguments
/// * `state` - Normalized column vector |psi> in C^2
/// * `obs` - Hermitian 2x2 matrix (observable)
///
/// # Returns
/// Non-negative real variance (imaginary part should be ~0 for Hermitian obs)
pub fn variance_2x2(state: &Vec2x1, obs: &Mat2x2) -> f64 {
    let expect_o = expectation_value_2x2(state, obs);
    let o_sq = obs * obs;
    let expect_o_sq = expectation_value_2x2(state, &o_sq);

    // Var(O) = <O^2> - <O>^2
    let variance = expect_o_sq - expect_o * expect_o;

    // For Hermitian operators, variance is real and non-negative
    // Take real part (imaginary should be ~0 within numerical precision)
    variance.re.max(0.0)
}

// ============================================================================
// Robertson Bound
// ============================================================================

/// Compute the Robertson uncertainty bound for observables A, B in state |psi>.
///
/// The bound is: (1/2) * |<psi|[A,B]|psi>|
///
/// This is the minimum value that Delta_A * Delta_B can take.
/// When A and B commute, the bound is zero.
///
/// # Arguments
/// * `state` - Normalized column vector |psi> in C^2
/// * `a` - First Hermitian observable
/// * `b` - Second Hermitian observable
///
/// # Returns
/// Non-negative bound value
pub fn robertson_bound_2x2(state: &Vec2x1, a: &Mat2x2, b: &Mat2x2) -> f64 {
    let comm = commutator_2x2(a, b);
    let expect_comm = expectation_value_2x2(state, &comm);

    // The commutator of Hermitian operators is anti-Hermitian,
    // so <[A,B]> is purely imaginary. Take the norm.
    expect_comm.norm() / 2.0
}

// ============================================================================
// H1 Obstruction
// ============================================================================

/// Epsilon for numerical comparisons
const EPSILON: f64 = 1e-10;

/// Compute the H1 obstruction for observables A, B.
///
/// # Interpretation
///
/// - H1 = 0: Observables commute, simultaneous eigenstates exist
/// - H1 > 0: Non-commuting observables, irreducible uncertainty
///
/// The H1 obstruction is the Robertson bound evaluated on the "worst-case"
/// state that maximizes the commutator expectation value.
///
/// # Algorithm
///
/// 1. Compute commutator [A,B]
/// 2. If all entries are below epsilon, return 0.0 (commuting case)
/// 3. Otherwise, find the maximum singular value of [A,B] and return half of it
///    (this corresponds to the maximum |<psi|[A,B]|psi>| over all states)
///
/// # Arguments
/// * `a` - First Hermitian observable
/// * `b` - Second Hermitian observable
///
/// # Returns
/// Non-negative H1 obstruction value
pub fn h1_obstruction_2x2(a: &Mat2x2, b: &Mat2x2) -> f64 {
    let comm = commutator_2x2(a, b);

    // Check if commutator is effectively zero
    let max_entry = comm
        .iter()
        .map(|c| c.norm())
        .fold(0.0f64, |acc, x| acc.max(x));

    if max_entry < EPSILON {
        return 0.0;
    }

    // For anti-Hermitian matrices (like the commutator of Hermitians),
    // the eigenvalues are purely imaginary: +/- i*lambda.
    // The maximum |<psi|C|psi>| over normalized states equals the
    // largest eigenvalue magnitude (operator norm).
    //
    // For a 2x2 anti-Hermitian matrix, we can compute this directly.
    // If C = [A,B] is anti-Hermitian, then i*C is Hermitian.
    // The eigenvalues of i*C are real, and max|<psi|C|psi>| = max eigenvalue of |i*C|.

    // Compute i*C (multiply by i)
    let i_comm = comm * Complex::new(0.0, 1.0);

    // For a 2x2 Hermitian matrix, the eigenvalues are:
    // lambda = (tr/2) +/- sqrt((tr/2)^2 - det)
    //
    // Since [A,B] is anti-Hermitian, i*[A,B] is Hermitian.
    // Also, tr([A,B]) = 0 for any commutator, so tr(i*[A,B]) = 0.

    let det = (i_comm[(0, 0)] * i_comm[(1, 1)] - i_comm[(0, 1)] * i_comm[(1, 0)]).re;

    // With trace = 0: lambda = +/- sqrt(-det)
    // For i*[A,B], det is real and typically negative (so -det > 0)
    let eigenvalue_mag = (-det).max(0.0).sqrt();

    // The Robertson bound uses (1/2)|<[A,B]>|
    eigenvalue_mag / 2.0
}

// ============================================================================
// Verification
// ============================================================================

/// Verify that the Robertson uncertainty relation holds for given state and observables.
///
/// Checks: Delta_A * Delta_B >= (1/2)|<[A,B]>|
///
/// # Arguments
/// * `state` - Normalized column vector |psi> in C^2
/// * `a` - First Hermitian observable
/// * `b` - Second Hermitian observable
///
/// # Returns
/// `true` if the uncertainty relation is satisfied (as it always should be)
pub fn verify_uncertainty_2x2(state: &Vec2x1, a: &Mat2x2, b: &Mat2x2) -> bool {
    let var_a = variance_2x2(state, a);
    let var_b = variance_2x2(state, b);
    let delta_a = var_a.sqrt();
    let delta_b = var_b.sqrt();

    let bound = robertson_bound_2x2(state, a, b);

    // Delta_A * Delta_B >= bound (with numerical tolerance)
    delta_a * delta_b >= bound - EPSILON
}

// ============================================================================
// Helper: Normalize State
// ============================================================================

/// Normalize a 2x1 state vector to unit norm.
pub fn normalize_state(state: &Vec2x1) -> Vec2x1 {
    let norm = state.norm();
    if norm < EPSILON {
        // Return |0> for zero vector
        Vec2x1::new(Complex::new(1.0, 0.0), Complex::new(0.0, 0.0))
    } else {
        state / Complex::new(norm, 0.0)
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l013_1::bloch::{identity_2x2, pauli_x, pauli_y, pauli_z};
    use std::f64::consts::PI;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    // ========================================================================
    // Test 1: Commuting observables have H1 = 0
    // ========================================================================

    #[test]
    fn test_commuting_observables_h1_zero() {
        // [sigma_z, sigma_z] = 0, so H1 = 0
        let sz = pauli_z();
        let comm = commutator_2x2(&sz, &sz);

        // All entries should be zero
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

        // H1 obstruction should be zero
        let h1 = h1_obstruction_2x2(&sz, &sz);
        assert!(
            h1 < EPSILON,
            "H1 for commuting observables should be 0. Got: {}",
            h1
        );
    }

    #[test]
    fn test_identity_commutes_with_everything() {
        // [I, A] = 0 for any A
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

    // ========================================================================
    // Test 2: Non-commuting observables have H1 > 0
    // ========================================================================

    #[test]
    fn test_noncommuting_observables_h1_positive() {
        // [sigma_x, sigma_z] = -2*i*sigma_y != 0, so H1 > 0
        let sx = pauli_x();
        let sz = pauli_z();

        let comm = commutator_2x2(&sx, &sz);

        // Commutator should be non-zero
        let max_entry = comm.iter().map(|x| x.norm()).fold(0.0f64, |a, b| a.max(b));
        assert!(max_entry > EPSILON, "[sigma_x, sigma_z] should be non-zero");

        // H1 obstruction should be positive
        let h1 = h1_obstruction_2x2(&sx, &sz);
        assert!(
            h1 > EPSILON,
            "H1 for non-commuting observables should be positive. Got: {}",
            h1
        );

        // [sigma_x, sigma_z] = -2*i*sigma_y, so max eigenvalue magnitude is 2
        // H1 = 2/2 = 1
        assert!(
            (h1 - 1.0).abs() < EPSILON,
            "H1 for [sigma_x, sigma_z] should be 1.0. Got: {}",
            h1
        );
    }

    #[test]
    fn test_pauli_commutation_relations() {
        // [sigma_x, sigma_y] = 2*i*sigma_z
        // [sigma_y, sigma_z] = 2*i*sigma_x
        // [sigma_z, sigma_x] = 2*i*sigma_y

        let sx = pauli_x();
        let sy = pauli_y();
        let sz = pauli_z();

        // All pairs of distinct Paulis should have H1 = 1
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

    // ========================================================================
    // Test 3: Robertson bound for position/momentum (discretized)
    // ========================================================================

    #[test]
    fn test_robertson_bound_position_momentum() {
        // Discretized approximation: use sigma_x as "position-like" and
        // sigma_y as "momentum-like" operators (they satisfy [X,P] = 2*i*sigma_z).
        //
        // For physical units: [x, p] = i*hbar
        // The bound is: Delta_x * Delta_p >= hbar/2
        //
        // In our Pauli approximation with hbar = 2 (since [sigma_x, sigma_y] = 2*i*sigma_z):
        // The bound should be hbar/2 = 1.

        let x_like = pauli_x();
        let p_like = pauli_y();

        // Use |+> state (eigenstate of neither x nor p)
        let s = 1.0 / 2.0f64.sqrt();
        let plus_state = Vec2x1::new(c(s, 0.0), c(s, 0.0));

        let bound = robertson_bound_2x2(&plus_state, &x_like, &p_like);

        // For |+> state, <[sigma_x, sigma_y]> = <2*i*sigma_z> = 2*i*0 = 0
        // Actually, |+> is an eigenstate of sigma_x, so <sigma_z> = 0 in |+>
        // The bound depends on the state.

        // Let's use |0> state instead
        let zero_state = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));

        // <0|sigma_z|0> = 1, so <0|2*i*sigma_z|0> = 2*i
        let bound_zero = robertson_bound_2x2(&zero_state, &x_like, &p_like);

        // Bound should be |2*i|/2 = 1
        assert!(
            (bound_zero - 1.0).abs() < EPSILON,
            "Robertson bound for |0> with sigma_x, sigma_y should be 1.0. Got: {}",
            bound_zero
        );

        // Verify the uncertainty relation holds
        let var_x = variance_2x2(&zero_state, &x_like);
        let var_p = variance_2x2(&zero_state, &p_like);

        // For |0>: <sigma_x> = 0, <sigma_x^2> = <I> = 1, so Var(sigma_x) = 1
        // Similarly Var(sigma_y) = 1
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

        // Delta_x * Delta_p = 1 * 1 = 1 >= bound = 1 (saturated!)
        assert!(
            var_x.sqrt() * var_p.sqrt() >= bound_zero - EPSILON,
            "Uncertainty relation should be satisfied"
        );
    }

    // ========================================================================
    // Test 4: Uncertainty always satisfied for various states
    // ========================================================================

    #[test]
    fn test_uncertainty_always_satisfied() {
        let sx = pauli_x();
        let sz = pauli_z();

        // Test various states
        let states = [
            // |0>
            Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0)),
            // |1>
            Vec2x1::new(c(0.0, 0.0), c(1.0, 0.0)),
            // |+>
            Vec2x1::new(c(1.0 / 2.0f64.sqrt(), 0.0), c(1.0 / 2.0f64.sqrt(), 0.0)),
            // |->
            Vec2x1::new(c(1.0 / 2.0f64.sqrt(), 0.0), c(-1.0 / 2.0f64.sqrt(), 0.0)),
            // |+i> = (|0> + i|1>)/sqrt(2)
            Vec2x1::new(c(1.0 / 2.0f64.sqrt(), 0.0), c(0.0, 1.0 / 2.0f64.sqrt())),
            // Arbitrary state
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

        // Test with states parameterized by angles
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

                                        // Test all pairs of Paulis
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

    // ========================================================================
    // Test 5: Commuting/Non-commuting are mutually exclusive
    // ========================================================================

    #[test]
    fn test_commuting_noncommuting_exclusive() {
        // For any pair of observables, exactly one of these is true:
        // 1. H1 = 0 (commuting, simultaneous eigenstates exist)
        // 2. H1 > 0 (non-commuting, uncertainty bound is positive)

        let sx = pauli_x();
        let sy = pauli_y();
        let sz = pauli_z();
        let id = identity_2x2();

        // Commuting pairs: H1 = 0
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

                        // For commuting observables, the Robertson bound is 0 for all states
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

        // Non-commuting pairs: H1 > 0
        let noncommuting_pairs = [(&sx, &sy), (&sy, &sz), (&sz, &sx)];

        {
            let mut __iter = (noncommuting_pairs).into_iter();
            loop {
                match __iter.next() {
                    Some((a, b)) => {
                        let h1 = h1_obstruction_2x2(a, b);
                        assert!(h1 > EPSILON, "Non-commuting pair should have H1 > 0");

                        // There exists at least one state where Robertson bound is positive
                        // (in fact, it's positive for most states)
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

        // The classification is exhaustive: any pair is either commuting or not
        // This is trivially true by the definition of H1.
    }

    // ========================================================================
    // Additional tests: Expectation values and variances
    // ========================================================================

    #[test]
    fn test_expectation_value_eigenstates() {
        let sz = pauli_z();

        // |0> is eigenstate of sigma_z with eigenvalue +1
        let zero = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));
        let expect_zero = expectation_value_2x2(&zero, &sz);
        assert!(
            (expect_zero.re - 1.0).abs() < EPSILON && expect_zero.im.abs() < EPSILON,
            "<0|sigma_z|0> should be 1. Got: {:?}",
            expect_zero
        );

        // |1> is eigenstate of sigma_z with eigenvalue -1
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

        // |0> is eigenstate of sigma_z, so variance is 0
        let zero = Vec2x1::new(c(1.0, 0.0), c(0.0, 0.0));
        let var = variance_2x2(&zero, &sz);
        assert!(
            var < EPSILON,
            "Variance should be 0 for eigenstate. Got: {}",
            var
        );

        // |1> is also eigenstate of sigma_z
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

        // |+> = (|0> + |1>)/sqrt(2) is not an eigenstate of sigma_z
        let s = 1.0 / 2.0f64.sqrt();
        let plus = Vec2x1::new(c(s, 0.0), c(s, 0.0));

        let var = variance_2x2(&plus, &sz);

        // <+|sigma_z|+> = 0 (equal superposition)
        // <+|sigma_z^2|+> = <+|I|+> = 1
        // Var = 1 - 0 = 1
        assert!(
            (var - 1.0).abs() < EPSILON,
            "Variance of sigma_z in |+> should be 1. Got: {}",
            var
        );
    }

    #[test]
    fn test_commutator_antisymmetric() {
        // [A, B] = -[B, A]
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
        // [A, B] is anti-Hermitian when A, B are Hermitian
        // i.e., [A,B]^dagger = -[A,B]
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__uncertainty.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__uncertainty.rs bytes=17191 sha256=2c072a41be188835546793f179b3efc1216d69318bbf61a416565510def1152c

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__uncertainty.rs
