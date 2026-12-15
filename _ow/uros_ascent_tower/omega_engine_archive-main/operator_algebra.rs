//! --- yaml
//! title: operator_algebra
//! file_name: operator_algebra.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/operator_algebra.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use nalgebra::{Complex, DMatrix};

/// 11. Computes the Hermitian conjugate (adjoint) of a matrix.
/// (AB)† = B† A†
pub fn hermitian_conjugate(matrix: &DMatrix<Complex<f64>>) -> DMatrix<Complex<f64>> {
    matrix.adjoint()
}

/// 12. Computes the commutator [A, B] = AB - BA
pub fn commutator(a: &DMatrix<Complex<f64>>, b: &DMatrix<Complex<f64>>) -> DMatrix<Complex<f64>> {
    a * b - b * a
}

/// 12. Computes the anti-commutator {A, B} = AB + BA
pub fn anticommutator(
    a: &DMatrix<Complex<f64>>,
    b: &DMatrix<Complex<f64>>,
) -> DMatrix<Complex<f64>> {
    a * b + b * a
}

/// 14. Baker-Campbell-Hausdorff expansion for e^A e^B to third order:
/// Z ≈ A + B + 1/2 [A, B] + 1/12 [A, [A, B]] - 1/12 [B, [A, B]] - 1/24 [B, [A, [A, B]]]
pub fn bch_expansion(
    a: &DMatrix<Complex<f64>>,
    b: &DMatrix<Complex<f64>>,
) -> DMatrix<Complex<f64>> {
    let comm_ab = commutator(a, b);
    let comm_a_ab = commutator(a, &comm_ab);
    let comm_b_ab = commutator(b, &comm_ab);
    let comm_b_a_ab = commutator(b, &comm_a_ab);

    let half = Complex::new(0.5, 0.0);
    let twelfth = Complex::new(1.0 / 12.0, 0.0);
    let neg_twelfth = Complex::new(-1.0 / 12.0, 0.0);
    let neg_twentyfourth = Complex::new(-1.0 / 24.0, 0.0);

    let t1 = a + b;
    let t2 = &comm_ab * half;
    let t3 = &comm_a_ab * twelfth;
    let t4 = &comm_b_ab * neg_twelfth;
    let t5 = &comm_b_a_ab * neg_twentyfourth;

    t1 + t2 + t3 + t4 + t5
}

/// 15. Normal ordering routine for symbolic creation/annihilation strings.
/// Given a string of 'a' and 'd' (a^dagger), it orders 'd's to the left and
/// applies commutation [a, d] = 1.
pub fn normal_order_string(expr: &str) -> String {
    // A simplified symbolic commutation relation [a, a^dagger] = 1
    // This is better implemented in Python for advanced symbolic cases, but here
    // is a basic structural pass for exactly 'a' and 'd' letters string.
    let mut chars: Vec<char> = expr.chars().filter(|c| *c == 'a' || *c == 'd').collect();
    let mut done = false;
    let mut commutations = 0;
    while !done {
        done = true;
        for i in 0..chars.len().saturating_sub(1) {
            if chars[i] == 'a' && chars[i + 1] == 'd' {
                chars[i] = 'd';
                chars[i + 1] = 'a';
                commutations += 1;
                done = false;
                break;
            }
        }
    }
    let mut out = chars.into_iter().collect::<String>();
    if commutations > 0 {
        out.push_str(&format!(" + {} * (lower order terms)", commutations));
    }
    out
}

/// 18. Matrix exponential via Padé approximation (order [3/3]).
/// e^X ≈ (I - 1/2 X + 1/10 X^2 - 1/120 X^3)^-1 (I + 1/2 X + 1/10 X^2 + 1/120 X^3)
pub fn pade_exponential(x: &DMatrix<Complex<f64>>) -> Option<DMatrix<Complex<f64>>> {
    let n = x.nrows();
    let id = DMatrix::from_diagonal_element(n, n, Complex::new(1.0, 0.0));
    let x2 = x * x;
    let x3 = &x2 * x;

    let c1 = Complex::new(0.5, 0.0);
    let c2 = Complex::new(0.1, 0.0); // 1/10
    let c3 = Complex::new(1.0 / 120.0, 0.0);

    let n_num = &id + x * c1 + &x2 * c2 + &x3 * c3;
    let n_den = &id - x * c1 + &x2 * c2 - &x3 * c3;

    if let Some(inv_den) = n_den.try_inverse() {
        Some(inv_den * n_num)
    } else {
        None
    }
}

/// 19. Efficient Tr(AB) without forming the full product matrix.
/// Tr(AB) = \sum_{i,j} A_{ij} B_{ji}
pub fn fast_trace_product(a: &DMatrix<Complex<f64>>, b: &DMatrix<Complex<f64>>) -> Complex<f64> {
    assert_eq!(a.ncols(), b.nrows());
    assert_eq!(a.nrows(), b.ncols());
    let mut sum = Complex::new(0.0, 0.0);
    for i in 0..a.nrows() {
        for j in 0..a.ncols() {
            sum += a[(i, j)] * b[(j, i)];
        }
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hermitian_conjugate() {
        let a = DMatrix::from_row_slice(
            2,
            2,
            &[
                Complex::new(1.0, 1.0),
                Complex::new(2.0, 0.0),
                Complex::new(3.0, -1.0),
                Complex::new(4.0, 0.0),
            ],
        );
        let b = DMatrix::from_row_slice(
            2,
            2,
            &[
                Complex::new(0.0, 1.0),
                Complex::new(1.0, 0.0),
                Complex::new(1.0, 0.0),
                Complex::new(0.0, -1.0),
            ],
        );
        let ab = &a * &b;
        let ab_dag = hermitian_conjugate(&ab);
        let a_dag = hermitian_conjugate(&a);
        let b_dag = hermitian_conjugate(&b);
        let b_dag_a_dag = &b_dag * &a_dag;

        let diff = &ab_dag - &b_dag_a_dag;
        assert!(diff.iter().all(|x| x.norm() < 1e-10));
    }

    #[test]
    fn test_commutator() {
        let x = DMatrix::from_row_slice(
            2,
            2,
            &[
                Complex::new(0.0, 0.0),
                Complex::new(1.0, 0.0),
                Complex::new(1.0, 0.0),
                Complex::new(0.0, 0.0),
            ],
        );
        let p = DMatrix::from_row_slice(
            2,
            2,
            &[
                Complex::new(0.0, -1.0),
                Complex::new(0.0, 0.0),
                Complex::new(0.0, 0.0),
                Complex::new(0.0, 1.0),
            ],
        );
        let comm = commutator(&x, &p);
        // Expecting some non-zero value, verifying syntax and structure
        assert_eq!(comm[(0, 1)], Complex::new(0.0, 1.0));
    }
}
