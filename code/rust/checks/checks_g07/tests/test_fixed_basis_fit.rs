//! Tests for the check_fixed_basis_fit module (exact fixture of DER-363).

use checks_g07::check_fixed_basis_fit as m;
use m::{q, Mat, Q};
use num_traits::{One, Zero};
use std::process::Command;

#[test]
fn script_passes() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_fixed_basis_fit")).output().expect("run the binary");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    let lines: Vec<&str> = stdout.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 14, "{stdout}");
    assert!(lines.iter().all(|l| l.starts_with("PASS ")), "{stdout}");
}

fn ints(rows: &[&[i64]]) -> Mat {
    rows.iter().map(|r| r.iter().map(|&x| q(x, 1)).collect()).collect()
}

#[test]
fn decided_helpers() {
    // rank, solve and the Gram matrix on values worked by hand
    assert_eq!(m::rank(&ints(&[&[1, 2], &[2, 4]])), 1);
    assert_eq!(m::rank(&ints(&[&[1, 2], &[3, 4]])), 2);
    assert_eq!(m::solve(&ints(&[&[2, 1], &[1, 3]]), &[q(3, 1), q(5, 1)]), Some(vec![q(4, 5), q(7, 5)]));
    assert_eq!(m::solve(&ints(&[&[1, 2], &[2, 4]]), &[q(1, 1), q(2, 1)]), None);
    assert_eq!(m::gram(&ints(&[&[1, 2], &[3, 4]])), ints(&[&[5, 11], &[11, 25]]));
    // a rational rotation is orthogonal
    let g = m::givens(3, 0, 2, (5, 12, 13));
    assert_eq!(m::matmul(&m::transpose(&g), &g), m::identity(3));
}

#[test]
fn one_vector_instance_by_hand() {
    // n = 2, one basis vector (3/5, 4/5), one weight 2: the tensor is 4 P (x) P.
    let basis = m::Basis::new(vec![vec![q(3, 5), q(4, 5)]]);
    assert!(basis.all_unit());
    let t = m::model_from_weights(&basis, &ints(&[&[2]]));
    assert_eq!(t.len(), 16);
    // entry (0,0,0,0) = 4 (9/25)^2, entry (0,1,1,1) = 4 (12/25)(16/25)
    assert_eq!(t[0], q(324, 625));
    assert_eq!(t[7], q(768, 625));
    assert_eq!(m::model_from_gram(&basis, &ints(&[&[4]])), t);
    assert_eq!(basis.k_matrix(), vec![vec![Q::one()]]);
}

#[test]
fn instance_sizes_stay_within_the_declared_bound() {
    let (a, b) = (m::basis_a(), m::basis_b());
    assert!(a.n <= 6 && b.n <= 6);
    assert_eq!((a.n, a.size(), m::weights_a().len()), (4, 5, 2));
    assert_eq!((b.n, b.size()), (2, 4));
    for w in m::weights_a() {
        assert_eq!((w.len(), w[0].len()), (5, 2));
    }
}

#[test]
fn broken_gram_is_detected() {
    assert!(m::check_expansion());
    // squaring the entries of w w^T is not the Gram matrix
    assert!(!m::check_expansion_with(&|w| {
        m::gram(w).iter().map(|r| r.iter().map(|x| x * x).collect()).collect()
    }));
    assert!(m::control_truncated_gram_is_refused());
}

#[test]
fn a_model_that_is_not_linear_is_detected() {
    assert!(m::check_linear_in_gram());
    // the entrywise square of the model is not linear in G
    assert!(!m::check_linear_with(&|basis, g| m::model_from_gram(basis, g).iter().map(|x| x * x).collect()));
    assert!(m::check_not_linear_in_weights());
}

#[test]
fn a_wrong_gradient_is_detected() {
    assert!(m::check_normal_equations());
    assert!(!m::check_normal_equations_with(&|basis, g, target| {
        m::gradient_from_residual(basis, g, target).iter().map(|x| x * q(2, 1)).collect()
    }));
    assert!(!m::check_normal_equations_with(&|basis, _, target| m::normal_rhs(basis, target)));
}

#[test]
fn a_wrong_true_gram_is_detected() {
    assert!(m::check_true_gram());
    assert!(m::control_perturbed_gram_is_refused());
    // the zero matrix is feasible but has the wrong rank and a nonzero residual
    assert!(!m::check_true_gram_with(&|w| vec![vec![Q::zero(); w.len()]; w.len()]));
}

#[test]
fn semidefinite_test_on_decided_matrices() {
    assert!(m::control_psd_test());
    assert!(m::is_psd(&ints(&[&[2, -1, 0], &[-1, 2, -1], &[0, -1, 2]])));
    assert!(!m::is_psd(&ints(&[&[1, 2], &[2, 1]])));
}

#[test]
fn uniqueness_and_its_failure() {
    assert!(m::check_unique_when_independent());
    assert!(m::check_rank_bound_binds());
    assert!(m::check_weights_not_unique());
    assert!(m::check_relaxed_optimum_not_unique());
    // on instance B the normal equations are singular, so `solve` gives no unique answer
    let b = m::basis_b();
    let target = m::model_from_weights(&b, &m::weights_b());
    assert_eq!(m::solve(&m::normal_matrix(&b), &m::normal_rhs(&b, &target)), None);
}

#[test]
fn convexity_identity_holds() {
    assert!(m::check_convex_along_segments());
}
