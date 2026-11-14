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

// Independent oracle: Laplace expansion, with no elimination or production rank helper.
fn determinant(a: &Mat) -> Q {
    if a.is_empty() { return Q::one(); }
    (0..a.len()).fold(Q::zero(), |sum, col| {
        let minor: Mat = a.iter().skip(1).map(|row| {
            row.iter().enumerate().filter(|(j, _)| *j != col).map(|(_, x)| x.clone()).collect()
        }).collect();
        sum + q(if col % 2 == 0 { 1 } else { -1 }, 1) * &a[0][col] * determinant(&minor)
    })
}

fn minor(a: &Mat, rows: usize, cols: usize) -> Mat {
    a.iter().enumerate().filter(|(i, _)| rows & (1 << i) != 0).map(|(_, row)| {
        row.iter().enumerate().filter(|(j, _)| cols & (1 << j) != 0).map(|(_, x)| x.clone()).collect()
    }).collect()
}

#[test]
fn elimination_matches_all_minors_on_729_symmetric_matrices() {
    for encoded in 0..729 {
        let mut k = encoded;
        let mut a = vec![vec![Q::zero(); 3]; 3];
        for i in 0..3 {
            for j in i..3 {
                let x = q(k % 3 - 1, 1);
                a[i][j] = x.clone(); a[j][i] = x; k /= 3;
            }
        }
        let mut expected_rank = 0;
        let mut expected_psd = true;
        for rows in 1usize..8 {
            expected_psd &= determinant(&minor(&a, rows, rows)) >= Q::zero();
            for cols in 1usize..8 {
                if rows.count_ones() == cols.count_ones() && !determinant(&minor(&a, rows, cols)).is_zero() {
                    expected_rank = expected_rank.max(rows.count_ones() as usize);
                }
            }
        }
        assert_eq!(m::rank(&a), expected_rank, "matrix {encoded}: {a:?}");
        assert_eq!(m::is_psd(&a), expected_psd, "matrix {encoded}: {a:?}");
    }
}

#[test]
fn rational_weights_and_nonorthogonal_normal_matrix() {
    let basis = m::Basis::new(vec![vec![q(1, 1), q(0, 1)], vec![q(3, 5), q(4, 5)]]);
    let w = vec![vec![q(1, 2), q(-2, 3)], vec![q(3, 7), q(5, 11)]];
    let g = m::gram(&w);
    assert!(m::is_psd(&g));
    assert_eq!(m::rank(&g), 2);
    assert_eq!(m::model_from_weights(&basis, &w), m::model_from_gram(&basis, &g));
    let a = m::normal_matrix(&basis);
    assert_eq!(a[0][1], q(9, 25));
    assert_eq!(a[0][3], q(81, 625));
    let wrong_k = vec![vec![q(1, 1), q(3, 5)], vec![q(3, 5), q(1, 1)]];
    assert_ne!(a, m::kron(&wrong_k), "the plain vector Gram misses the Hadamard square");
}

#[test]
fn rank_bound_midpoint_counterexamples_include_c_greater_than_one() {
    for c in 1..=4 {
        let mut g1 = vec![vec![Q::zero(); c + 1]; c + 1];
        let mut g2 = g1.clone();
        for i in 0..c { g1[i][i] = Q::one(); g2[i + 1][i + 1] = Q::one(); }
        let mid = m::combine(&q(1, 2), &g1, &q(1, 2), &g2);
        assert_eq!(m::rank(&g1), c); assert_eq!(m::rank(&g2), c);
        assert!(m::is_psd(&g1) && m::is_psd(&g2) && m::is_psd(&mid));
        assert_eq!(m::rank(&mid), c + 1);
    }
    let zero = vec![vec![Q::zero(); 2]; 2];
    assert_eq!(m::rank(&m::combine(&q(1, 2), &zero, &q(1, 2), &zero)), 0);
}

#[test]
fn psd_boundary_optimum_need_not_solve_unconstrained_normal_equations() {
    let basis = m::Basis::new(vec![vec![Q::one()]]);
    let target = vec![q(-1, 1)];
    let zero = ints(&[&[0]]);
    assert_eq!(m::solve(&m::normal_matrix(&basis), &m::normal_rhs(&basis, &target)), Some(vec![q(-1, 1)]));
    assert!(!m::is_psd(&ints(&[&[-1]])));
    assert_eq!(m::objective(&basis, &zero, &target), Q::one());
    assert_eq!(m::gradient_from_residual(&basis, &zero, &target), vec![Q::one()]);
    // Central difference is exact for this quadratic and is twice the reported half-gradient.
    let h = q(1, 3);
    let difference = (m::objective(&basis, &vec![vec![h.clone()]], &target)
        - m::objective(&basis, &vec![vec![-h.clone()]], &target)) / (q(2, 1) * h);
    assert_eq!(difference, q(2, 1));
    for g in [q(0, 1), q(1, 7), q(1, 1), q(10, 1)] {
        let value = m::objective(&basis, &vec![vec![g.clone()]], &target);
        assert_eq!(value - Q::one(), &g * (&g + q(2, 1)));
    }
}

#[test]
fn open_presentation_question_is_not_a_premise_or_a_p_vs_np_edge() {
    let dag = codex_check_common::dag().unwrap();
    let nodes = codex_check_common::dag_nodes(&dag);
    let owe = nodes.iter().find(|n| n["id"] == "OWE-119").unwrap();
    assert_eq!(owe["bucket"], "OWED");
    assert_eq!(owe["status_detail"], "OPEN_PROOF_OBLIGATION");
    for n in nodes.iter().filter(|n| n["bucket"] == "DERIVED") {
        assert!(!n["unpriced_inputs_or_admissions"].as_array().unwrap().iter()
            .any(|a| a == "presentation_family_search_hardness_open_question"));
    }
    for e in dag["edges"].as_array().unwrap() {
        assert_ne!(e["from"], "OWE-119", "the open question supplies no result");
        let new = |v: &serde_json::Value| v == "OWE-119" || v == "DER-363";
        assert!(!((new(&e["from"]) && e["to"] == "OWE-51")
            || (e["from"] == "OWE-51" && new(&e["to"]))));
    }
}
