//! Tests of the Trotter cochain response matrices and characteristic polynomials (DER-49).
//!
//! Computed here, exactly: matrix dimension, kernel dimension (4M - 1 at r = 1/10 for
//! M = 1..4), inertia, the staggered Rayleigh quotient, the geometric multiplicity of each
//! recorded spectrum value (the values stated in WitnessedDifference.TrotterCharPoly),
//! characteristic polynomial coefficients for M = 1, 2, and trace identities of layer words
//! on the L=4 CAR Fock space (dimension 16).
//!
//! Ported from tests/test_trotter_characteristic_polynomials.py. Changes:
//! * `negative_count == 1` is now the computed inertia of G (the Python value was read from
//!   a stored table);
//! * the recorded spectrum table is checked value by value against the matrix, and the
//!   staggered vector is checked to be an eigenvector for the Rayleigh value;
//! * the factored evaluation of the matrix is compared with the word-by-word one (M = 1);
//! * dropped: the forwarding-shim parity test (it compared a Python module with a re-export
//!   of itself) and the non-string type refusals of `exact_rational`.
//!
//! AuthorityEffect: None.

use checks_g02::trotter::*;
use num_traits::{One, Signed, Zero};

fn tenth() -> Q {
    q(1, 10)
}

fn big(text: &str) -> Q {
    exact_rational(text).expect("literal rational")
}

#[test]
fn test_closed_form_m1_at_one_tenth() {
    assert_eq!(closed_form_lambda_stag_m1(&tenth()).unwrap(), q(-1, 706440));
}

#[test]
fn test_closed_form_m2_at_one_tenth() {
    assert_eq!(closed_form_lambda_stag_m2(&tenth()).unwrap(), big("-35281/90644998440"));
}

/// The M=3 "closed form" is a stored constant; this only pins the constant. Its agreement
/// with the computed matrix is checked in `test_exact_response_matrix_m3`.
#[test]
fn test_closed_form_m3_at_one_tenth() {
    assert_eq!(closed_form_lambda_stag_m3(&tenth()).unwrap(), big("-12188547841/55802492242070440"));
    assert!(closed_form_lambda_stag_m3(&q(1, 5)).is_err());
}

#[test]
fn test_staggered_negative_variance_decay() {
    let r = tenth();
    let m1 = closed_form_lambda_stag_m1(&r).unwrap();
    let m2 = closed_form_lambda_stag_m2(&r).unwrap();
    let m3 = closed_form_lambda_stag_m3(&r).unwrap();
    assert!(m1.is_negative() && m2.is_negative() && m3.is_negative());
    assert!(m1.abs() > m2.abs());
    assert!(m2.abs() > m3.abs());
}

/// Dimension 8M, kernel 4M - 1, exactly one negative eigenvalue (inertia), the Rayleigh
/// value, and that the staggered vector is an eigenvector for it.
fn check_response(m: i64, rayleigh: &Q) -> ResponseMatrix {
    let res = compute_exact_response_matrix(m, &tenth()).unwrap();
    let dim = 8 * m as usize;
    assert_eq!(res.dim_g, dim);
    assert_eq!(res.matrix.len(), dim);
    assert_eq!(res.zero_modes, 4 * m as usize - 1);
    assert_eq!(res.negative_count, 1);
    assert_eq!(res.positive_count + res.negative_count + res.zero_modes, dim);
    assert_eq!(&res.rayleigh_stag, rayleigh);
    let v = staggered_vector(dim);
    for (i, row) in res.matrix.iter().enumerate() {
        let gv = row.iter().zip(&v).fold(Q::zero(), |acc, (g, x)| acc + g * x);
        assert_eq!(gv, rayleigh * &v[i], "row {i}: staggered vector is not an eigenvector");
    }
    res
}

#[test]
fn test_exact_response_matrix_m1() {
    let res = check_response(1, &q(-1, 706440));
    assert_eq!(res.rayleigh_stag, closed_form_lambda_stag_m1(&tenth()).unwrap());
}

#[test]
fn test_exact_response_matrix_m2() {
    let res = check_response(2, &big("-35281/90644998440"));
    assert_eq!(res.rayleigh_stag, closed_form_lambda_stag_m2(&tenth()).unwrap());
}

#[test]
fn test_exact_response_matrix_m3() {
    let res = check_response(3, &big("-12188547841/55802492242070440"));
    assert_eq!(res.rayleigh_stag, closed_form_lambda_stag_m3(&tenth()).unwrap());
}

#[test]
fn test_exact_response_matrix_m4() {
    let res = check_response(4, &big("-14588472130734881/95169874374532062745640"));
    // the two recorded M=4 values, against the matrix
    for (value, mult) in cataloged_spectrum(4, &tenth()) {
        assert_eq!(matrix_nullity_shift(&res.matrix, &value), mult, "value {value}");
    }
}

#[test]
fn test_factored_evaluation_equals_direct_words() {
    for r in [tenth(), q(-3, 7), q(2, 1)] {
        let fast = compute_exact_response_matrix(1, &r).unwrap().matrix;
        let slow = response_matrix_by_direct_words(1, &r).unwrap();
        assert_eq!(fast, slow, "r = {r}");
    }
}

/// Every declared value has the declared geometric multiplicity and the multiplicities sum
/// to the dimension; G is symmetric, so this is the whole spectrum.
fn check_declared_roots(m: i64, declared: &[(&str, usize)]) {
    let g = compute_exact_response_matrix(m, &tenth()).unwrap().matrix;
    assert_eq!(g, mat_transpose(&g));
    let mut total = 0;
    for (text, expected) in declared {
        let nullity = matrix_nullity_shift(&g, &big(text));
        assert_eq!(nullity, *expected, "Root {text} nullity mismatch");
        total += nullity;
    }
    assert_eq!(total, g.len());
    // the stored table of the library is this same list
    let table: Vec<(Q, usize)> = declared.iter().map(|(t, k)| (big(t), *k)).collect();
    assert_eq!(cataloged_spectrum(m, &tenth()), table);
}

#[test]
fn test_m1_roots_and_multiplicities_match_lean() {
    check_declared_roots(1, &[("0", 3), ("10/21", 1), ("21/40", 1), ("420/841", 2), ("-1/706440", 1)]);
}

#[test]
fn test_m2_roots_and_multiplicities_match_lean() {
    check_declared_roots(
        2,
        &[
            ("0", 7),
            ("753995740/755374987", 2),
            ("459740/755374987", 2),
            ("2155649600/2266124961", 1),
            ("1378420/2266124961", 2),
            ("31724818747/30214999480", 1),
            ("-35281/90644998440", 1),
        ],
    );
}

#[test]
fn test_m3_roots_and_multiplicities_match_lean() {
    check_declared_roots(
        3,
        &[
            ("0", 11),
            ("34237411405230/22869873869701", 2),
            ("18851893230/22869873869701", 2),
            ("12576823230/22869873869701", 4),
            ("6288467430/22869873869701", 2),
            ("1440996427589221/914794954788040", 1),
            ("1989754528644000/1395062306051761", 1),
            ("-12188547841/55802492242070440", 1),
        ],
    );
}

#[test]
fn test_m1_faddeev_leverrier_charpoly() {
    let coeffs = characteristic_polynomial(1, &tenth()).unwrap();
    assert_eq!(coeffs.len(), 9);
    assert!(coeffs[0].is_one());
    // multiplicity 3 of the root 0, and no more
    assert!(coeffs[8].is_zero() && coeffs[7].is_zero() && coeffs[6].is_zero());
    assert!(!coeffs[5].is_zero());
    for text in ["0", "10/21", "21/40", "420/841", "-1/706440"] {
        let value = evaluate_polynomial(&coeffs, &big(text));
        assert!(value.is_zero(), "Poly eval at {text} is {value}");
    }
    assert!(!evaluate_polynomial(&coeffs, &q(1, 3)).is_zero());
}

#[test]
fn test_m2_faddeev_leverrier_charpoly() {
    let coeffs = characteristic_polynomial(2, &tenth()).unwrap();
    assert_eq!(coeffs.len(), 17);
    assert!(coeffs[0].is_one());
    for idx in 1..8 {
        assert!(coeffs[17 - idx].is_zero());
    }
    assert!(!coeffs[17 - 8].is_zero());
    assert!(evaluate_polynomial(&coeffs, &big("-35281/90644998440")).is_zero());
}

fn layers() -> Vec<Mat> {
    let ops = get_fock_car_operators();
    let eye = mat_eye(ops.dim);
    (0..4).map(|i| mat_add(&eye, &mat_scale(&ops.p[i], &tenth()))).collect()
}

#[test]
fn test_cyclic_permutation_trace_invariance() {
    let l = layers();
    let t0 = mat_mul(&l[0], &l[2]);
    let t1 = mat_mul(&l[1], &l[3]);
    assert_eq!(mat_trace(&mat_mul(&t0, &t1)), mat_trace(&mat_mul(&t1, &t0)));
}

/// (T0 T1)^T = T1 T0. This needs each layer symmetric and the two factors of a layer to
/// commute; both are asserted first.
#[test]
fn test_word_reversal_transpose_law() {
    let l = layers();
    for layer in &l {
        assert_eq!(layer, &mat_transpose(layer));
    }
    assert_eq!(mat_mul(&l[0], &l[2]), mat_mul(&l[2], &l[0]));
    assert_eq!(mat_mul(&l[1], &l[3]), mat_mul(&l[3], &l[1]));
    let t0 = mat_mul(&l[0], &l[2]);
    let t1 = mat_mul(&l[1], &l[3]);
    assert_eq!(mat_transpose(&mat_mul(&t0, &t1)), mat_mul(&t1, &t0));
}

/// A non-cyclic reordering of the word changes the trace: 17661/1000 against 706441/40000.
#[test]
fn test_non_cyclic_word_order_trace_split() {
    let l = layers();
    let word_stag = mat_mul(&mat_mul(&l[0], &l[2]), &mat_mul(&l[1], &l[3]));
    let word_seq = mat_mul(&mat_mul(&l[0], &l[1]), &mat_mul(&l[2], &l[3]));
    let (tr_stag, tr_seq) = (mat_trace(&word_stag), mat_trace(&word_seq));
    assert_ne!(tr_stag, tr_seq);
    let recorded = [q(17661, 1000), q(706441, 40000)];
    assert!(recorded.contains(&tr_stag) && recorded.contains(&tr_seq), "{tr_stag} {tr_seq}");
}

#[test]
fn test_invalid_parameters_raise_value_error() {
    assert!(compute_exact_response_matrix(0, &tenth()).is_err());
    assert!(compute_exact_response_matrix(-1, &tenth()).is_err());
    assert!(compute_exact_response_matrix(1, &qi(-1)).is_err()); // r = -M
    assert!(closed_form_lambda_stag_m1(&qi(-2)).is_err());
    assert!(exact_rational("invalid_fraction").is_err());
    assert!(exact_rational("1/0").is_err());
    assert_eq!(exact_rational(" -3/6 ").unwrap(), q(-1, 2));
    assert_eq!(exact_rational("0.1").unwrap(), tenth());
    assert_eq!(exact_rational("25e-1").unwrap(), q(5, 2));
}

#[test]
fn test_self_check_passes() {
    assert_eq!(self_check(), Ok(()));
}

/// No word of the list below appears, as a whole word in any letter case, in the calculator
/// source, its binary, or this file. The list is built from fragments so that this file
/// does not contain it.
#[test]
fn test_claim_hygiene() {
    let forbidden: Vec<String> = [
        ["pro", "ve"],
        ["pro", "ves"],
        ["pro", "ved"],
        ["pro", "ving"],
        ["guaran", "tees"],
        ["mathemati", "cally verifies"],
        ["funda", "mentally"],
        ["true intelli", "gence"],
        ["impos", "sible"],
        ["univer", "sal"],
        ["flaw", "less"],
        ["perfect", "ly"],
        ["clear", "ly"],
        ["obvious", "ly"],
        ["sim", "ply"],
        ["mere", "ly"],
        ["weapon", "ized"],
        ["meta", "physics"],
        ["onto", "logy"],
        ["philo", "sophy"],
        ["philoso", "phical"],
    ]
    .iter()
    .map(|parts| parts.concat())
    .collect();
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let find = |text: &str| -> Vec<String> {
        let lower = text.to_lowercase();
        let mut hits = Vec::new();
        for token in &forbidden {
            let mut from = 0;
            while let Some(i) = lower[from..].find(token.as_str()) {
                let (start, end) = (from + i, from + i + token.len());
                let before = lower[..start].chars().next_back().is_some_and(is_word);
                let after = lower[end..].chars().next().is_some_and(is_word);
                if !before && !after {
                    hits.push(token.clone());
                    break;
                }
                from = end;
            }
        }
        hits
    };
    // positive control: the scanner does find a listed word
    assert_eq!(find(&format!("It is {}.", forbidden[8].to_uppercase())), vec![forbidden[8].clone()]);
    assert!(find(&format!("im{}ment", forbidden[0])).is_empty());
    for (name, text) in [
        ("src/trotter.rs", include_str!("../src/trotter.rs")),
        ("src/bin/trotter_characteristic_polynomials.rs", include_str!("../src/bin/trotter_characteristic_polynomials.rs")),
        ("tests/test_trotter_characteristic_polynomials.rs", include_str!("test_trotter_characteristic_polynomials.rs")),
    ] {
        let hits = find(text);
        assert!(hits.is_empty(), "Claim hygiene: listed term(s) in {name}: {hits:?}");
    }
}
