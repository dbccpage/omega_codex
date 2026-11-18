//! Checks for DER-12301 (`WitnessedDifference.MixingClassification`) and DER-12302
//! (`WitnessedDifference.WeightKeepingNotForced`), Rust module
//! `omega_codex_kernels::spine::information::mixing_classification`.
//!
//! What is compared with what (exact integers, no floats):
//! - the six forms of the source table keep weight at scale 2 on every pair of Gaussian
//!   integers with parts in `-3..=3`: 6 * 49^2 = 14,406 checks, all pass (Lean
//!   `quadratic_keeps`); the rational form is replayed as its multiple by 6;
//! - for every integer triple in `-3..=3` cubed, nonnegativity on the box `-6..=6` agrees with
//!   `A >= 0, C >= 0, D^2 <= 4AC` (Lean `nonneg_iff_psd`), and quarter-turn invariance agrees
//!   with `A = C, D = 0` (Lean `quarter_turn_iff`);
//! - `m^2 + 2 n^2` keeps weight and is not a multiple of `|z|^2` (Lean `anisotropic_keeps`,
//!   `anisotropic_not_norm`);
//! - the seventeen tests accept the local data `(1, 0, 2, 0)`, its zero extension fails at
//!   `((1,0),(1,0))`, and the forced form `m^2 + m n` is `-1` at `1 - 2i` (Lean `s17_passes`,
//!   `s17_zero_extension_fails`, `s17_no_global_extension`);
//! - the perturbation at `z* = 3` passes all seventeen tests and gives `R(3,0) = 10`,
//!   `R(M(3,0)) = 19` (Lean `no_finite_test_suffices`);
//! - `M` is a bijection from `C n` onto `D n` with decoder `I` for `n` in `0..=6`, each side of
//!   size `(2n+1)^2` (Lean `bijection`); `(1,0)` has no preimage (Lean `mix_not_onto`);
//! - `R1` adds over every sign-compatible pair in `C 2` (Lean `r1_additive`), and on `C 1` its
//!   scales are exactly `{1, 2}` with the full nine-row table of the source (Lean
//!   `no_common_scale`).

use omega_codex_kernels::spine::information::mixing_classification::{
    decode, gaussian_box, in_c, in_d, keeps_at, mix, nonneg_on_box, psd, qf, qloc, quarter_turn_on_box, r1,
    r1_scales, s17, six_form_checks, u_pert,
};

#[test]
fn six_forms_pass_14406_checks() {
    let (run, ok) = six_form_checks(3);
    assert_eq!(run, 14_406);
    assert_eq!(ok, 14_406);
}

#[test]
fn psd_and_quarter_turn_criteria_on_triples() {
    for a in -3..=3 {
        for d in -3..=3 {
            for c in -3..=3 {
                assert_eq!(nonneg_on_box(a, d, c, 6), psd(a, d, c), "psd at {a} {d} {c}");
                assert_eq!(quarter_turn_on_box(a, d, c, 3), a == c && d == 0, "rot at {a} {d} {c}");
            }
        }
    }
}

#[test]
fn anisotropic_form_keeps_and_is_not_the_norm() {
    let f = |z| qf(1, 0, 2, z);
    let bx = gaussian_box(3);
    assert!(bx.iter().all(|&x| bx.iter().all(|&y| keeps_at(&f, &f, 2, 1, x, y))));
    assert_eq!((f((1, 0)), f((0, 1))), (1, 2));
}

#[test]
fn seventeen_tests_accept_data_with_no_global_extension() {
    let tests = s17();
    assert_eq!(tests.len(), 17);
    assert!(tests.iter().all(|&(a, b)| keeps_at(&qloc, &qloc, 2, 1, a, b)));
    assert!(!keeps_at(&qloc, &qloc, 2, 1, (1, 0), (1, 0)));
    // the forced global form: A = 1, C = 0, D = D+ - A - C = 1
    assert_eq!(qf(1, 1, 0, (1, -2)), -1);
    // perturbation at z* = 3 passes all seventeen tests, fails at (3, 0)
    let u = |z| u_pert(3, z);
    let v = |z| qf(1, 0, 1, z);
    assert!(tests.iter().all(|&(a, b)| keeps_at(&u, &v, 2, 1, a, b)));
    assert_eq!(u((3, 0)) + v((0, 0)), 10);
    assert_eq!(u((3, 0)) + v((3, 0)), 19);
    assert!(!keeps_at(&u, &v, 2, 1, (3, 0), (0, 0)));
}

#[test]
fn mixing_is_a_bijection_c_to_d() {
    for n in 0..=6i64 {
        let cs: Vec<_> = gaussian_box(n).into_iter().filter(|&s| in_c(n, s)).collect();
        let ds: Vec<_> = gaussian_box(2 * n).into_iter().filter(|&t| in_d(n, t)).collect();
        assert_eq!(cs.len() as i64, (2 * n + 1) * (2 * n + 1));
        assert_eq!(ds.len(), cs.len());
        for &s in &cs {
            assert!(in_d(n, mix(s)));
            assert_eq!(decode(mix(s)), s);
        }
        for &t in &ds {
            assert!(in_c(n, decode(t)));
            assert_eq!(mix(decode(t)), t);
        }
    }
    assert!(gaussian_box(4).into_iter().all(|s| mix(s) != (1, 0)));
}

#[test]
fn r1_is_additive_but_has_no_common_scale() {
    let bx = gaussian_box(2);
    for &x in &bx {
        for &y in &bx {
            if x.0 * y.0 >= 0 && x.1 * y.1 >= 0 {
                assert_eq!(r1((x.0 + y.0, x.1 + y.1)), r1(x) + r1(y));
            }
        }
    }
    assert_eq!((r1((0, 0)), r1((1, 0)), r1((0, 1))), (0, 1, 1));
    let table: Vec<((i64, i64), (i64, i64), u64, u64)> =
        gaussian_box(1).into_iter().map(|s| (s, mix(s), r1(s), r1(mix(s)))).collect();
    let expected = [
        ((-1, -1), (-2, 0), 2, 2),
        ((-1, 0), (-1, -1), 1, 2),
        ((-1, 1), (0, -2), 2, 2),
        ((0, -1), (-1, 1), 1, 2),
        ((0, 0), (0, 0), 0, 0),
        ((0, 1), (1, -1), 1, 2),
        ((1, -1), (0, 2), 2, 2),
        ((1, 0), (1, 1), 1, 2),
        ((1, 1), (2, 0), 2, 2),
    ];
    assert_eq!(table, expected);
    assert_eq!(r1_scales(1), vec![(1, 1), (2, 1)]);
}

// DER-12303 (`WitnessedDifference.SignMatrixMixing`): N sectors and sign matrices.
// - the Sylvester matrices: H4ᵀH4 = H4² = 4I, H8ᵀH8 = H8² = 8I; six forms on {0,1,i}^4
//   (486 checks) and {0,1,i}^8 (39,366 checks) keep weight at scale N (Lean `h4_keeps`);
// - all 65,536 sign matrices of order 4: exactly 768 have TᵀT = 4I, and the common |z|²
//   keeps weight on the six states e_j + e_l for exactly those 768;
// - cyclic N = 3, 4: of all 3^(2N) sampled assignments and six scales, only the zero
//   assignment passes (Lean `cyclic3_only_zero`, `cyclic4_only_zero`);
// - the weighted example TᵀDT = 3D with T = [[1,2],[1,-1]], D = diag(1,2) (Lean
//   `weighted_keeps`); the H4 perturbation at z* = 5 passes all 81 states of {0,1,i}^4 and
//   reads 26 -> 101 at (5,0,0,0) (Lean `h4_perturbation_witness`); the source's small table.

mod sign_matrices {
    use omega_codex_kernels::spine::information::mixing_classification::{
        apply, cyclic_sampled_census, gram, hadamard_form_checks, qf, readout, scalar, sign_matrix_census_4,
        sylvester, u_pert, weighted_gram, zero_one_i_states, Mat, P,
    };

    fn square(t: &Mat) -> Mat {
        let n = t.len();
        (0..n).map(|i| (0..n).map(|j| (0..n).map(|k| t[i][k] * t[k][j]).sum()).collect()).collect()
    }

    #[test]
    fn hadamard_identities_and_form_checks() {
        for (k, n) in [(2u32, 4usize), (3, 8)] {
            let h = sylvester(k);
            assert_eq!(gram(&h), scalar(n, n as i64));
            assert_eq!(square(&h), scalar(n, n as i64));
        }
        assert_eq!(hadamard_form_checks(2), (486, 486));
        assert_eq!(hadamard_form_checks(3), (39_366, 39_366));
    }

    #[test]
    fn sign_matrix_census_order_four() {
        assert_eq!(sign_matrix_census_4(), (768, 768, 768));
    }

    #[test]
    fn cyclic_keeps_only_zero_on_samples() {
        for n in [3usize, 4] {
            let (passed, nonzero) = cyclic_sampled_census(n);
            assert_eq!(nonzero, 0, "cyclic N = {n}");
            assert_eq!(passed, 6, "cyclic N = {n}: the zero assignment at each scale");
        }
    }

    #[test]
    fn weighted_example_and_perturbation() {
        let t: Mat = vec![vec![1, 2], vec![1, -1]];
        assert_eq!(weighted_gram(&t, &[1, 2]), vec![vec![3, 0], vec![0, 6]]);
        assert_ne!(gram(&t), scalar(2, 2));
        let h = sylvester(2);
        let norm = |z: P| qf(1, 0, 1, z);
        let pert = |z: P| u_pert(5, z);
        let fs: Vec<&dyn Fn(P) -> i128> = vec![&pert, &norm, &norm, &norm];
        let states = zero_one_i_states(4);
        assert_eq!(states.len(), 81);
        assert!(states.iter().all(|s| readout(&fs, &apply(&h, s)) == 4 * readout(&fs, s)));
        let w = vec![(5, 0), (0, 0), (0, 0), (0, 0)];
        assert_eq!((readout(&fs, &w), readout(&fs, &apply(&h, &w))), (26, 101));
    }

    #[test]
    fn small_table_of_the_source() {
        let mut rows = Vec::new();
        for (a, d, c) in [(1, 2, 1), (1, 0, 2)] {
            for k in [2u32, 3] {
                let h = sylvester(k);
                let n = h.len();
                let f = move |z: P| qf(a, d, c, z);
                let fs: Vec<&dyn Fn(P) -> i128> = (0..n).map(|_| &f as &dyn Fn(P) -> i128).collect();
                let mut s = vec![(0, 0); n];
                s[0] = (1, 0);
                s[1] = (0, 1);
                rows.push((n, readout(&fs, &s), readout(&fs, &apply(&h, &s))));
            }
        }
        assert_eq!(rows, vec![(4, 2, 8), (8, 2, 16), (4, 3, 12), (8, 3, 24)]);
    }
}

// DER-12304 (`WitnessedDifference.InnerSeparability`):
// - w(m^2 + n^2) is split and doubles under M for w in 0..=3 on the box -4..=4 (Lean
//   `split_square_keeps`);
// - for every integer triple in -3..=3 cubed on the box -3..=3: the M law holds iff C = A - D
//   (Lean `m_law_iff`), the M' law iff A = C and D = 0 (Lean `mprime_law_iff`), the same set
//   as quarter-turn invariance (Lean `mprime_law_iff_quarter_turn`), and the two-equality
//   certificate picks exactly A = C, D = 0 (Lean `certificate`);
// - the table for 3m^2 + 2mn + n^2 of the source (Lean `m_law_counterexample`);
// - the mod-3 function passes the certificate and is split but q(2,0) = 1 (Lean
//   `mod3_certificate_without_background`);
// - typed depth k = 1, 2, 3 with the block form I ⊗ Q* keeps the M law on every state with
//   entries in -1..=1, so depth does not force the square.

mod inner_separability {
    use omega_codex_kernels::spine::information::mixing_classification::{
        depth_block_keeps, form_law_on_box, gaussian_box, m_map, m_prime, q3, qf, quarter_turn_on_box,
    };

    #[test]
    fn split_square_doubles() {
        for w in 0..=3i128 {
            let q = |z: (i64, i64)| w * ((z.0 as i128).pow(2) + (z.1 as i128).pow(2));
            for z in gaussian_box(4) {
                assert_eq!(q(z), q((z.0, 0)) + q((0, z.1)));
                assert_eq!(q(m_map(z)), 2 * q(z));
            }
        }
    }

    #[test]
    fn the_two_conventions_and_the_certificate() {
        for a in -3..=3 {
            for d in -3..=3 {
                for c in -3..=3 {
                    assert_eq!(form_law_on_box(a, d, c, m_map, 3), c == a - d, "M at {a} {d} {c}");
                    let mp = form_law_on_box(a, d, c, m_prime, 3);
                    assert_eq!(mp, a == c && d == 0, "M' at {a} {d} {c}");
                    assert_eq!(mp, quarter_turn_on_box(a, d, c, 3));
                    let (q10, q01, q11) = (qf(a, d, c, (1, 0)), qf(a, d, c, (0, 1)), qf(a, d, c, (1, 1)));
                    assert_eq!(q11 == 2 * q10 && q11 == q10 + q01, a == c && d == 0);
                }
            }
        }
    }

    #[test]
    fn counterexample_table() {
        let q = |z| qf(3, 2, 1, z);
        let rows: Vec<_> = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1)]
            .into_iter()
            .map(|z| (z, q(z), q(m_map(z)), q(m_prime(z)), q(m_prime(z)) - 2 * q(z)))
            .collect();
        assert_eq!(
            rows,
            vec![
                ((1, 0), 3, 6, 6, 0),
                ((0, 1), 1, 2, 2, 0),
                ((1, 1), 6, 12, 4, -8),
                ((1, -1), 2, 4, 12, 8),
                ((2, 1), 17, 34, 18, -16)
            ]
        );
    }

    #[test]
    fn mod3_and_depth() {
        assert_eq!((q3((0, 0)), q3((1, 0)), q3((0, 1)), q3((1, 1)), q3((2, 0))), (0, 1, 1, 2, 1));
        assert!(gaussian_box(5).into_iter().all(|z| q3(z) == q3((z.0, 0)) + q3((0, z.1))));
        for k in 1..=3 {
            assert!(depth_block_keeps(k), "depth {k}");
        }
    }
}

mod unit_calibration {
    use omega_codex_kernels::spine::information::mixing_classification::{
        e_norm, gaussian_box, m_map, mark, coprime_weight_on_lattice, value_gcd_on_box,
    };

    #[test]
    fn rescaling_keeps_the_laws() {
        for w in 1..=4i128 {
            for z in gaussian_box(4) {
                let q = |z| w * e_norm(z);
                assert_eq!(q(z), q((z.0, 0)) + q((0, z.1)));
                assert_eq!(q(m_map(z)), 2 * q(z));
            }
            assert_eq!(w * e_norm((1, 0)), w);
        }
    }

    #[test]
    fn coprime_count_and_marks() {
        let g: Vec<_> = (0..=4).map(|w| value_gcd_on_box(w, 3)).collect();
        assert_eq!(g, vec![0, 1, 2, 3, 4]);
        for z in gaussian_box(4) {
            let (a, b) = ((z.0 as i128).abs(), (z.1 as i128).abs());
            assert_eq!(e_norm(z) - mark(z), a * (a - 1) + b * (b - 1));
            assert_eq!(e_norm(z) == mark(z), a <= 1 && b <= 1);
        }
    }

    #[test]
    fn lattice_table_and_normalization() {
        assert_eq!(
            [0, 1, -1].map(|r| coprime_weight_on_lattice(r, 3)),
            [(1, 1), (1, 2), (2, 1)]
        );
        // a normalization over S = {(1,0),(0,1),(1,1)} fixes w = 1/4; ratios do not move with w
        let s = [(1, 0), (0, 1), (1, 1)];
        assert_eq!(s.iter().map(|&z| e_norm(z)).sum::<i128>(), 4);
        for w in 1..=3i128 {
            assert_eq!((w * e_norm((1, 1))) * e_norm((1, 0)), (w * e_norm((1, 0))) * e_norm((1, 1)));
            assert_eq!(w * e_norm((1, 0)), w * mark((1, 0)));
        }
    }
}

/// Review of 2026-11-18: values outside the fixed-width range give an explicit out-of-range
/// result or stop, never a verdict. Run in debug and with `--release`.
mod range_boundary {
    use omega_codex_kernels::spine::information::mixing_classification::{
        keeps_at, psd, qf, try_keeps_at, try_qf, OutOfRange,
    };

    fn norm(z: (i64, i64)) -> i128 {
        qf(1, 0, 1, z)
    }

    #[test]
    fn scale_eighteen_at_two_to_the_62_is_out_of_range() {
        // exact sides 2^125 and 18 · 2^124 differ by 2^128; i128 cannot hold the right side
        assert_eq!(try_keeps_at(&norm, &norm, 18, 1, (1i64 << 62, 0), (0, 0)), Err(OutOfRange));
        // inside the range the same point gets its true verdict
        assert_eq!(try_keeps_at(&norm, &norm, 2, 1, (1i64 << 62, 0), (0, 0)), Ok(true));
    }

    #[test]
    #[should_panic(expected = "out of the i64/i128 range")]
    fn keeps_at_stops_instead_of_answering() {
        keeps_at(&norm, &norm, 18, 1, (1i64 << 62, 0), (0, 0));
    }

    #[test]
    fn psd_is_exact_at_the_ends_of_i64() {
        assert!(psd(i64::MAX, 0, i64::MAX));
        assert!(psd(i64::MAX, i64::MIN + 1, i64::MAX));
        assert!(!psd(1, i64::MIN, 1));
        assert!(!psd(i64::MIN, 0, i64::MAX));
    }

    #[test]
    fn qf_reports_out_of_range() {
        assert_eq!(try_qf(i64::MAX, 0, 0, (i64::MAX, 0)), Err(OutOfRange));
        assert_eq!(try_qf(1, 0, 1, (1i64 << 62, 0)), Ok(1i128 << 124));
    }
}

/// Review of 2026-11-18: a non-orthogonal sign matrix can keep a signed additive summary.
mod signed_summary {
    use omega_codex_kernels::spine::information::mixing_classification::{apply, gaussian_box, gram, scalar, Mat};

    #[test]
    fn all_ones_keeps_the_real_part_sum() {
        let t: Mat = vec![vec![1, 1], vec![1, 1]];
        assert_ne!(gram(&t), scalar(2, 2));
        let r = |a: &[(i64, i64)]| -> i64 { a.iter().map(|z| z.0).sum() };
        for a in gaussian_box(3) {
            for b in gaussian_box(3) {
                assert_eq!(r(&apply(&t, &[a, b])), 2 * r(&[a, b]));
            }
        }
    }
}
