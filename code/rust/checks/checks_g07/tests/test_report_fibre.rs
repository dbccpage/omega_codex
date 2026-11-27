//! Checks for DER-12800 (`BlackHoles.ReportFibre`, Rust module
//! `omega_codex_kernels::spine::information::report_fibre`).
//!
//! What is compared with what:
//! - for every bijection `u` of `0..n` (n <= 5) and every report `r : 0..n -> 0..m` (m <= 3),
//!   read-back of `r` after `u` exists exactly when read-back of `r` exists (Lean
//!   `readBack_after_step_iff`), the fibre sizes agree, and the read-back is carried across
//!   explicitly as `u^{-1} . g`; the count of reports with a read-back equals the falling
//!   factorial `m (m - 1) ... (m - n + 1)`, computed independently;
//! - for every square count matrix of size 2 or 3 with entries 0..=2: mass is kept on the box
//!   of count vectors exactly when every column sums to 1, and among those, the matrix is
//!   injective on the box exactly when it is a permutation matrix (2 of 4, 6 of 27); so mass
//!   keeping alone does not give injectivity (Lean `mass_keeping_not_injective`);
//! - every 2 x 2 integer matrix with entries in -3..=3 and `K^T K = 2 I` (8 of them) has no
//!   integer inverse, though each is injective (Lean `hadamard_no_integer_inverse`).
//!
//! Finite checks are evidence for the cases run; the general statements are the Lean module.

use omega_codex_kernels::spine::information::report_fibre::{
    after_step, apply_counts, count_box, fibre_sizes, injective_on_box, integer_inverse, inverse,
    keeps_mass_on_box, mul2, read_back, reads_back,
};

fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for p in permutations(n - 1) {
        for pos in 0..n {
            let mut q = p.clone();
            q.insert(pos, n - 1);
            out.push(q);
        }
    }
    out
}

fn all_maps(n: usize, m: usize) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::new();
        for f in &out {
            for b in 0..m {
                let mut g = f.clone();
                g.push(b);
                next.push(g);
            }
        }
        out = next;
    }
    out
}

fn falling(m: usize, n: usize) -> usize {
    (0..n).map(|i| m.saturating_sub(i)).product()
}

#[test]
fn reversible_step_carries_report_loss_unchanged() {
    let mut cases = 0usize;
    for n in 1..=5 {
        let perms = permutations(n);
        assert_eq!(perms.len(), (1..=n).product::<usize>());
        for m in 1..=3 {
            let reports = all_maps(n, m);
            let with_rb = reports.iter().filter(|r| read_back(r, m).is_some()).count();
            assert_eq!(with_rb, falling(m, n), "n={n} m={m}");
            for u in &perms {
                let inv = inverse(u).expect("permutation");
                for r in &reports {
                    let ru = after_step(r, u);
                    let before = read_back(r, m);
                    let after = read_back(&ru, m);
                    assert_eq!(before.is_some(), after.is_some());
                    assert_eq!(fibre_sizes(r, m), fibre_sizes(&ru, m));
                    if let Some(g) = before {
                        let carried: Vec<usize> = g.iter().map(|&x| inv[x]).collect();
                        assert!(reads_back(&ru, &carried));
                    }
                    cases += 1;
                }
            }
        }
    }
    // sum over n of n! * (1 + 2^n + 3^n)
    assert_eq!(cases, 1 * 6 + 2 * 14 + 6 * 36 + 24 * 98 + 120 * 276);
}

#[test]
fn non_bijections_have_no_inverse() {
    assert_eq!(inverse(&[0, 0]), None);
    assert_eq!(inverse(&[1, 2]), None);
    assert_eq!(inverse(&[2, 0, 1]), Some(vec![1, 2, 0]));
}

fn all_count_matrices(n: usize) -> Vec<Vec<Vec<u64>>> {
    let cells = count_box(n * n, 2);
    cells.into_iter().map(|c| c.chunks(n).map(|r| r.to_vec()).collect()).collect()
}

fn is_permutation_matrix(mat: &[Vec<u64>]) -> bool {
    let n = mat.len();
    (0..n).all(|i| mat[i].iter().sum::<u64>() == 1) && (0..n).all(|j| (0..n).map(|i| mat[i][j]).sum::<u64>() == 1)
}

#[test]
fn mass_keeping_does_not_give_injectivity() {
    for (n, keepers, injective) in [(2usize, 4usize, 2usize), (3, 27, 6)] {
        let mut k = 0;
        let mut inj = 0;
        for mat in all_count_matrices(n) {
            let cols_one = (0..n).all(|j| (0..n).map(|i| mat[i][j]).sum::<u64>() == 1);
            let keeps = keeps_mass_on_box(&mat, 2);
            assert_eq!(keeps, cols_one);
            if keeps {
                k += 1;
                let injb = injective_on_box(&mat, 2);
                assert_eq!(injb, is_permutation_matrix(&mat));
                if injb {
                    inj += 1;
                }
            }
        }
        assert_eq!((k, inj), (keepers, injective), "n={n}");
    }
    let merge = vec![vec![1, 1], vec![0, 0]];
    assert_eq!(apply_counts(&merge, &[1, 0]), vec![1, 0]);
    assert_eq!(apply_counts(&merge, &[0, 1]), vec![1, 0]);
}

#[test]
fn scaled_orthogonal_integer_matrices_have_no_integer_inverse() {
    let mut found = Vec::new();
    for a in -3i64..=3 {
        for b in -3i64..=3 {
            for c in -3i64..=3 {
                for d in -3i64..=3 {
                    let k = [[a, b], [c, d]];
                    let kt = [[a, c], [b, d]];
                    if mul2(kt, k) == [[2, 0], [0, 2]] {
                        found.push(k);
                    }
                }
            }
        }
    }
    assert_eq!(found.len(), 8);
    for k in found {
        assert_eq!(integer_inverse(k), None, "{k:?}");
        // injective: K^T K = 2 I, so K v = K w gives 2 v = 2 w
        let mut seen = std::collections::BTreeSet::new();
        for x in -4i64..=4 {
            for y in -4i64..=4 {
                assert!(seen.insert((k[0][0] * x + k[0][1] * y, k[1][0] * x + k[1][1] * y)));
            }
        }
    }
    let unimodular = [[2, 1], [1, 1]];
    let inv = integer_inverse(unimodular).unwrap();
    assert_eq!(mul2(inv, unimodular), [[1, 0], [0, 1]]);
}
