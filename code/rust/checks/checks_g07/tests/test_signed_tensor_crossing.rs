//! Integration and cross-verification suite for Milestone M3 (`FI-04..FI-11`, `FI-13`, `FI-16`).
//!
//! Cross-checks `omega_codex_kernels::spine::signed_tensor_crossing` against:
//! 1. `linear_algebra::backend::basic_matrix::BasicMatrix` (`BigRational` and `Rational64` RREF,
//!    pivot columns, kernel basis, and `admit_rank_nullity`),
//! 2. Exhaustive `135,135`-tree (`n = 8`), `945`-tree (`n = 6`), and `15`-tree (`n = 4`) evaluation,
//! 3. `checks_g07::check_complexity_small_instances` (`sign_sum`, `cnf_for_zero_set`, `count_models`)
//!    plus hostile promise-enforcing `#3-SAT` fuzzing and overflow-safe decoder checks,
//! 4. `checks_g02` static bypass parity (`LeanBypassScan::is_core_clean`, `has_unsupported_declaration`)
//!    and live zero-system-temp `Lean.collectAxioms` census on `Computation.SignedTensorCrossing`
//!    and `FromU0ToComputation.SignedTensorReframing`.

use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::image_kernel::{admit_rank_nullity, ExactRowReduction};
use linear_algebra::linear_algebra::rank::{
    compute_exact_rank, exact_rank_and_nullity, validate_rank_bound,
};
use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use num_traits::Zero;
use omega_codex_kernels::spine::signed_tensor_crossing::*;
use omega_codex_kernels::ExactRat;

fn exact_rat_to_big_rational(r: ExactRat) -> BigRational {
    BigRational::new(BigInt::from(r.num()), BigInt::from(r.den()))
}

fn exact_rat_to_rat64(r: ExactRat) -> Rational64 {
    let n = i64::try_from(r.num()).expect("fits in i64");
    let d = i64::try_from(r.den()).expect("fits in i64");
    Rational64::new(n, d)
}

fn to_big_matrix(mat: &ExactRatMatrix) -> BasicMatrix<BigRational> {
    let data: Vec<BigRational> = mat.as_slice().iter().copied().map(exact_rat_to_big_rational).collect();
    BasicMatrix::from_row_major(mat.rows(), mat.cols(), data).expect("valid BigRational matrix")
}

fn to_rat64_matrix(mat: &ExactRatMatrix) -> BasicMatrix<Rational64> {
    let data: Vec<Rational64> = mat.as_slice().iter().copied().map(exact_rat_to_rat64).collect();
    BasicMatrix::from_row_major(mat.rows(), mat.cols(), data).expect("valid Rational64 matrix")
}

fn assert_spine_and_linear_algebra_rref_agree(mat: &ExactRatMatrix, expected_rank: usize) {
    let spine_red = exact_rat_rank_and_rref(mat).expect("spine RREF");
    assert_eq!(spine_red.rank, expected_rank);
    validate_rank_bound(mat.rows(), mat.cols(), spine_red.rank).expect("rank within matrix bounds");

    let bm_big = to_big_matrix(mat);
    let big_red = bm_big.rank_and_rref().expect("BigRational RREF");
    let big_ker = bm_big.kernel_basis().expect("BigRational kernel");
    let big_rn = admit_rank_nullity(&big_red, &big_ker, bm_big.cols()).expect("BigRational rank-nullity");
    assert_eq!(big_red.rank(), expected_rank);
    assert_eq!(big_red.pivot_columns(), spine_red.pivot_columns.as_slice());
    assert_eq!(big_rn.rank(), expected_rank);
    assert_eq!(big_rn.nullity(), mat.cols() - expected_rank);

    let bm_r64 = to_rat64_matrix(mat);
    let r64_red = bm_r64.rank_and_rref().expect("Rational64 RREF");
    let r64_ker = bm_r64.kernel_basis().expect("Rational64 kernel");
    let r64_rn = admit_rank_nullity(&r64_red, &r64_ker, bm_r64.cols()).expect("Rational64 rank-nullity");
    assert_eq!(compute_exact_rank(&bm_r64).expect("compute_exact_rank"), expected_rank);
    assert_eq!(
        exact_rank_and_nullity(&bm_r64).expect("exact_rank_and_nullity"),
        (expected_rank, mat.cols() - expected_rank)
    );
    assert_eq!(r64_red.rank(), expected_rank);
    assert_eq!(r64_red.pivot_columns(), spine_red.pivot_columns.as_slice());
    assert_eq!(r64_rn.nullity(), mat.cols() - expected_rank);

    // Entry-by-entry RREF parity across ExactRatMatrix, BigRational, and Rational64.
    for r in 0..mat.rows() {
        for c in 0..mat.cols() {
            let sr = spine_red.rref.get(r, c).expect("spine rref entry");
            let br = big_red.rref().get(r, c).expect("big rref entry");
            let rr = r64_red.rref().get(r, c).expect("r64 rref entry");
            assert_eq!(exact_rat_to_big_rational(sr), br);
            assert_eq!(exact_rat_to_rat64(sr), rr);
        }
    }

    // Kernel basis nullspace check M * v == 0.
    let spine_ker = exact_rat_kernel_basis(&spine_red).expect("spine kernel basis");
    assert_eq!(spine_ker.len(), mat.cols() - expected_rank);
    for vec in &spine_ker {
        let col_mat = ExactRatMatrix::from_row_major(mat.cols(), 1, vec.clone()).expect("col vec");
        let prod = mat.checked_mul(&col_mat).expect("M * v");
        assert!(prod.as_slice().iter().all(|&x| x == ExactRat::zero()));
    }
    for vec in big_ker.vectors() {
        let col_mat = BasicMatrix::from_row_major(bm_big.cols(), 1, vec.clone()).expect("big col vec");
        let prod = bm_big.checked_mul(&col_mat).expect("big M * v");
        assert!(prod.as_slice().iter().all(BigRational::is_zero));
    }
}

#[test]
fn test_fi04_fi05_fi06_census_and_all_nine_q_ranks_cross_checked() {
    let census = verify_crossing3_census().expect("4096-input crossing3 census");
    assert_eq!(census.checked_inputs, 4096);
    assert_eq!(census.abs_failure_count, 448);
    assert_eq!(
        census.canonical_abs_witness,
        (Block3::ZERO, Block3::ZERO, Block3::ONE, Block3::ONE)
    );
    assert_eq!(census.asymmetry_witness, (Block3::try_new(4).unwrap(), Block3::try_new(2).unwrap()));
    assert_eq!(census.piece_r_histogram, (224, 3584, 288));
    assert_eq!(census.piece_c_histogram, (224, 3584, 288));
    assert!(Block3::try_new(8).is_err());

    let summary = compute_all_crossing3_split_ranks().expect("split rank summary");
    assert_eq!(summary.row, (64, 8, 64));
    assert_eq!(summary.col, (64, 64, 8));
    assert_eq!(summary.diag, (1, 29, 29));
    assert_eq!(summary.parity_q_ranks, (8, 8, 8));
    assert_eq!(summary.mod2_row, (0, 8, 8));

    let expected_table = [
        (TensorKind3::CrossingX, SplitAxis::Row, 64usize),
        (TensorKind3::PieceR, SplitAxis::Row, 8usize),
        (TensorKind3::PieceC, SplitAxis::Row, 64usize),
        (TensorKind3::CrossingX, SplitAxis::Col, 64usize),
        (TensorKind3::PieceR, SplitAxis::Col, 64usize),
        (TensorKind3::PieceC, SplitAxis::Col, 8usize),
        (TensorKind3::CrossingX, SplitAxis::Diag, 1usize),
        (TensorKind3::PieceR, SplitAxis::Diag, 29usize),
        (TensorKind3::PieceC, SplitAxis::Diag, 29usize),
        (TensorKind3::ParityP, SplitAxis::Row, 8usize),
        (TensorKind3::ParityP, SplitAxis::Col, 8usize),
        (TensorKind3::ParityP, SplitAxis::Diag, 8usize),
    ];
    for (kind, axis, exp_rank) in expected_table {
        let mat = split_matrix_exact_rat(kind, axis);
        assert_spine_and_linear_algebra_rref_agree(&mat, exp_rank);
    }

    // Constructive quasi-inverse and 29-coset factorization cross-checked in BasicMatrix.
    verify_piece_c_row_quasi_inverse().expect("pieceC quasi-inverse");
    verify_piece_r_diag_basis29().expect("pieceR 29-coset basis");
    let l29 = to_big_matrix(&diag_basis_left29_matrix().expect("L29"));
    let r29 = to_big_matrix(&diag_basis_right29_matrix().expect("R29"));
    let l29_t = l29.try_transpose().expect("L29^T");
    let recon = l29_t.checked_mul(&r29).expect("L29^T * R29");
    assert_eq!(recon, to_big_matrix(&split_matrix_exact_rat(TensorKind3::PieceR, SplitAxis::Diag)));
    let gram = r29.checked_mul(&r29.try_transpose().expect("R29^T")).expect("R29 * R29^T");
    assert_eq!(gram.rank().expect("Gram rank"), 29);

    // Nonnegative crossing decomposition lower-bound checks & refusal controls.
    let scope = nonneg_decomp_scope();
    scope.validate().expect("nonneg scope valid");
    let mut r_prime = vec![ExactRat::zero(); 4096];
    let mut c_prime = vec![ExactRat::zero(); 4096];
    for idx in 0..4096usize {
        let x = Block3::try_new(((idx >> 9) & 7) as u8).unwrap();
        let y = Block3::try_new(((idx >> 6) & 7) as u8).unwrap();
        let u = Block3::try_new(((idx >> 3) & 7) as u8).unwrap();
        let v = Block3::try_new((idx & 7) as u8).unwrap();
        if crossing3(x, y, u, v) == 1 {
            if (x.index() + y.index()) % 2 == 0 {
                r_prime[idx] = ExactRat::new(3, 2).unwrap();
            } else {
                r_prime[idx] = ExactRat::new(1, 2).unwrap();
                c_prime[idx] = ExactRat::one();
            }
        }
    }
    let rep = check_nonneg_crossing_decomposition(ExactRat::new(3, 2).unwrap(), &r_prime, &c_prime)
        .expect("fractional nonneg split");
    assert!(rep.rank_sum >= 64);
    assert_eq!(rep.lower_bound, 64);
    assert!(check_nonneg_crossing_decomposition(ExactRat::zero(), &r_prime, &c_prime).is_err());
}

fn dense_unpermuted_lemma2_matrix(lam: usize, i: usize, axis: SplitAxis) -> BasicMatrix<BigRational> {
    let d = 1usize << lam;
    let dim = d * d;
    let t = num_blocks3(lam).expect("num_blocks3");
    let blocks: Vec<Vec<Block3>> = (0..d)
        .map(|m| {
            let bits: Vec<bool> = (0..lam).map(|b| ((m >> b) & 1) != 0).collect();
            pad_cut_blocks3(lam, &bits).expect("pad_cut_blocks3")
        })
        .collect();
    BasicMatrix::try_from_fn(dim, dim, |row, col| {
        let a = row / d;
        let b = row % d;
        let c = col / d;
        let e = col % d;
        let val = match axis {
            SplitAxis::Row => piece_a_blocks(t, i, &blocks[a], &blocks[b], &blocks[c], &blocks[e]).unwrap(),
            SplitAxis::Col => piece_a_blocks(t, i, &blocks[a], &blocks[c], &blocks[b], &blocks[e]).unwrap(),
            SplitAxis::Diag => unreachable!(),
        };
        BigRational::from_integer(BigInt::from(val))
    })
    .expect("dense BasicMatrix")
}

#[test]
fn test_fi07_lemma2_lambda_1_to_6_coset_and_dense_basic_matrix_ranks() {
    // Expected exact rank profiles across lam = 1..=6 (including right-zero-padded blocks).
    let expected_profiles: [(usize, &[usize], &[usize]); 6] = [
        (1, &[2, 2], &[2, 2]),
        (2, &[4, 16], &[16, 4]),
        (3, &[8, 64], &[64, 8]),
        (4, &[16, 144, 128], &[128, 144, 16]),
        (5, &[32, 352, 1024], &[1024, 352, 32]),
        (6, &[64, 960, 4096], &[4096, 960, 64]),
    ];

    for (lam, exp_row, exp_col) in expected_profiles {
        verify_c_row_col_bounds(lam).expect("c_row + c_col bounds");
        let (rr, cr) = compute_lemma2_coset_ranks(lam).expect("coset ranks");
        assert_eq!(rr.as_slice(), exp_row, "row rank mismatch at lam={lam}");
        assert_eq!(cr.as_slice(), exp_col, "col rank mismatch at lam={lam}");

        // Full dense unpermuted BasicMatrix<BigRational>::rank_and_rref() on lam = 1..=4
        // (4x4, 16x16, 64x64, 256x256) confirming coset-sum rank == full unpermuted matrix rank!
        if lam <= 4 {
            let t = num_blocks3(lam).unwrap();
            for i in 0..=t {
                let dense_r = dense_unpermuted_lemma2_matrix(lam, i, SplitAxis::Row);
                let dense_c = dense_unpermuted_lemma2_matrix(lam, i, SplitAxis::Col);
                assert_eq!(dense_r.rank_and_rref().unwrap().rank(), exp_row[i]);
                assert_eq!(dense_c.rank_and_rref().unwrap().rank(), exp_col[i]);
            }
        }
    }

    // Cross-check ALL 64 64x64 parity-sector blocks of lam = 6 (t = 2) via BOTH
    // BasicMatrix<BigRational>::rank_and_rref() and BasicMatrix<Rational64>::rank_and_rref()!
    let l6 = verify_lemma2_lambda6_profile().expect("lambda=6 profile");
    assert_eq!(l6.row_ranks, [64, 960, 4096]);
    assert_eq!(l6.col_ranks, [4096, 960, 64]);
    assert_eq!(l6.max_coeff_abs, [1, 2, 1]);
    assert_eq!(l6.c_row, [8, 11, 12]);
    assert_eq!(l6.c_col, [12, 11, 8]);

    let expected_sector_row = [1usize, 15, 64];
    let expected_sector_col = [64usize, 15, 1];
    let mut big_row_totals = [0usize; 3];
    let mut r64_row_totals = [0usize; 3];
    let mut big_col_totals = [0usize; 3];
    let mut r64_col_totals = [0usize; 3];

    for i in 0..=2usize {
        for k1 in Block3::all() {
            for k2 in Block3::all() {
                let sec_r = parity_sector_block_t2(i, SplitAxis::Row, k1, k2).expect("sec_r");
                let sec_c = parity_sector_block_t2(i, SplitAxis::Col, k1, k2).expect("sec_c");

                let br_r = to_big_matrix(&sec_r).rank_and_rref().expect("big sec_r").rank();
                let rr_r = to_rat64_matrix(&sec_r).rank_and_rref().expect("r64 sec_r").rank();
                let br_c = to_big_matrix(&sec_c).rank_and_rref().expect("big sec_c").rank();
                let rr_c = to_rat64_matrix(&sec_c).rank_and_rref().expect("r64 sec_c").rank();

                assert_eq!(br_r, expected_sector_row[i]);
                assert_eq!(rr_r, expected_sector_row[i]);
                assert_eq!(br_c, expected_sector_col[i]);
                assert_eq!(rr_c, expected_sector_col[i]);

                big_row_totals[i] += br_r;
                r64_row_totals[i] += rr_r;
                big_col_totals[i] += br_c;
                r64_col_totals[i] += rr_c;
            }
        }
    }
    assert_eq!(big_row_totals, [64, 960, 4096]);
    assert_eq!(r64_row_totals, [64, 960, 4096]);
    assert_eq!(big_col_totals, [4096, 960, 64]);
    assert_eq!(r64_col_totals, [4096, 960, 64]);
}

#[test]
fn test_fi08_fi09_fi10_exhaustive_135135_trees_and_winning_vs_losing_families() {
    // Surrounding finite network preservation: k = 1 concrete fixture & k = 2 multi-crossing.
    let (unsplit, br_r, br_c, plan_r, plan_c) = concrete_crossed_network_fixture().unwrap();
    assert_ne!(plan_r, plan_c);
    assert!(check_complete_contraction_plan(&br_r, &plan_r));
    assert!(check_complete_contraction_plan(&br_c, &plan_c));
    assert_eq!(eval_tensor_net(&unsplit).unwrap(), -64_752);
    assert_eq!(eval_plan(&br_r, &plan_r).unwrap(), -74_424);
    assert_eq!(eval_plan(&br_c, &plan_c).unwrap(), -55_080);
    assert!(eval_plan(&br_r, &PlanExpr::Unit).is_err());

    // Enumerate unordered contraction trees for n = 4 (15), n = 6 (945), and n = 8 (135,135).
    let trees4 = enumerate_unordered_contraction_trees(4).unwrap();
    let trees6 = enumerate_unordered_contraction_trees(6).unwrap();
    let trees8 = enumerate_unordered_contraction_trees(8).unwrap();
    assert_eq!(trees4.len(), 15);
    assert_eq!(trees6.len(), 945);
    assert_eq!(trees8.len(), 135_135);

    // Direct evaluation of tree_ops and tree_peak across ALL 135,135 8-node trees on
    // FramedCrossing8(64, 2, 4) and FramedCrossing8(32, 2, 4)!
    for (d, dc, dd, exp_u_ops, exp_u_pk, exp_s_ops, exp_s_pk) in [
        (64u64, 2u64, 4u64, 2_751_496_192u128, 4_194_304u128, 2_290_091_010u128, 2_097_152u128),
        (32u64, 2u64, 4u64, 343_941_120u128, 1_048_576u128, 287_310_850u128, 524_288u128),
    ] {
        let edges = framed_unsplit_edges(d, dc, dd);
        let dp = subset_dp_min_contraction_cost(8, &edges).unwrap();
        assert_eq!(dp.min_ops, exp_u_ops);
        assert_eq!(dp.min_peak, exp_u_pk);
        assert!(check_ops_trie(8, &edges, &dp.ops_trie).unwrap());
        assert!(check_peak_trie(8, &edges, &dp.peak_trie).unwrap());
        assert_eq!(trie_lookup(&dp.ops_trie, &[true; 8]), exp_u_ops);
        assert_eq!(trie_lookup(&dp.peak_trie, &[true; 8]), exp_u_pk);

        let led = framed_signed_ledger(d, dc, dd).unwrap();
        assert_eq!(led.total_arith_ops().unwrap(), exp_s_ops);
        assert_eq!(led.peak_memory_entries, exp_s_pk);

        let mut min_enum_ops = u128::MAX;
        let mut min_enum_pk = u128::MAX;
        for t in &trees8 {
            let op = tree_ops(8, &edges, t).unwrap();
            let pk = tree_peak(8, &edges, t).unwrap();
            assert!(exp_s_ops < op && exp_s_pk < pk);
            min_enum_ops = min_enum_ops.min(op);
            min_enum_pk = min_enum_pk.min(pk);
        }
        assert_eq!(min_enum_ops, exp_u_ops);
        assert_eq!(min_enum_pk, exp_u_pk);
    }

    // FramedCrossing8(128, 2, 32) and FramedCrossing8(32, 2, 2) tie-outs.
    let dp128 = subset_dp_min_contraction_cost(8, &framed_unsplit_edges(128, 2, 32)).unwrap();
    let led128 = framed_signed_ledger(128, 2, 32).unwrap();
    assert_eq!(dp128.min_ops, 1_260_573_032_448);
    assert_eq!(led128.total_arith_ops().unwrap(), 627_098_780_674);
    assert!(check_ops_trie(8, &framed_unsplit_edges(128, 2, 32), &dp128.ops_trie).unwrap());

    let dp32_2 = subset_dp_min_contraction_cost(8, &framed_unsplit_edges(32, 2, 2)).unwrap();
    let led32_2 = framed_signed_ledger(32, 2, 2).unwrap();
    assert_eq!(dp32_2.min_ops, 88_088_576);
    assert_eq!(dp32_2.min_peak, 524_288);
    assert_eq!(led32_2.total_arith_ops().unwrap(), 111_150_082);
    assert_eq!(led32_2.peak_memory_entries, 131_072);
    assert_eq!(4 * led32_2.peak_memory_entries, dp32_2.min_peak);

    // Disappearing-saving Family 1: Ladder2x(k+1) for k = 1, 2, 3 (including all 945 6-node trees at k=1).
    let l1_u_edges = ladder_unsplit_edges(1);
    let l1_r_edges = ladder_branch_edges(1, &[false]);
    let l1_c_edges = ladder_branch_edges(1, &[true]);
    // Lean's raw constructor consumes the entire list, even outside the length-k family.
    let extended = ladder_branch_edges(1, &[false, true]);
    assert_eq!(&extended[..l1_r_edges.len()], l1_r_edges.as_slice());
    assert_eq!(extended.len(), l1_r_edges.len() + 7);
    assert_eq!(extended.last(), Some(&WEdge { u: 6, v: 7, dim: 8 }));
    assert_eq!(
        trees4.iter().map(|t| tree_ops(4, &l1_u_edges, t).unwrap()).min().unwrap(),
        272
    );
    assert_eq!(
        trees4.iter().map(|t| tree_peak(4, &l1_u_edges, t).unwrap()).min().unwrap(),
        16
    );
    assert_eq!(
        trees6.iter().map(|t| tree_ops(6, &l1_r_edges, t).unwrap()).min().unwrap(),
        5_152
    );
    assert_eq!(
        trees6.iter().map(|t| tree_ops(6, &l1_c_edges, t).unwrap()).min().unwrap(),
        5_152
    );
    assert_eq!(
        trees6.iter().map(|t| tree_peak(6, &l1_r_edges, t).unwrap()).min().unwrap(),
        256
    );
    assert_eq!(ladder_signed_min_ledger(1).unwrap().total_arith_ops().unwrap(), 10_306);

    let l2_u = subset_dp_min_contraction_cost(6, &ladder_unsplit_edges(2)).unwrap();
    let l2_s = ladder_signed_min_ledger(2).unwrap();
    assert_eq!((l2_u.min_ops, l2_u.min_peak), (6_176, 256));
    assert_eq!((l2_s.total_arith_ops().unwrap(), l2_s.peak_memory_entries), (116_868, 512));

    let l3_u = subset_dp_min_contraction_cost(8, &ladder_unsplit_edges(3)).unwrap();
    let l3_s = ladder_signed_min_ledger(3).unwrap();
    assert_eq!((l3_u.min_ops, l3_u.min_peak), (16_416, 256));
    assert_eq!((l3_s.total_arith_ops().unwrap(), l3_s.peak_memory_entries), (512_264, 2_048));

    // Disappearing-saving Family 2: SeriesCells(k) for k = 1..=8.
    assert!(
        series_cells_global_signed_ledger(1).unwrap().total_arith_ops().unwrap()
            < series_cells_unsplit_ops(1).unwrap()
    );
    assert_eq!(series_cells_unsplit_ops(2).unwrap(), 5_502_992_385);
    assert_eq!(series_cells_global_signed_ledger(2).unwrap().branch_arith_ops, 9_160_364_036);
    assert_eq!(series_cells_global_signed_ledger(2).unwrap().total_arith_ops().unwrap(), 9_160_364_040);
    for k in 2..=8u32 {
        assert!(
            series_cells_unsplit_ops(u64::from(k)).unwrap()
                < series_cells_global_signed_ledger(k).unwrap().total_arith_ops().unwrap()
        );
    }
}

#[test]
fn test_fi11_certificates_tamper_refusals_and_party_pseudometrics() {
    let obs = framed64_obstruction_cert().unwrap();
    let up64 = framed64_upper_cert().unwrap();
    let up_l1 = ladder1_upper_cert().unwrap();
    let sem = concrete_semantic_cert().unwrap();
    let dual = concrete_dual_cert().unwrap();

    verify_obstruction_cert(&obs).unwrap();
    verify_upper_resource_cert(&up64).unwrap();
    verify_upper_resource_cert(&up_l1).unwrap();
    verify_semantic_cert(&sem).unwrap();
    verify_dual_reframing_cert(&dual).unwrap();

    // Tamper negative controls: every single corrupted field must fail closed.
    // One variable appears twice: only its two diagonal entries can contribute.
    let repeated = TensorFactor::try_new(vec![0, 0], vec![2, 2], vec![1, 99, -7, 4]).unwrap();
    let repeated_net = TensorNet::try_new(vec![2], vec![repeated.clone()]).unwrap();
    let repeated_plan = PlanExpr::SumWire(Box::new(PlanExpr::Leaf(0)), 0);
    assert_eq!(eval_tensor_net(&repeated_net).unwrap(), 5);
    assert_eq!(eval_plan(&repeated_net, &repeated_plan).unwrap(), 5);
    let malformed_empty = TensorNet { wire_dims: vec![0], factors: vec![repeated] };
    assert!(eval_tensor_net(&malformed_empty).is_err());

    let mut drifting = dual.clone();
    if let ResourceCert::Paired(upper, _) = &mut drifting.resource {
        upper.ledger.max_coeff_abs = 2;
        upper.ledger.coeff_bits = 2;
    } else {
        panic!("the fixture must include a paired resource witness");
    }
    assert!(verify_dual_reframing_cert(&drifting).is_err());

    let mut bad_sem = sem.clone();
    bad_sem.denom_scale = 1;
    assert!(verify_semantic_cert(&bad_sem).is_err());

    let mut bad_up = up_l1.clone();
    bad_up.outcome = CostOutcome::NetSaving;
    assert!(verify_upper_resource_cert(&bad_up).is_err());

    let mut unpaid = up64.clone();
    unpaid.ledger.reconstruction_ops = 0;
    assert!(verify_upper_resource_cert(&unpaid).is_err());
    let mut invalid_width = up64.clone();
    invalid_width.ledger.coeff_bits = 0;
    assert!(verify_upper_resource_cert(&invalid_width).is_err());
    invalid_width.ledger.max_coeff_abs = 0;
    assert!(verify_upper_resource_cert(&invalid_width).is_err());

    let pair = ContractionTree::Merge(Box::new(ContractionTree::Leaf(0)), Box::new(ContractionTree::Leaf(1)));
    for edge in [WEdge { u: 0, v: 1, dim: 0 }, WEdge { u: 0, v: 2, dim: 5 }] {
        let edges = [edge];
        assert!(tree_ops(2, &edges, &pair).is_err());
        assert!(tree_peak(2, &edges, &pair).is_err());
        assert!(check_ops_trie(2, &edges, &MaskTrie::Const(0)).is_err());
        assert!(check_peak_trie(2, &edges, &MaskTrie::Const(0)).is_err());
        assert!(subset_dp_min_contraction_cost(2, &edges).is_err());
    }

    // The exact optimum can be the largest representable cost.
    let maximal_edge = [WEdge { u: 0, v: 1, dim: u128::MAX }];
    let maximal = subset_dp_min_contraction_cost(2, &maximal_edge).unwrap();
    assert_eq!(maximal.min_ops, u128::MAX);
    assert_eq!(tree_ops(2, &maximal_edge, &maximal.min_ops_tree).unwrap(), maximal.min_ops);
    assert_eq!(maximal.min_peak, 1);

    let mut bad_obs = obs.clone();
    bad_obs.claimed_min_op += 1;
    assert!(verify_obstruction_cert(&bad_obs).is_err());

    let mut empty_scope_obs = obs.clone();
    empty_scope_obs.scope.cost_measure.clear();
    assert!(verify_obstruction_cert(&empty_scope_obs).is_err());

    let mismatched_paired = ResourceCert::Paired(up_l1, obs);
    assert!(verify_resource_cert(&mismatched_paired).is_err());

    // Terms & Receipt firewall.
    let ht = host_terms();
    assert!(receipt_summary_is_consistent(&ht, &framed64_receipt()));
    assert!(receipt_summary_is_consistent(&ht, &ladder_k4_receipt()));
    assert!(receipt_summary_is_consistent(&ht, &nonneg_obstruction_receipt()));
    assert!(!receipt_summary_is_consistent(&ht, &dynamics_separate_receipt()));
    assert!(verify_reframing_receipt(
        &ht,
        vec![
            "S0_lean_core_host".to_string(),
            "shared_matter_geometry_dynamics".to_string()
        ],
        &dual
    )
    .is_err());

    // Constructive party pseudometrics & negative controls.
    let pm = row_crossing_pseudometric().unwrap();
    assert_eq!(pm.dist(0, 1).unwrap(), ExactRat::zero());
    assert_eq!(pm.dist(0, 2).unwrap(), ExactRat::new_reduced(5, 6));
    assert_eq!(pm.dist(1, 2).unwrap(), ExactRat::new_reduced(5, 6));
    assert_eq!(pm.dist(0, 3).unwrap(), ExactRat::new_reduced(1, 2));
    assert_eq!(pm.dist(1, 3).unwrap(), ExactRat::new_reduced(1, 2));
    assert_eq!(pm.dist(2, 3).unwrap(), ExactRat::new_reduced(1, 3));
    assert!(!pm.is_metric_separated());
    assert_eq!(pm.non_separated_witness(), Some((0, 1)));
    assert_eq!(pm.zero_distance_quotient_classes(), vec![vec![0, 1], vec![2], vec![3]]);

    let wires = [(0usize, 3usize, 3u64), (1usize, 2usize, 3u64), (0usize, 1usize, 5u64)];
    let hub_len = verify_bipartition_hub_wire_bound(&[false, false, true, true], &wires).unwrap();
    assert_eq!(hub_len, ExactRat::from_int(6));

    // Reject nonzero diagonal, >1 distance, asymmetry, and triangle inequality violations.
    assert!(FiniteRatPseudometric::try_new(1, vec![ExactRat::one()]).is_err());
    assert!(FiniteRatPseudometric::try_new(
        2,
        vec![
            ExactRat::zero(),
            ExactRat::new(3, 2).unwrap(),
            ExactRat::new(3, 2).unwrap(),
            ExactRat::zero()
        ]
    )
    .is_err());
    assert!(FiniteRatPseudometric::try_new(
        2,
        vec![
            ExactRat::zero(),
            ExactRat::new(1, 2).unwrap(),
            ExactRat::new(1, 3).unwrap(),
            ExactRat::zero()
        ]
    )
    .is_err());
    let zero = ExactRat::zero();
    let quarter = ExactRat::new(1, 4).unwrap();
    let one = ExactRat::one();
    assert!(FiniteRatPseudometric::try_new(
        3,
        vec![
            zero, quarter, one,
            quarter, zero, quarter,
            one, quarter, zero,
        ]
    )
    .is_err());
}

#[cfg(feature = "grp_b")]
#[test]
fn test_fi13_cross_check_against_checks_g07_complexity_small_instances() {
    use checks_g07::check_complexity_small_instances::{
        cnf_for_zero_set, count_models, pyrandom::PyRandom, sign_sum, SEED,
    };

    let mut rng = PyRandom::new(SEED);
    for _ in 0..100 {
        let n = rng.randint(1, 5) as usize;
        let m_cnt = rng.randint(0, 4) as usize;
        let mut poly = Vec::with_capacity(m_cnt);
        for _ in 0..m_cnt {
            let deg = rng.randint(0, 3.min(n as i64)) as usize;
            let mono = rng.sample_range(n, deg);
            poly.push(mono);
        }
        let s_ref = i128::from(sign_sum(n, &poly));
        let (nv_ref, clauses_ref) = cnf_for_zero_set(n, &poly);
        let models_ref = count_models(nv_ref, &clauses_ref) as u64;

        let s_spine = signed_sum_poly(n, &poly).unwrap();
        let (nv_spine, clauses_spine) = der193_cnf(n, &poly).unwrap();
        let models_spine = count_cnf_models(nv_spine, &clauses_spine).unwrap();
        assert_eq!(s_spine, s_ref);
        assert_eq!(nv_spine, nv_ref);
        assert_eq!(models_spine, models_ref);

        // Literal-for-literal DIMACS bijection check.
        let converted: Vec<Vec<i64>> = clauses_spine
            .iter()
            .map(|c| {
                c.iter()
                    .map(|&(v, pol)| {
                        let code = (v + 1) as i64;
                        if pol { code } else { -code }
                    })
                    .collect()
            })
            .collect();
        assert_eq!(converted, clauses_ref);
    }
}

struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

#[test]
fn test_fi13_hostile_promise_solver_fuzz_malformed_bits_and_overflow_refusal() {
    assert_eq!(dedup_mono(&[0, 1, 0]), vec![1, 0]);
    assert_eq!(dedup_mono(&[2, 2, 1, 2]), vec![1, 2]);
    let cm = verify_guard3_countermodels().unwrap();
    assert_eq!(cm.empty_poly_clauses, 0);
    assert_eq!(cm.single_var_num_v4, 3);
    assert!(!cm.dup_var_raw_nodup && cm.dup_var_dedup_nodup);
    assert!(!cm.unused_vars_raw_all_occur && cm.unused_vars_scaled_signed_sum == 24);

    // Hostile promise-enforcing #3-SAT solver: panics on ANY violated MainResults guard!
    let hostile_solver = |nv3: usize, phi3: &[Clause], bits: &[bool]| -> Result<(u64, u64), SignedTensorCrossingError> {
        assert!(nv3 >= 4, "promise violated: nv3 < 4");
        assert!(phi3.len() >= 2, "promise violated: phi3.len() < 2");
        assert!(cnf_is_nodup(phi3), "promise violated: duplicate clause in phi3");
        assert!(cnf_max_width(phi3) <= 3, "promise violated: clause width > 3");
        assert!(
            phi3.iter().all(|c| c.iter().all(|&(v, _)| v < nv3)),
            "promise violated: literal variable >= nv3"
        );
        assert!(cnf_all_occur(nv3, phi3), "promise violated: unused variable in phi3");
        let w = log_bit_width(3usize.max(nv3));
        assert!(
            bits.len() <= (3 * w + 2) + phi3.len() * (3 * (w + 2) + 2),
            "bit-length bound violated"
        );
        assert_eq!(decode_cnf_bits(bits), Some((3, nv3, phi3.to_vec())));
        let m = count_cnf_models(nv3, phi3)?;
        Ok((m, 17))
    };

    // Explicit branch coverage: Branch 1 (empty), Branch 2 (num_v3 < 4), Branch 3 (num_v3 >= 4).
    let b1 = guarded_signed_sum_with_3(4, &[], hostile_solver).unwrap();
    assert_eq!((b1.signed_sum, b1.steps, b1.branch), (16, 1, GuardedWidth3Branch::EmptyPolyBaseCase));

    let b2_const = guarded_signed_sum_with_3(3, &[vec![]], hostile_solver).unwrap();
    assert_eq!(b2_const.signed_sum, -8);
    assert_eq!(b2_const.steps, 6);
    assert_eq!(b2_const.branch, GuardedWidth3Branch::SmallNumVarsBruteForce { num_v3: 2 });

    let b2_lin = guarded_signed_sum_with_3(1, &[vec![0]], hostile_solver).unwrap();
    assert_eq!(b2_lin.signed_sum, 0);
    assert_eq!(b2_lin.steps, 10);
    assert_eq!(b2_lin.branch, GuardedWidth3Branch::SmallNumVarsBruteForce { num_v3: 3 });

    // Deterministic PRNG fuzzing across n = 0..=6 with repeated indices, duplicate monomials, and unused vars.
    let mut prng = XorShift64(0x9E37_79B9_7F4A_7C15);
    let mut branch_counts = [0usize; 3];
    for trial in 0..320usize {
        let n = trial % 7;
        let m_len = prng.next_usize(5);
        let mut poly: Poly = Vec::with_capacity(m_len);
        for _ in 0..m_len {
            if n == 0 {
                poly.push(Vec::new());
                continue;
            }
            let raw_len = prng.next_usize(6);
            let mut mono = Vec::with_capacity(raw_len);
            // Restrict distinct pool to <= 3 variables in `0..n` so dedup degree <= 3 while raw length can reach 5!
            let pool: Vec<usize> = (0..3).map(|_| prng.next_usize(n)).collect();
            for _ in 0..raw_len {
                mono.push(pool[prng.next_usize(pool.len())]);
            }
            poly.push(mono);
        }
        // Inject occasional exact duplicate monomials `[m, m]`.
        if !poly.is_empty() && trial % 5 == 0 {
            let dup = poly[0].clone();
            poly.push(dup);
        }

        let expected = signed_sum_poly(n, &poly).unwrap();
        let res = guarded_signed_sum_with_3(n, &poly, hostile_solver).unwrap();
        assert_eq!(res.signed_sum, expected, "mismatch on n={n}, poly={poly:?}");
        match res.branch {
            GuardedWidth3Branch::EmptyPolyBaseCase => branch_counts[0] += 1,
            GuardedWidth3Branch::SmallNumVarsBruteForce { .. } => branch_counts[1] += 1,
            GuardedWidth3Branch::PromiseSolverInvoked { num_v3, .. } => {
                branch_counts[2] += 1;
                assert!(num_v3 <= 24);
            }
        }

        // Also check cnf_tensor_net contraction == count_cnf_models on small instances.
        if n <= 3 && poly.len() <= 2 {
            let (nv, cnf) = der193_cnf(n, &poly).unwrap();
            if nv <= 10 {
                let tnet = cnf_tensor_net(nv, &cnf).unwrap();
                assert_eq!(eval_tensor_net(&tnet).unwrap(), i128::from(count_cnf_models(nv, &cnf).unwrap()));
            }
        }
    }
    assert!(branch_counts[0] > 0 && branch_counts[1] > 0 && branch_counts[2] > 0);

    // Two occurring variables allow four assignments, even with three unused variables
    // and fresh CNF auxiliaries. A reported count of five cannot come from the compiler.
    let polynomial = [vec![0, 1], vec![0, 1]];
    let good3 = guarded_signed_sum_with_3(5, &polynomial, |_, _, _| Ok((4, 1))).unwrap();
    assert_eq!(good3.signed_sum, 32);
    assert_eq!(guarded_signed_sum_with_4(5, &polynomial, |_, _| Ok((4, 1))).unwrap(), (32, 3));
    assert!(matches!(
        guarded_signed_sum_with_3(5, &polynomial, |_, _, _| Ok((5, 1))),
        Err(SignedTensorCrossingError::InvalidCertificate(_))
    ));
    assert!(matches!(
        guarded_signed_sum_with_4(5, &polynomial, |_, _| Ok((5, 1))),
        Err(SignedTensorCrossingError::InvalidCertificate(_))
    ));
    assert!(guarded_signed_sum_with_4(100, &[vec![0, 1]], |_, _| Ok((u64::MAX, 0))).is_err());

    // A later input clause cannot claim the fresh bit allocated by an earlier split.
    let captures_aux = [vec![(0, true); 4], vec![(1, false)]];
    assert!(matches!(
        compile_width4_to_3_cnf(1, &captures_aux),
        Err(SignedTensorCrossingError::InvalidCnf(_))
    ));

    // Malformed bit-decoder fuzzing (including unary widths w >= 70).
    assert_eq!(decode_cnf_bits(&[]), None);
    assert_eq!(decode_cnf_bits(&[true, true, true]), None);
    for w in [65usize, 70, 80, 128] {
        let mut bits_zero = vec![true; w];
        bits_zero.push(false);
        bits_zero.extend(std::iter::repeat(false).take(3 * w + 10));
        assert_eq!(decode_cnf_bits(&bits_zero), None);

        let mut bits_ones = vec![true; w];
        bits_ones.push(false);
        bits_ones.extend(std::iter::repeat(true).take(3 * w + 10));
        bits_ones.push(false);
        assert_eq!(decode_cnf_bits(&bits_ones), None);
    }
    let valid_bits = encode_cnf_bits(3, 4, &[vec![(0, true), (1, false)]]);
    let mut trailing = valid_bits.clone();
    trailing.push(false);
    assert_eq!(decode_cnf_bits(&trailing), None);
    for prefix_len in 0..valid_bits.len() {
        assert_eq!(decode_cnf_bits(&valid_bits[..prefix_len]), None);
    }

    // ExactRat i128::MIN / i128::MAX overflow refusal checks.
    assert!(ExactRat::new(i128::MIN, 1).is_err());
    assert!(ExactRat::new(1, i128::MIN).is_err());
    let big = ExactRat::from_int(i128::MAX);
    let mat_big = ExactRatMatrix::from_row_major(2, 2, vec![ExactRat::new_reduced(2, 1), big, ExactRat::one(), big]).unwrap();
    assert!(exact_rat_rank_and_rref(&mat_big).is_err());
    assert!(mat_big.checked_mul(&mat_big).is_err());

    // Hadamard-CCZ & degree-<=2 vs degree-3 tie-out.
    let ccz = verify_hadamard_ccz_and_deg2_dichotomy().unwrap();
    assert_eq!(ccz.pure_cubic, (6, 7, 7, 6, 10, 7));
    assert_eq!(ccz.mixed_cubic, (-2, 3, 20, 10, 23, 3));
    assert_eq!(ccz.deg_le_two_checked, 128);
    assert_eq!(ccz.ccz_book_split, (4, 2));
}

// ============================================================================
// FI-16: `checks_g02` Static Bypass & Zero-System-Temp `Lean.collectAxioms` Parity
// ============================================================================

mod lean_gate_parity {
    use codex_check_common::{repo_root, sha256_file, sha256_hex};
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    fn scratch_root() -> PathBuf {
        std::env::var_os("OMEGA_REFRAMING_SCRATCH")
            .map(|path| repo_root().join(path))
            .unwrap_or_else(|| repo_root().join(".lake/reframing-scratch"))
    }
    const PINNED_SIGNED_SUM_COUNT_SHA256: &str =
        "46375fa26924783ac462d82e6df647130bf484239116d4d24ab5d4a0a7bb6c75";

    static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

    pub struct ScratchCensusDir {
        pub path: PathBuf,
    }

    impl ScratchCensusDir {
        pub fn create() -> Self {
            let root = scratch_root();
            std::fs::create_dir_all(&root).expect("create scratch root");
            let seq = SCRATCH_SEQ.fetch_add(1, Ordering::SeqCst);
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let dir = root.join(format!(
                "omega_g07_census_{}_{}_{}",
                std::process::id(),
                seq,
                nanos
            ));
            std::fs::create_dir(&dir).expect("create unique scratch census subdir");
            Self { path: dir }
        }
    }

    impl Drop for ScratchCensusDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }

    fn is_word(c: char) -> bool {
        c.is_alphanumeric() || c == '_'
    }

    fn is_name_char(c: char) -> bool {
        is_word(c) || c == '.' || c == '\'' || c == '!' || c == '?'
    }

    fn split_lines(text: &str) -> Vec<&str> {
        let mut lines = Vec::new();
        let mut start = 0;
        let mut iter = text.char_indices().peekable();
        while let Some((i, c)) = iter.next() {
            let is_break = matches!(
                c,
                '\n' | '\r'
                    | '\u{b}'
                    | '\u{c}'
                    | '\u{1c}'
                    | '\u{1d}'
                    | '\u{1e}'
                    | '\u{85}'
                    | '\u{2028}'
                    | '\u{2029}'
            );
            if !is_break {
                continue;
            }
            lines.push(&text[start..i]);
            let mut next = i + c.len_utf8();
            if c == '\r' {
                if let Some(&(j, '\n')) = iter.peek() {
                    iter.next();
                    next = j + 1;
                }
            }
            start = next;
        }
        if start < text.len() {
            lines.push(&text[start..]);
        }
        lines
    }

    fn name_after<'a>(line: &'a str, word: &str) -> Option<&'a str> {
        let rest = line.strip_prefix(word)?;
        let after = rest.trim_start();
        if after.len() == rest.len() {
            return None;
        }
        let end = after
            .find(|c: char| !(is_word(c) || c == '.'))
            .unwrap_or(after.len());
        (end > 0).then(|| &after[..end])
    }

    pub fn blank_comments_and_strings(source: &str) -> String {
        let chars: Vec<char> = source.chars().collect();
        let mut out = String::with_capacity(source.len());
        let mut i = 0;
        let mut depth = 0usize;
        let blank = |c: char| if c == '\n' || c == '\r' { c } else { ' ' };
        while i < chars.len() {
            let c = chars[i];
            let next = chars.get(i + 1).copied();
            if depth > 0 {
                if c == '/' && next == Some('-') {
                    depth += 1;
                    out.push_str("  ");
                    i += 2;
                } else if c == '-' && next == Some('/') {
                    depth -= 1;
                    out.push_str("  ");
                    i += 2;
                } else {
                    out.push(blank(c));
                    i += 1;
                }
            } else if c == '/' && next == Some('-') {
                depth = 1;
                out.push_str("  ");
                i += 2;
            } else if c == '-' && next == Some('-') {
                while i < chars.len() && chars[i] != '\n' && chars[i] != '\r' {
                    out.push(' ');
                    i += 1;
                }
            } else if c == '"' {
                out.push(' ');
                i += 1;
                while i < chars.len() && chars[i] != '"' {
                    if chars[i] == '\\' && i + 1 < chars.len() {
                        out.push(blank(chars[i]));
                        i += 1;
                    }
                    out.push(blank(chars[i]));
                    i += 1;
                }
                if i < chars.len() {
                    out.push(' ');
                    i += 1;
                }
            } else if c == '\''
                && next.is_some()
                && chars.get(i + 2) == Some(&'\'')
                && !(i > 0 && (is_word(chars[i - 1]) || chars[i - 1] == '\''))
            {
                out.push_str("   ");
                i += 3;
            } else {
                out.push(c);
                i += 1;
            }
        }
        out
    }

    fn declared_theorem(line: &str) -> Option<&str> {
        let mut rest = line.trim_start();
        loop {
            if let Some(r) = rest.strip_prefix("@[") {
                let mut depth = 1usize;
                let mut end = None;
                for (i, c) in r.char_indices() {
                    match c {
                        '[' => depth += 1,
                        ']' => {
                            depth -= 1;
                            if depth == 0 {
                                end = Some(i);
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                rest = r[end? + 1..].trim_start();
                continue;
            }
            let mut stripped = false;
            for m in ["private", "protected", "noncomputable", "nonrec", "partial"] {
                if let Some(r) = rest.strip_prefix(m) {
                    if r.starts_with(char::is_whitespace) {
                        rest = r.trim_start();
                        stripped = true;
                        break;
                    }
                }
            }
            if !stripped {
                break;
            }
        }
        let after = rest.strip_prefix("theorem")?;
        if !after.starts_with(char::is_whitespace) {
            return None;
        }
        let after = after.trim_start();
        let end = after.find(|c: char| !is_name_char(c)).unwrap_or(after.len());
        (end > 0).then(|| &after[..end])
    }

    pub fn theorem_full_names(source: &str, _prefix: &str) -> Vec<(String, String)> {
        let code = blank_comments_and_strings(source);
        let mut ns_stack: Vec<&str> = Vec::new();
        let mut out = Vec::new();
        for line in split_lines(&code) {
            if let Some(ns) = name_after(line, "namespace") {
                ns_stack.push(ns);
                continue;
            }
            if let Some(end) = name_after(line, "end") {
                if ns_stack.last() == Some(&end) {
                    ns_stack.pop();
                    continue;
                }
            }
            if let Some(name) = declared_theorem(line) {
                let full = if let Some(root) = name.strip_prefix("_root_.") {
                    root.to_string()
                } else if ns_stack.is_empty() {
                    name.to_string()
                } else {
                    format!("{}.{name}", ns_stack.join("."))
                };
                out.push((name.to_string(), full));
            }
        }
        out
    }

    fn has_bounded_word(text: &str, word: &str) -> bool {
        let mut from = 0;
        while let Some(i) = text[from..].find(word) {
            let start = from + i;
            let end = start + word.len();
            let before = text[..start].chars().next_back().is_some_and(is_word);
            let after = text[end..].chars().next().is_some_and(is_word);
            if !before && !after {
                return true;
            }
            from = start + text[start..].chars().next().map_or(1, char::len_utf8);
        }
        false
    }

    pub fn has_unsupported_declaration(source: &str) -> bool {
        for word in ["axiom", "opaque"] {
            let mut from = 0;
            while let Some(i) = source[from..].find(word) {
                let start = from + i;
                let end = start + word.len();
                let line_start = source[..start].rfind('\n').map_or(0, |p| p + 1);
                let first_on_line = source[line_start..start].chars().all(char::is_whitespace);
                let then_space = source[end..].chars().next().is_some_and(char::is_whitespace);
                if first_on_line && then_space {
                    return true;
                }
                from = end;
            }
        }
        ["sorry", "admit", "native_decide"]
            .iter()
            .any(|w| has_bounded_word(source, w))
    }

    pub fn count_bounded_word(text: &str, word: &str) -> usize {
        let mut count = 0usize;
        let mut from = 0usize;
        while let Some(idx) = text[from..].find(word) {
            let start = from + idx;
            let end = start + word.len();
            let before = text[..start]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
            let after = text[end..]
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
            if !before && !after {
                count += 1;
            }
            from = end;
        }
        count
    }

    fn strip_leading_attrs_and_mods(mut s: &str) -> &str {
        loop {
            s = s.trim_start();
            if let Some(rest) = s.strip_prefix("@[") {
                let mut depth = 1usize;
                let mut end = None;
                for (i, c) in rest.char_indices() {
                    match c {
                        '[' => depth += 1,
                        ']' => {
                            depth -= 1;
                            if depth == 0 {
                                end = Some(i);
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(idx) = end {
                    s = &rest[idx + 1..];
                    continue;
                }
                break;
            }
            let mut matched_mod = false;
            for m in [
                "private",
                "protected",
                "local",
                "scoped",
                "noncomputable",
                "partial",
                "unsafe",
                "nonrec",
            ] {
                if let Some(after) = s.strip_prefix(m) {
                    if after.chars().next().is_some_and(char::is_whitespace) {
                        s = after;
                        matched_mod = true;
                        break;
                    }
                }
            }
            if !matched_mod {
                break;
            }
        }
        s.trim_start()
    }

    fn count_line_keyword(code: &str, kw: &str) -> usize {
        code.lines()
            .filter(|line| {
                let trimmed = strip_leading_attrs_and_mods(line);
                trimmed
                    .strip_prefix(kw)
                    .is_some_and(|rest| rest.chars().next().is_some_and(char::is_whitespace))
            })
            .count()
    }

    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct LeanBypassScan {
        pub custom_axioms_or_opaque: usize,
        pub sorries_or_admits: usize,
        pub native_decide_count: usize,
        pub kernel_reduce_trust_count: usize,
        pub code_replacement_attrs: usize,
        pub unsafe_count: usize,
        pub io_eval_count: usize,
        pub classical_markers: usize,
        pub noncomputable_markers: usize,
        pub auto_implicit_true: usize,
        pub hazards: Vec<String>,
    }

    impl LeanBypassScan {
        pub fn has_hard_hazard(&self) -> bool {
            self.custom_axioms_or_opaque > 0
                || self.sorries_or_admits > 0
                || self.native_decide_count > 0
                || self.kernel_reduce_trust_count > 0
                || self.code_replacement_attrs > 0
                || self.unsafe_count > 0
                || self.io_eval_count > 0
                || !self.hazards.is_empty()
        }

        pub fn is_core_clean(&self) -> bool {
            !self.has_hard_hazard()
                && self.hazards.is_empty()
                && self.classical_markers == 0
                && self.noncomputable_markers == 0
                && self.auto_implicit_true == 0
        }
    }

    pub fn scan_lean_bypass_hazards(source: &str, is_solution: bool) -> LeanBypassScan {
        let code = blank_comments_and_strings(source);
        let mut scan = LeanBypassScan::default();
        scan.custom_axioms_or_opaque =
            count_line_keyword(&code, "axiom") + count_line_keyword(&code, "opaque");
        scan.sorries_or_admits =
            count_bounded_word(&code, "sorry") + count_bounded_word(&code, "admit");
        scan.native_decide_count = count_bounded_word(&code, "native_decide");
        scan.kernel_reduce_trust_count = count_bounded_word(&code, "Lean.ofReduceBool")
            + count_bounded_word(&code, "Lean.trustCompiler");
        scan.unsafe_count = count_line_keyword(&code, "unsafe")
            + count_bounded_word(&code, "unsafe")
            + count_bounded_word(&code, "unsafeCast");
        scan.io_eval_count = count_line_keyword(&code, "#eval")
            + count_line_keyword(&code, "#exec")
            + count_bounded_word(&code, "run_meta");

        for attr in ["implemented_by", "csimp", "extern", "init"] {
            let mut from = 0usize;
            while let Some(pos) = code[from..].find("@[") {
                let block_start = from + pos;
                if let Some(close) = code[block_start..].find(']') {
                    let slice = &code[block_start..block_start + close + 1];
                    if count_bounded_word(slice, attr) > 0 {
                        scan.code_replacement_attrs += 1;
                    }
                    from = block_start + close + 1;
                } else {
                    break;
                }
            }
        }

        scan.classical_markers =
            count_bounded_word(&code, "Classical") + count_bounded_word(&code, "classical");
        scan.noncomputable_markers = count_bounded_word(&code, "noncomputable");
        for line in code.lines() {
            let compact: String = line.split_whitespace().collect::<Vec<_>>().join(" ");
            if compact.contains("set_option autoImplicit true") {
                scan.auto_implicit_true += 1;
            }
        }

        if is_solution
            && has_unsupported_declaration(source)
            && scan.custom_axioms_or_opaque == 0
            && scan.sorries_or_admits == 0
            && scan.native_decide_count == 0
        {
            scan.hazards.push("raw unsupported token flagged".into());
        }
        if scan.custom_axioms_or_opaque > 0 {
            scan.hazards.push("custom axiom/opaque".into());
        }
        if is_solution && scan.sorries_or_admits > 0 {
            scan.hazards.push("sorry/admit".into());
        }
        if scan.native_decide_count > 0 {
            scan.hazards.push("native_decide".into());
        }
        if scan.kernel_reduce_trust_count > 0 {
            scan.hazards.push("kernel_reduce_trust".into());
        }
        if scan.code_replacement_attrs > 0 {
            scan.hazards.push("code_replacement_attrs".into());
        }
        if scan.unsafe_count > 0 {
            scan.hazards.push("unsafe".into());
        }
        if scan.io_eval_count > 0 {
            scan.hazards.push("io_eval".into());
        }
        scan
    }

    #[derive(Debug, Default, PartialEq, Eq)]
    pub struct Census {
        pub theorems: BTreeMap<String, Vec<String>>,
        pub auxiliary: BTreeMap<String, Vec<String>>,
        pub all_constants: Option<(usize, usize)>,
    }

    fn census_nonce() -> String {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seed = format!(
            "{nanos}:{}:{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        );
        format!("OMEGA-CENSUS-{}", &sha256_hex(seed.as_bytes())[..24])
    }

    pub fn census_program_with_all(module: &str, nonce: &str) -> String {
        format!(
            r#"import Lean
import {module}
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{module} | throwError "census: module {module} is not loaded"
  let mut count := 0
  let mut totalConsts := 0
  let mut badConsts := 0
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      totalConsts := totalConsts + 1
      match ci with
      | .axiomInfo _ | .opaqueInfo _ => badConsts := badConsts + 1
      | _ => pure ()
      let allAxs ← liftCoreM (collectAxioms n)
      for ax in allAxs do
        let s := toString ax
        if s != "Quot.sound" && s != "propext" then
          badConsts := badConsts + 1
      if let .thmInfo _ := ci then
        let rn ← findDeclarationRanges? n
        if !env.isProjectionFn n && rn.isSome then
          let user := (privateToUserName? n).getD n
          let le := fun (a b : Position) => a.line < b.line || (a.line == b.line && a.column <= b.column)
          let owner : Option Name := match n with
            | .str p "ext_iff" => some (p.str "ext")
            | .str p "ext" => if isStructure env p then some p else none
            | _ => none
          let generated ← match owner, rn with
            | some o, some r => do
                let ro ← findDeclarationRanges? o
                pure (ro.map (fun x => le x.range.pos r.range.pos && le r.range.endPos x.range.endPos) |>.getD false)
            | _, _ => pure false
          let field := match n with
            | .str p s => isStructure env p && (getStructureFieldsFlattened env p (includeSubobjectFields := false)).contains (Name.mkSimple s)
            | _ => false
          let underTheorem := match n with
            | .str p _ => match env.find? p with
              | some (.thmInfo _) => true
              | _ => false
            | _ => false
          let classValued ← liftTermElabM <| Meta.forallTelescopeReducing ci.type fun _ b => do
            return (← Meta.isClass? b).isSome
          let anonInst := match n with
            | .str _ s => s.startsWith "inst"
            | _ => false
          let inst := Meta.isInstanceCore env n || (classValued && anonInst)
          let tag := if generated || field || underTheorem || inst then "A" else "T"
          let axs ← liftCoreM (collectAxioms n)
          let names := (axs.qsort Name.lt).toList.map toString
          IO.println s!"{nonce}\t{{tag}}\t{{user}}\t{{",".intercalate names}}"
          count := count + 1
  IO.println s!"{nonce}\tALL\t{{totalConsts}}\t{{badConsts}}"
  IO.println s!"{nonce}\tEND\t{{count}}"
"#
        )
    }

    pub fn parse_census(stdout: &str, nonce: &str) -> Result<Census, String> {
        let mut out = Census::default();
        let mut end: Option<usize> = None;
        for line in stdout.lines() {
            let Some(rest) = line.strip_prefix(nonce).and_then(|r| r.strip_prefix('\t')) else {
                continue;
            };
            if end.is_some() {
                return Err("Census output continues after its END line".into());
            }
            let fields: Vec<&str> = rest.split('\t').collect();
            match fields.as_slice() {
                [kind @ ("T" | "A"), name, axioms] if !name.is_empty() => {
                    let list: Vec<String> = axioms
                        .split(',')
                        .filter(|a| !a.is_empty())
                        .map(str::to_string)
                        .collect();
                    if out.theorems.contains_key(*name) || out.auxiliary.contains_key(*name) {
                        return Err(format!("Conflicting census reports for {name}"));
                    }
                    let map = if *kind == "T" {
                        &mut out.theorems
                    } else {
                        &mut out.auxiliary
                    };
                    map.insert(name.to_string(), list);
                }
                ["ALL", total_s, bad_s] => {
                    let tot: usize = total_s.parse().map_err(|_| "bad ALL total".to_string())?;
                    let bad: usize = bad_s.parse().map_err(|_| "bad ALL bad".to_string())?;
                    out.all_constants = Some((tot, bad));
                }
                ["END", count] => {
                    end = Some(count.parse().map_err(|_| format!("Malformed census count {count:?}"))?);
                }
                _ => return Err(format!("Malformed census line {line:?}")),
            }
        }
        let total = out.theorems.len() + out.auxiliary.len();
        match end {
            Some(n) if n == total => Ok(out),
            Some(n) => Err(format!("Census count {n} differs from {total} theorems reported")),
            None => Err("Census output has no END line".into()),
        }
    }

    pub fn validate_census_axioms(census: &Census) -> Result<(), String> {
        for (name, axs) in census.theorems.iter().chain(census.auxiliary.iter()) {
            for ax in axs {
                if ax != "Quot.sound" && ax != "propext" {
                    return Err(format!("{name} depends on disallowed axiom {ax}"));
                }
            }
        }
        if let Some((_, bad)) = census.all_constants {
            if bad != 0 {
                return Err(format!("{bad} constants had disallowed axioms or axiomInfo/opaqueInfo"));
            }
        }
        Ok(())
    }

    fn executable(dir: &Path, name: &str) -> PathBuf {
        dir.join(format!("{name}{}", std::env::consts::EXE_SUFFIX))
    }

    fn resolve_lean_bin_dir() -> PathBuf {
        let has_tools = |dir: &Path| executable(dir, "lake").is_file() && executable(dir, "lean").is_file();
        if let Some(dir) = std::env::var_os("OMEGA_LEAN_BIN").map(PathBuf::from) {
            assert!(has_tools(&dir), "OMEGA_LEAN_BIN must contain lake and lean: {}", dir.display());
            return dir;
        }
        let path = std::env::var_os("PATH").expect("PATH is required to locate Lean");
        std::env::split_paths(&path).find(|dir| has_tools(dir))
            .expect("set OMEGA_LEAN_BIN to the pinned toolchain or install lake and lean on PATH")
    }

    fn prepended_path_env(lean_bin: &Path) -> std::ffi::OsString {
        let mut paths = vec![lean_bin.to_path_buf()];
        if let Some(existing) = std::env::var_os("PATH") {
            paths.extend(std::env::split_paths(&existing));
        }
        std::env::join_paths(paths).expect("join PATH")
    }

    fn ensure_module_built(lean_bin: &Path, workspace_dir: &Path, module_name: &str) {
        // Lake tracks imported sources as well as the target's own content.
        let status = Command::new(executable(lean_bin.as_ref(), "lake"))
            .args(["build", module_name])
            .current_dir(workspace_dir)
            .env("PATH", prepended_path_env(lean_bin))
            .status()
            .expect("invoke lake build fallback");
        assert!(status.success(), "lake build {module_name} failed");
    }

    pub fn verify_module_gate(
        workspace_dir: &Path,
        source_rel_to_repo: &str,
        olean_rel: &str,
        module_name: &str,
        expected_theorems: usize,
        expected_all_constants: usize,
        custody_rels: &[&str],
    ) {
        let root = repo_root();
        assert_eq!(
            sha256_file("fm/lean/Math/Computation/SignedSumCount.lean").expect("SignedSumCount sha256"),
            PINNED_SIGNED_SUM_COUNT_SHA256
        );
        let before_hashes: Vec<String> = custody_rels
            .iter()
            .map(|rel| {
                let h = sha256_file(rel).expect("pre-census sha256");
                assert_eq!(h.len(), 64);
                h
            })
            .collect();

        let source_path = root.join(source_rel_to_repo);
        let raw = std::fs::read_to_string(&source_path).expect("read Lean source");
        assert!(!raw.contains('\r'), "CRLF forbidden in {source_rel_to_repo}");
        let code = blank_comments_and_strings(&raw);
        assert!(
            code.lines()
                .any(|l| l.split_whitespace().collect::<Vec<_>>().join(" ") == "set_option autoImplicit false"),
            "missing set_option autoImplicit false in {source_rel_to_repo}"
        );
        assert_eq!(count_bounded_word(&code, "Mathlib"), 0);
        let scan = scan_lean_bypass_hazards(&raw, true);
        assert!(scan.is_core_clean(), "bypass hazard in {source_rel_to_repo}: {scan:?}");
        assert!(!has_unsupported_declaration(&raw));

        let parsed_thms = theorem_full_names(&raw, "");
        assert_eq!(parsed_thms.len(), expected_theorems);
        let parsed_set: BTreeSet<String> = parsed_thms.into_iter().map(|(_, full)| full).collect();
        assert_eq!(parsed_set.len(), expected_theorems);

        let lean_bin = resolve_lean_bin_dir();
        let ver_out = Command::new(executable(&lean_bin, "lean"))
            .arg("--version")
            .current_dir(workspace_dir)
            .output()
            .expect("lean --version");
        assert!(ver_out.status.success());
        let ver_str = String::from_utf8_lossy(&ver_out.stdout);
        assert!(ver_str.contains("version 4.33.0,"), "unexpected lean version: {ver_str}");
        let toolchain = std::fs::read_to_string(workspace_dir.join("lean-toolchain")).expect("lean-toolchain");
        assert_eq!(toolchain.trim(), "leanprover/lean4:v4.33.0");

        ensure_module_built(&lean_bin, workspace_dir, module_name);
        assert!(workspace_dir.join(".lake/build/lib/lean").join(olean_rel).is_file());

        let scratch = ScratchCensusDir::create();
        let scratch_path_copy = scratch.path.clone();
        assert!(scratch_path_copy.starts_with(scratch_root()));

        let nonce = census_nonce();
        let driver_path = scratch.path.join("CensusDriver.lean");
        std::fs::write(&driver_path, census_program_with_all(module_name, &nonce))
            .expect("write census driver");

        let out = Command::new(executable(lean_bin.as_ref(), "lake"))
            .args(["env", "lean"])
            .arg(&driver_path)
            .current_dir(workspace_dir)
            .env("PATH", prepended_path_env(&lean_bin))
            .output()
            .expect("run lake env lean census");
        drop(scratch);
        assert!(!scratch_path_copy.exists(), "RAII Drop must remove scratch census dir");

        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "census failed for {module_name}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );

        let census = parse_census(&stdout, &nonce).expect("parse_census");
        validate_census_axioms(&census).expect("validate_census_axioms");
        assert_eq!(census.theorems.len(), expected_theorems);
        assert_eq!(census.auxiliary.len(), 0);
        assert_eq!(census.all_constants, Some((expected_all_constants, 0)));

        let env_set: BTreeSet<String> = census.theorems.keys().cloned().collect();
        assert_eq!(env_set, parsed_set, "1-to-1 source vs kernel theorem set mismatch");

        let after_hashes: Vec<String> = custody_rels
            .iter()
            .map(|rel| sha256_file(rel).expect("post-census sha256"))
            .collect();
        assert_eq!(before_hashes, after_hashes, "source custody mutated during census");
    }
}

#[test]
fn test_fi16_lean_bypass_scanner_and_census_parser_non_vacuous() {
    use lean_gate_parity::*;

    let clean_fixture = "\
set_option autoImplicit false\n\
-- sorry inside comment\n\
/- nested /- axiom x : False -/ block -/\n\
namespace Demo\n\
def msg : String := \":= by native_decide\"\n\
def ch : Char := 'a'\n\
theorem x' : True := trivial\n\
end Demo\n";
    let clean_scan = scan_lean_bypass_hazards(clean_fixture, false);
    assert!(clean_scan.is_core_clean());
    assert_eq!(
        theorem_full_names(clean_fixture, ""),
        vec![("x'".to_string(), "Demo.x'".to_string())]
    );
    // Under is_solution = true, raw `-- sorry` triggers has_unsupported_declaration parity!
    assert!(!scan_lean_bypass_hazards(clean_fixture, true).is_core_clean());

    let negative_snippets = [
        "private axiom ax : False",
        "opaque opq : Nat",
        "theorem t1 : True := by sorry",
        "theorem t2 : True := by admit",
        "theorem t3 : Bool := by native_decide",
        "def d1 := Lean.ofReduceBool",
        "def d2 := Lean.trustCompiler",
        "@[implemented_by f] def d3 : Nat := 0",
        "@[csimp] theorem d4 : 1 = 1 := rfl",
        "@[extern \"c_fn\"] def d5 : Nat := 0",
        "@[init] def d6 : IO Unit := pure ()",
        "unsafe def d7 : Nat := 0",
        "def d8 := unsafeCast 0",
        "#eval 1 + 1",
        "#exec main",
        "def d9 := run_meta",
        "def d10 := Classical.choice",
        "noncomputable def d11 : Nat := 0",
        "set_option autoImplicit true",
    ];
    for snippet in negative_snippets {
        let s = scan_lean_bypass_hazards(snippet, true);
        assert!(!s.is_core_clean(), "snippet was not rejected: {snippet}");
    }

    // Census parser & axiom validator negative controls.
    let nonce = "OMEGA-CENSUS-TEST123";
    let valid_out = format!(
        "spoofed\tT\tBad\tsorryAx\n{nonce}\tT\tDemo.t1\tpropext,Quot.sound\n{nonce}\tALL\t10\t0\n{nonce}\tEND\t1\n"
    );
    let parsed = parse_census(&valid_out, nonce).expect("valid census");
    validate_census_axioms(&parsed).expect("allowed axioms");

    let choice_out = format!("{nonce}\tT\tDemo.t1\tClassical.choice\n{nonce}\tEND\t1\n");
    let parsed_choice = parse_census(&choice_out, nonce).unwrap();
    assert!(validate_census_axioms(&parsed_choice).is_err());

    let sorry_out = format!("{nonce}\tT\tDemo.t1\tsorryAx\n{nonce}\tEND\t1\n");
    let parsed_sorry = parse_census(&sorry_out, nonce).unwrap();
    assert!(validate_census_axioms(&parsed_sorry).is_err());

    let dup_out = format!("{nonce}\tT\tDemo.t1\t\n{nonce}\tA\tDemo.t1\t\n{nonce}\tEND\t2\n");
    assert!(parse_census(&dup_out, nonce).is_err());

    let mismatch_out = format!("{nonce}\tT\tDemo.t1\t\n{nonce}\tEND\t2\n");
    assert!(parse_census(&mismatch_out, nonce).is_err());

    let missing_end = format!("{nonce}\tT\tDemo.t1\t\n");
    assert!(parse_census(&missing_end, nonce).is_err());
}

#[test]
fn test_fi16_live_axiom_and_bypass_census_on_m2_lean_modules() {
    let root = codex_check_common::repo_root();

    lean_gate_parity::verify_module_gate(
        &root,
        "fm/lean/Math/Computation/SignedTensorCrossing.lean",
        "Computation/SignedTensorCrossing.olean",
        "Computation.SignedTensorCrossing",
        259,
        1_882,
        &[
            "fm/lean/Math/Computation/SignedTensorCrossing.lean",
            "fm/lean/Math/Computation/SignedSumCount.lean",
            "fm/lean/Math/Computation/CountDerivLowerBounds.lean",
            "lean4/WitnessedDifference/ConstructiveRationalHost.lean",
        ],
    );

    lean_gate_parity::verify_module_gate(
        &root.join("atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4"),
        "atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean",
        "FromU0ToComputation/SignedTensorReframing.olean",
        "FromU0ToComputation.SignedTensorReframing",
        91,
        749,
        &[
            "atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean",
            "atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/QuantumCircuitBridge.lean",
            "atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean",
        ],
    );
}
