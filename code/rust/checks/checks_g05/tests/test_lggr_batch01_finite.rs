//! Independent checks for batch-01 finite fixtures, including rejected mutations.
use omega_codex_kernels::lggr_recovery::batch01::finite as f;

#[test]
fn shapley_efficiency_symmetry_dummy_and_fixture() {
    for v0 in -2..=2 {
        for v1 in -2..=2 {
            for v2 in -2..=2 {
                for v12 in -2..=2 {
                    let (p1, p2) = f::shapley(v0, v1, v2, v12);
                    assert_eq!(p1 + p2, 2 * (v12 - v0));
                    if v1 == v2 {
                        assert_eq!(p1, p2);
                    }
                    if v1 == v0 && v12 == v2 {
                        assert_eq!(p1, 0);
                    }
                }
            }
        }
    }
    let (p1, p2) = f::shapley(0, -1, -1, -1);
    assert_eq!((p1, p2, p1 + p2), (-1, -1, -2));
    assert_ne!(2 * ((-1i64) + (-1)), -2);
}

#[test]
fn quorum_on_the_boolean_cube() {
    for e1 in [0i64, 1] {
        for e2 in [0, 1] {
            for e3 in [0, 1] {
                let (prod, maj) = f::quorum(e1, e2, e3);
                assert!(prod <= maj);
                let eg = 0;
                assert_eq!((eg - prod) - (eg - maj), maj - prod);
            }
        }
    }
    assert_eq!(0 - f::quorum(1, 1, 0).0, 0);
    assert_eq!(0 - f::quorum(1, 1, 0).1, -1);
    // A non-binary mutation is outside the hypothesis. The product can exceed the majority.
    assert!(f::quorum(2, 2, 2).0 > f::quorum(2, 2, 2).1);
}

#[test]
fn phone_sample_totals_and_a_corrupted_row() {
    assert_eq!(f::phone_totals(), (1, 3, -2));
    let corrupted = [(1i64, 1, 1), (1, 1, 1), (1, 1, 0), (0, 1, 0), (0, 0, 0)];
    let g: i64 = corrupted.iter().map(|t| t.2).sum();
    assert_ne!(g, 1);
}

#[test]
fn stage_formula_and_no_small_global_root() {
    for n in 1..=8 {
        let x = f::x_at(n);
        assert_eq!(3 * x + 1, (-2i64).pow(n));
        if n >= 1 {
            let diff = f::x_at(n) - f::x_at(n - 1);
            assert_eq!(diff % (1i64 << (n - 1)), 0);
        }
    }
    for x in -40i64..=40 {
        let value: i64 = 3 * x + 1;
        assert_ne!(value, 0, "3x+1 = 0 at x={x}");
        let n = value.unsigned_abs().ilog2() + 2;
        assert_ne!(value % (1i64 << n.min(30)), 0);
    }
}

#[test]
fn triangle_repair_and_dfa_concatenation() {
    assert!(f::repair_l1([1, 1, 1], [0, 0, 0]) >= 1);
    assert_eq!(f::repair_l1([1, 1, 1], [0, 1, 2]), 1);
    assert_eq!(f::repair_l1([1, 1, 2], [0, 1, 2]), 0);
    assert_eq!(f::dfa_run(0, &[1, 1]), 2);
    assert_eq!(f::dfa_run(0, &[1]), 1);
    assert_eq!(f::dfa_run(f::dfa_run(0, &[1]), &[1]), f::dfa_run(0, &[1, 1]));
}

#[test]
fn weight_increment_identity_and_zero_increment_mutation() {
    let w = [2i64, 3, 4];
    let dw = [1, 0, 5];
    let r = [-2, 0, 7];
    let old = f::l1_cost(w, r);
    let new = f::l1_cost([w[0] + dw[0], w[1] + dw[1], w[2] + dw[2]], r);
    let expect = dw[0] * f::abs_i64(r[0]) + dw[1] * f::abs_i64(r[1]) + dw[2] * f::abs_i64(r[2]);
    assert_eq!(new - old, expect);
    assert_eq!(f::weighted_increment(w, dw, r), new - old);
    let mutated = [0i64, 0, 0];
    assert_eq!(f::l1_cost([w[0] + mutated[0], w[1] + mutated[1], w[2] + mutated[2]], r) - old, 0);
    assert_ne!(expect, 0);
}
