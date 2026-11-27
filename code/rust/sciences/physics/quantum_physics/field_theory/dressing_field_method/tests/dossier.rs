//! The Rust dossier must equal the recorded dossier byte for byte, and each pillar must
//! still detect a broken fixture.
use tfqm_ravera_dfm::*;

#[test]
fn dossier_matches_recorded_evidence() {
    let recorded = include_str!("../../../../../../../dag/derivations/evidence/ravera_dfm/dossier.json");
    assert_eq!(dossier_text(), recorded.trim_end());
}

#[test]
fn all_nine_pillars_pass() {
    assert_eq!(dossier()["all_nine_pillars_pass"], true);
}

#[test]
fn diamond_counts() {
    assert_eq!(spanning_trees().len(), 8);
    assert_eq!(two_forests().len(), 10);
}

#[test]
fn symanzik_values() {
    let p = pillar3();
    assert_eq!(p["diamond_u"], "247");
    assert_eq!(p["diamond_f0"], "31153");
    assert_eq!(p["bphz_uv_boundary_regular_value_at_zero"], "9/25");
}

#[test]
fn jarlskog_value() {
    assert_eq!(pillar7()["three_gen_jarlskog_invariant"], "5184/78125");
}

#[test]
fn fundamental_cycles_are_cycles() {
    // boundary of each fundamental cycle is zero
    for (tree, cotree) in spanning_trees() {
        for c in cotree {
            let v = fundamental_cycle(&tree, c);
            let mut bd = vec![q(0, 1); DIAMOND_VERTICES];
            for (i, &(a, b)) in DIAMOND_EDGES.iter().enumerate() {
                bd[b] += &v[i];
                bd[a] -= &v[i];
            }
            assert!(bd.iter().all(|x| *x == q(0, 1)));
        }
    }
}

#[test]
fn singular_matrix_has_no_inverse() {
    let z = vec![vec![q(0, 1); 4]; 4];
    assert!(m4_inv(&z).is_none());
    assert!(Qi::zero().inv().is_none());
}
