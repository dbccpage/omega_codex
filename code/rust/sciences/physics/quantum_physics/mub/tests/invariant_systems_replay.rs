use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::fixed_precision::{pslq, BinaryPrecision, RelationSearch};
use engine_number_theory::rational::rq;
use omega_mub::native::exact::d6_exact_sos::is_psd_cyc24;
use omega_mub::native::exact::mub6_cover::cover_pinned_torus;
use omega_mub::native::exact::mub6_indirect_attainment::{
    replay_indirect_wall_attainment, replay_product_ceilings,
};
use omega_mub::native::exact::mub6_wall_attainment::replay_pinned_wall_attainment;

#[test]
fn pinned_attainment_checks_all_probabilities() {
    let receipt = replay_pinned_wall_attainment().unwrap();
    assert_eq!(receipt.overlaps_checked, 18);
    assert_eq!(receipt.democratic_counts, [[2, 2, 2]; 3]);
}

#[test]
fn archived_quadrant_cover_replays_and_respects_budget() {
    let receipt = cover_pinned_torus(Some(0), 60, 5_000_000).unwrap();
    assert!(receipt.coverage.is_complete());
    assert_eq!(receipt.nodes_examined, 177);
    assert_eq!(receipt.coverage.certified, 52);
    assert_eq!(receipt.coverage.off_torus, 37);
    assert_eq!(receipt.coverage.max_depth_used, 10);
    let gap = receipt.coverage.min_gap.unwrap() * rq(5, 6);
    assert!(gap >= rq(5_721_009, 1_000_000_000_000));
    assert!(gap < rq(5_721_010, 1_000_000_000_000));

    let limited = cover_pinned_torus(Some(0), 60, 1).unwrap();
    assert_eq!(limited.nodes_examined, 1);
    assert!(!limited.coverage.is_complete());
    assert!(cover_pinned_torus(Some(1024), 60, 1).is_err());
}

#[test]
fn indirect_attainment_checks_published_profile_and_stationarity() {
    let receipt = replay_indirect_wall_attainment().unwrap();
    assert_eq!(receipt.overlaps_checked, 18);
    assert_eq!(receipt.stationary_coordinates_checked, 6);
    assert_eq!(
        receipt.profile,
        [[2, 2, 1, 1, 0, 0], [2, 2, 1, 1, 0, 0], [0, 0, 0, 0, 2, 4]]
    );
}

#[test]
fn strict_psd_rejects_a_non_hermitian_gram() {
    let nonsymmetric = vec![
        vec![Cyc24::one(), Cyc24::from_int(3)],
        vec![Cyc24::zero(), Cyc24::one()],
    ];
    assert!(!is_psd_cyc24(&nonsymmetric));
    assert!(!is_psd_cyc24(&[vec![Cyc24::one().add(&Cyc24::i())]]));
}

#[test]
fn bounded_pslq_finds_a_known_relation_and_respects_coefficient_limit() {
    let p = BinaryPrecision::new(256);
    let tolerance = p.from_ratio(&rq(1, 1_000_000_000_000_000_000));
    let sqrt2 = p.sqrt(&p.from_integer(2));
    let sqrt8 = p.sqrt(&p.from_integer(8));
    let result = pslq(&p, &[sqrt2.clone(), sqrt8], &tolerance, 20, 1000);
    let RelationSearch::Candidate(relation) = result else {
        panic!("expected the (2, -1) relation, got {result:?}");
    };
    assert_eq!(relation[0], -2i64 * &relation[1]);
    assert_ne!(relation[1], 0.into());
    assert_eq!(
        pslq(&p, &[p.from_integer(1), sqrt2], &tolerance, 20, 1000),
        RelationSearch::CoefficientLimit
    );
}

#[test]
fn conditioned_product_ceiling_checks_all_six_witnesses() {
    let result = replay_product_ceilings().unwrap();
    assert_eq!(result.ceiling, "4/5");
    assert_eq!(result.aligned_rays_checked, 3);
    assert_eq!(result.conditioned_rays_checked, 6);
}
