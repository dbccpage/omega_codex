//! Mathematical regressions from the retired Python suite.
//! DAG/Atlas claims: LGGR-C02, C14, C15, C16, C17, C19, C20.
use lggr_derivations::{descent, linear, q, streaming, transport};
use serde_json::json;
fn m(rows: &[&[i64]]) -> linear::Matrix {
    rows.iter()
        .map(|r| r.iter().map(|x| q(*x)).collect())
        .collect()
}
fn triangle() -> linear::Matrix {
    m(&[&[-1, 1, 0], &[0, -1, 1], &[-1, 0, 1]])
}

#[test]
fn retained_descent_typed_equality_and_row_order() {
    let rows = descent::rows_from_json(&json!({"rows":[
        {"state_id":"a","report":true,"query":0},
        {"state_id":"b","report":1,"query":1}]}))
    .unwrap();
    let descent::Descent::Decoder(dec) = descent::analyze(&rows) else {
        panic!()
    };
    assert!(descent::decoder_valid(&rows, &dec));
    let mut reversed = rows.clone();
    reversed.reverse();
    assert_eq!(descent::analyze(&rows), descent::analyze(&reversed));
    assert!(descent::rows_from_json(&json!({"rows":[{"state_id":"a","report":0,"query":0},{"state_id":"a","report":1,"query":1}]})).is_err());
    let mut wrong = dec.clone();
    *wrong.values_mut().next().unwrap() = "wrong".into();
    assert!(!descent::decoder_valid(&rows, &wrong));
}

#[test]
fn retained_l1_certificate_boundaries() {
    let d = triangle();
    let h = vec![q(1); 3];
    let weights = vec![q(1); 3];
    let x = vec![q(0), q(1), q(2)];
    for bad in [vec![q(1); 3], vec![q(2), q(2), q(-2)]] {
        assert_eq!(
            linear::verify_l1(&d, &h, &weights, &x, &bad)
                .unwrap()
                .status,
            linear::L1Status::InvalidCertificate
        );
    }
    let z = vec![q(1), q(1), q(-1)];
    let lower = linear::verify_l1(&d, &h, &weights, &vec![q(0); 3], &z).unwrap();
    assert_eq!(lower.status, linear::L1Status::LowerBoundVerified);
    assert_eq!(lower.lower, Some(q(1)));
    assert_eq!(lower.upper, q(3));
    let negative = linear::verify_l1(
        &d,
        &h,
        &weights,
        &x,
        &z.iter().map(|v| -v).collect::<Vec<_>>(),
    )
    .unwrap();
    assert_eq!(negative.lower, Some(q(-1)));
    assert!(!negative.repair_impossible);
    let thirds = vec![q(1) / q(3); 3];
    let scaled: Vec<_> = z.iter().map(|v| v / q(3)).collect();
    let exact = linear::verify_l1(&d, &h, &thirds, &x, &scaled).unwrap();
    assert_eq!(exact.status, linear::L1Status::OptimalityVerified);
    assert_eq!(exact.upper, q(1) / q(3));
    for w in [0, -1] {
        assert!(linear::verify_l1(&d, &h, &vec![q(w); 3], &x, &z).is_err());
    }
}

#[test]
fn retained_elimination_and_noncomplex_controls() {
    assert_eq!(
        linear::solve_exact(&m(&[&[0, 2], &[1, 1]]), &[q(1), q(1)]).unwrap(),
        Some(vec![q(1) / q(2); 2])
    );
    let d = m(&[&[1, 1], &[2, 2]]);
    let x = linear::solve_exact(&d, &[q(3), q(6)]).unwrap().unwrap();
    assert_eq!(linear::matvec(&d, &x).unwrap(), vec![q(3), q(6)]);
    assert!(linear::solve_exact(&d, &[q(3), q(7)]).unwrap().is_none());
    assert_eq!(
        linear::classify_cochain(&triangle(), &vec![q(1); 3], &m(&[&[1, 1, 1]]))
            .unwrap()
            .0,
        linear::CochainStatus::InvalidComplex
    );
    let one = m(&[&[1]]);
    let zero = m(&[&[0]]);
    assert_eq!(
        transport::verify_transport(&one, &one, &one, &one, Some((&zero, &zero))),
        transport::TransportStatus::RetractionRejected
    );
}

#[test]
fn retained_parallel_edges_and_self_loop_duals() {
    let mut mon = streaming::CochainMonitor::default();
    assert!(mon
        .add_edge("Fork", "Join", q(1) / q(2), q(5) / q(7))
        .is_none());
    let r = mon
        .add_edge("Fork", "Join", q(4) / q(3), q(2) / q(9))
        .unwrap();
    assert_eq!(r.defect, q(5) / q(6));
    assert_eq!(r.l1_distance, q(5) / q(27));
    assert_eq!(mon.dual_value(&r.dual), Some(r.l1_distance));
    let r = mon
        .add_edge("Join", "Join", q(3) / q(5), q(4) / q(13))
        .unwrap();
    assert_eq!(r.l1_distance, q(12) / q(65));
    assert_eq!(mon.dual_value(&r.dual), Some(r.l1_distance));
}
