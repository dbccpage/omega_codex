//! Milestone 10.3 (DER-13004): closure under shared reports, replayed in exact
//! integers against `fm/lean/Math/Reasoning/ReportClosure.lean`, with the `n - |q(X)|`
//! refinement bound checked exhaustively and its sharpness on indicators.

use omega_codex_kernels::spine::information::report_closure::{
    closure_check, image_size, refine, ClosureRefusal, ReportLengthMismatch, Residue,
};

#[test]
fn lean_fixtures() {
    // combined_reports
    let r1 = [0u32, 0, 1];
    let r2 = [0u32, 1, 1];
    let a = [0i64, 1, 0];
    assert_eq!(
        closure_check(&[&r1], &a),
        Err(ClosureRefusal::Residue(Residue { first: 0, second: 1 }))
    );
    assert_eq!(
        closure_check(&[&r2], &a),
        Err(ClosureRefusal::Residue(Residue { first: 1, second: 2 }))
    );
    assert!(closure_check(&[&r1, &r2], &a).is_ok());
    // copy_protocol: arrangement returns, relative count changes by 1, and each
    // tally is a function of itself. This replay also checks closure through
    // the copy sent across.
    let arrangement = [0u32, 0];
    let (ca, cb) = ([0i64, 2], [0i64, 1]);
    let rel: Vec<i64> = ca.iter().zip(&cb).map(|(x, y)| x - y).collect();
    assert!(matches!(closure_check(&[&arrangement], &rel), Err(ClosureRefusal::Residue(_))));
    let r_b: Vec<u32> = ca.iter().map(|&v| v as u32).collect();
    let r_a: Vec<u32> = cb.iter().map(|&v| v as u32).collect();
    assert!(closure_check(&[&arrangement, &r_b], &ca).is_ok());
    assert!(closure_check(&[&arrangement, &r_a], &cb).is_ok());
    assert!(closure_check(&[&r_a, &r_b], &rel).is_ok());
}

/// Tables that break the common-record-domain term are refused as `Shape`,
/// never panicking on short reports and never truncating long reports.
#[test]
fn unequal_tables_refused() {
    assert_eq!(
        closure_check(&[&[0u32]], &[0, 1]),
        Err(ClosureRefusal::Shape(ReportLengthMismatch { report_index: 0, report: 1, readout: 2 }))
    );
    assert_eq!(
        closure_check(&[&[0u32, 1, 99]], &[0, 1]),
        Err(ClosureRefusal::Shape(ReportLengthMismatch { report_index: 0, report: 3, readout: 2 }))
    );
    assert_eq!(
        closure_check(&[&[0u32]], &[]),
        Err(ClosureRefusal::Shape(ReportLengthMismatch { report_index: 0, report: 1, readout: 0 }))
    );
    assert_eq!(
        refine(&[0u32], &[&[0u32, 1]], &[0, 1]),
        Err(ClosureRefusal::Shape(ReportLengthMismatch { report_index: 0, report: 1, readout: 2 }))
    );
    // Even when `start` alone separates every record, a malformed available table is refused.
    assert_eq!(
        refine(&[0u32, 1], &[&[0u32]], &[10, 20]),
        Err(ClosureRefusal::Shape(ReportLengthMismatch { report_index: 1, report: 1, readout: 2 }))
    );
    assert!(closure_check(&[&[]], &[]).is_ok());
    assert_eq!(refine(&[], &[&[]], &[]), Ok(vec![]));
}

/// Every start report and pair of available reports on up to 3 records with
/// values in 0..3, every readout in 0..2: refine succeeds exactly when closure
/// holds for the whole family, and adds at most n - |q(X)| reports.
#[test]
fn exhaustive_refinement_bound() {
    let mut cases = 0u64;
    for n in 1..=3u32 {
        let tables = 3u32.pow(n);
        let col = |c: u32| -> Vec<u32> { (0..n).map(|i| c / 3u32.pow(i) % 3).collect() };
        for q in 0..tables {
            let qv = col(q);
            for s1 in 0..tables {
                for s2 in 0..tables {
                    let (v1, v2) = (col(s1), col(s2));
                    for ac in 0..2u32.pow(n) {
                        let a: Vec<i64> = (0..n).map(|i| (ac >> i & 1) as i64).collect();
                        let whole = closure_check(&[&qv, &v1, &v2], &a).is_ok();
                        match refine(&qv, &[&v1, &v2], &a) {
                            Ok(added) => {
                                assert!(whole);
                                assert!(added.len() <= n as usize - image_size(&qv));
                            }
                            Err(ClosureRefusal::Residue(_)) => assert!(!whole),
                            Err(ClosureRefusal::Shape(m)) => panic!("unexpected shape refusal: {m:?}"),
                        }
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 27 * 2 + 729 * 4 + 19683 * 8);
}

/// indicator_sharp: with indicators r_1..r_{n-1} and readout (0, 1, ..., 1),
/// all n - 1 are needed, and dropping any one leaves the residue (0, j).
#[test]
fn indicator_sharpness() {
    for n in 2..=7usize {
        let ind: Vec<Vec<u32>> = (1..n).map(|j| (0..n).map(|x| (x == j) as u32).collect()).collect();
        let a: Vec<i64> = (0..n).map(|x| (x != 0) as i64).collect();
        let zero = vec![0u32; n];
        let refs: Vec<&[u32]> = ind.iter().map(|v| v.as_slice()).collect();
        assert_eq!(refine(&zero, &refs, &a).unwrap().len(), n - 1);
        for drop in 0..n - 1 {
            let fam: Vec<&[u32]> = refs.iter().enumerate().filter(|(i, _)| *i != drop).map(|(_, v)| *v).collect();
            assert_eq!(
                closure_check(&fam, &a),
                Err(ClosureRefusal::Residue(Residue { first: 0, second: drop + 1 }))
            );
        }
    }
}
