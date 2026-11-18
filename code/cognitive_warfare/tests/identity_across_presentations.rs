//! Rust checks for DER-10604 (test civ slice 2: identity across presentations).
//! Each test names the Lean theorem of
//! `CognitiveWarfare.TestCiv.IdentityAcrossPresentations` it exercises.

use inquiry_boundary::identity_across_presentations::*;

const KEY_DEPART: [u64; 2] = [7, 3];
const KEY_REUNION: [u64; 2] = [3, 7];
const IDENT: [Option<usize>; 2] = [Some(1), Some(0)];
const AGE_DEPART: [i64; 2] = [30, 30];
const AGE_REUNION: [i64; 2] = [32, 70];

fn partners(x: usize, y: usize) -> bool {
    x != y
}

fn terms<'t>(update: &'t dyn Fn(i64, i64, usize) -> bool) -> Terms<'t> {
    Terms {
        key_before: &KEY_DEPART,
        key_after: &KEY_REUNION,
        rel_before: &partners,
        rel_after: &partners,
        feature_before: &AGE_DEPART,
        feature_after: &AGE_REUNION,
        update,
    }
}

/// `false_account_refused`: one common tally of 2 cannot carry forty years.
#[test]
fn false_account_refused() {
    let common = |u: i64, v: i64, _: usize| v == u + 2;
    assert_eq!(check(&IDENT, &terms(&common)), Err(Refusal::UpdateBroken { from: 0 }));
}

/// `honest_account_accepted` and `reunion_terms_hold`.
#[test]
fn honest_account_accepted() {
    let tally = [2i64, 40];
    let per = move |u: i64, v: i64, y: usize| v == u + tally[y];
    assert_eq!(check(&IDENT, &terms(&per)), Ok(()));
}

/// `key_injective_unique` and `mistaken_identity`.
#[test]
fn keys_decide_only_when_injective() {
    assert_eq!(key_candidates(&KEY_DEPART, &KEY_REUNION), vec![vec![1, 0]]);
    let crowd = [3u64, 7, 7];
    assert_eq!(key_candidates(&KEY_DEPART, &crowd), vec![vec![1, 0], vec![2, 0]]);
}

/// Each listed term refuses on its own.
#[test]
fn each_term_refuses() {
    let any = |_: i64, _: i64, _: usize| true;
    let t = terms(&any);
    assert_eq!(check(&[Some(5), None], &t), Err(Refusal::Dangling { from: 0 }));
    assert_eq!(check(&[Some(0), Some(0)], &t), Err(Refusal::NotInjective { first: 0, second: 1 }));
    assert_eq!(check(&[Some(0), None], &t), Err(Refusal::KeyChanged { from: 0 }));
    let never = |_: usize, _: usize| false;
    let t2 = Terms { rel_after: &never, ..terms(&any) };
    assert_eq!(check(&IDENT, &t2), Err(Refusal::RelationChanged { x: 0, y: 1 }));
    assert_eq!(check(&[None, None], &t), Ok(()));
}

/// Exhaustive: every key table on 2 + 3 participants with keys in 0..3; when
/// the later keys are injective there is at most one key candidate
/// (`key_injective_unique`), and every candidate passes the key term.
#[test]
fn exhaustive_key_uniqueness() {
    let mut cases = 0;
    for kb in 0..9u64 {
        for ka in 0..27u64 {
            let before = [kb % 3, kb / 3 % 3];
            let after = [ka % 3, ka / 3 % 3, ka / 9 % 3];
            let injective = after[0] != after[1] && after[1] != after[2] && after[0] != after[2];
            let c = key_candidates(&before, &after);
            if injective {
                assert!(c.len() <= 1);
            }
            for f in &c {
                assert!(f.iter().enumerate().all(|(x, &y)| after[y] == before[x]));
            }
            cases += 1;
        }
    }
    assert_eq!(cases, 243);
}

/// Review regression: tables that do not share the carriers are refused with a
/// typed reason, never a panic.
#[test]
fn shape_mismatch_refused() {
    let any = |_: i64, _: i64, _: usize| true;
    let none = |_: usize, _: usize| false;
    let base = |kb: &'static [u64], ka: &'static [u64], fb: &'static [i64], fa: &'static [i64]| Terms {
        key_before: kb,
        key_after: ka,
        rel_before: &none,
        rel_after: &none,
        feature_before: fb,
        feature_after: fa,
        update: &any,
    };
    // the reviewer's case: target features missing.
    assert_eq!(
        check(&[Some(0)], &base(&[7], &[7], &[30], &[])),
        Err(Refusal::ShapeMismatch { what: "feature_after", expected: 1, found: 0 })
    );
    // mapping shorter than the earlier carrier.
    assert_eq!(
        check(&[], &base(&[7], &[7], &[30], &[30])),
        Err(Refusal::ShapeMismatch { what: "key_before", expected: 0, found: 1 })
    );
    // source keys and source features out of step.
    assert_eq!(
        check(&[Some(0)], &base(&[7, 3], &[7], &[30], &[30])),
        Err(Refusal::ShapeMismatch { what: "key_before", expected: 1, found: 2 })
    );
    assert_eq!(
        check(&[Some(0)], &base(&[7], &[7], &[30, 31], &[30])),
        Err(Refusal::ShapeMismatch { what: "feature_before", expected: 1, found: 2 })
    );
    // the same-domain term matters: None and Some(0) both keep the key.
    assert_eq!(check(&[None], &base(&[7], &[7], &[30], &[30])), Ok(()));
    assert_eq!(check(&[Some(0)], &base(&[7], &[7], &[30], &[30])), Ok(()));
}
