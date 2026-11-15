//! Finite checks of the Engine evidence model, with bounded inputs and opaque identifiers.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Head(u32, u32);

#[derive(Debug, PartialEq, Eq)]
enum Recovery {
    Complete,
    Recoverable,
    Unverifiable,
    Refused,
}

fn recover(pin: Option<Head>, current: Head, predecessor: Option<u32>) -> Recovery {
    let Some(pin) = pin else {
        return Recovery::Unverifiable;
    };
    if pin == current {
        Recovery::Complete
    } else if current.0.checked_sub(1) == Some(pin.0) && pin.0 > 0 && predecessor == Some(pin.1) {
        Recovery::Recoverable
    } else {
        Recovery::Refused
    }
}

#[test]
fn truncated_prefix_never_completes() {
    for pinned_len in 1..=8 {
        for shorter_len in 0..pinned_len {
            assert_eq!(
                recover(Some(Head(pinned_len, 7)), Head(shorter_len, 7), Some(7)),
                Recovery::Refused
            );
        }
    }
}

#[test]
fn recovery_requires_the_exact_one_record_tail() {
    let pin = Some(Head(3, 7));
    let cases = [
        (pin, Head(3, 7), None, Recovery::Complete),
        (pin, Head(3, 8), None, Recovery::Refused),
        (pin, Head(4, 8), Some(7), Recovery::Recoverable),
        (pin, Head(4, 8), Some(6), Recovery::Refused),
        (pin, Head(4, 8), None, Recovery::Refused),
        (pin, Head(5, 8), Some(7), Recovery::Refused),
        (Some(Head(0, 7)), Head(1, 8), Some(7), Recovery::Refused),
        (None, Head(3, 7), None, Recovery::Unverifiable),
    ];
    for (pin, head, predecessor, expected) in cases {
        assert_eq!(recover(pin, head, predecessor), expected);
    }
}

fn reserve(limit: [u32; 3], requests: &[[u32; 3]]) -> Option<[u32; 3]> {
    let mut spend = [0_u32; 3];
    for request in requests {
        for (index, amount) in request.iter().enumerate() {
            spend[index] = spend[index].checked_add(*amount)?;
            if spend[index] > limit[index] {
                return None;
            }
        }
    }
    Some(spend)
}

#[test]
fn every_accepted_reservation_prefix_fits() {
    let requests = [[1, 2, 1], [1, 3, 2], [1, 1, 4]];
    for calls in 0..=4 {
        for tokens in 0..=7 {
            for cost in 0..=8 {
                for (length, total) in [[0, 0, 0], [1, 2, 1], [2, 5, 3], [3, 6, 7]]
                    .into_iter()
                    .enumerate()
                {
                    let limit = [calls, tokens, cost];
                    let expected = (calls >= total[0] && tokens >= total[1] && cost >= total[2])
                        .then_some(total);
                    assert_eq!(reserve(limit, &requests[..length]), expected);
                }
            }
        }
    }
    assert_eq!(
        reserve([4, u32::MAX, 4], &[[1, u32::MAX, 1], [1, 1, 1]]),
        None
    );
}

#[derive(Clone, Copy)]
enum Accounting {
    Pending,
    Released,
    Settled(u32),
}

fn charge(reserved: u32, state: Accounting) -> u32 {
    match state {
        Accounting::Pending => reserved,
        Accounting::Released => 0,
        Accounting::Settled(actual) => actual,
    }
}

#[test]
fn pending_charge_survives_and_non_overrun_settlement_fits() {
    assert_eq!(
        reserve(
            [2, 7, 7],
            &[[1, 3, charge(5, Accounting::Pending)], [1, 1, 3]]
        ),
        None
    );
    assert_eq!(
        reserve(
            [2, 7, 7],
            &[[1, 3, charge(5, Accounting::Released)], [1, 1, 3]]
        ),
        Some([2, 4, 3])
    );
    for reserved in 0..=8 {
        for actual in 0..=reserved {
            for other in 0..=8 {
                assert!(other + charge(reserved, Accounting::Settled(actual)) <= other + reserved);
            }
        }
    }
    assert!(charge(5, Accounting::Settled(6)) > 5);
}

fn guard(
    subject: u32,
    hit: u32,
    danger: u32,
    admitted: bool,
    suspended: bool,
    healthy: bool,
) -> bool {
    admitted && !suspended && healthy && hit == subject && danger == subject
}

#[test]
fn only_current_scoped_guard_evidence_activates() {
    for bits in 0_u32..32 {
        let subject = 7;
        assert_eq!(
            guard(
                subject,
                subject + (bits & 1),
                subject + ((bits >> 1) & 1),
                bits & 4 == 0,
                bits & 8 != 0,
                bits & 16 == 0,
            ),
            bits == 0
        );
    }
}

fn execute_once(acknowledged: &[(u32, u32)], key: u32, execute: impl FnOnce() -> u32) -> u32 {
    match acknowledged.iter().find(|(candidate, _)| *candidate == key) {
        Some((_, answer)) => *answer,
        None => execute(),
    }
}

#[test]
fn acknowledged_replay_selects_stored_answer() {
    for key in 0..=8 {
        let mut rows = vec![(key, 14)];
        rows.extend((0..=8).filter(|k| *k != key).map(|k| (k, k + 100)));
        assert_eq!(
            execute_once(&rows, key, || panic!("acknowledged request ran twice")),
            14
        );
    }
    assert_eq!(execute_once(&[(8, 14)], 9, || 42), 42);
}

fn parents_match(current: &[(u32, u32)], parents: &[(u32, u32)]) -> bool {
    parents.iter().all(|(id, digest)| {
        current
            .iter()
            .find(|(key, _)| key == id)
            .map(|(_, hash)| hash)
            == Some(digest)
    })
}

#[test]
fn any_missing_or_changed_parent_invalidates_child() {
    let parents = [(1, 25), (2, 30), (3, 31)];
    assert!(parents_match(&parents, &parents));
    for index in 0..parents.len() {
        let mut current = parents.to_vec();
        current[index].1 += 1;
        assert!(!parents_match(&current, &parents));
        current.remove(index);
        assert!(!parents_match(&current, &parents));
    }
    assert!(parents_match(
        &[(1, 25), (2, 30), (3, 31), (4, 0)],
        &parents
    ));
}

fn fresh(issued: u32, expires: u32, now: u32) -> bool {
    (issued..expires).contains(&now)
}

#[test]
fn expired_evidence_stays_expired() {
    for issued in 0..=6 {
        for lifetime in 1..=6 {
            let expiry = issued + lifetime;
            assert!(fresh(issued, expiry, expiry - 1));
            for later in expiry..=20 {
                assert!(!fresh(issued, expiry, later));
            }
        }
    }
    assert!(!fresh(4, 8, 3));
    assert!(!fresh(4, 4, 4));
}

#[test]
fn positive_false_count_cannot_fix_fpr_without_true_negatives() {
    for fp in 1..=8_u64 {
        for tn1 in 0..=8_u64 {
            for tn2 in 0..=8_u64 {
                let left = num_rational::Ratio::new(fp, fp + tn1);
                let right = num_rational::Ratio::new(fp, fp + tn2);
                assert_eq!(left == right, tn1 == tn2);
            }
        }
    }
}

#[test]
fn pooling_preserves_a_common_exact_discovery_bound() {
    use num_rational::Ratio;
    for numerator in 0..=5_u64 {
        for denominator in 1..=5_u64 {
            let bound = Ratio::new(numerator, denominator);
            for tp1 in 0..=4 {
                for fp1 in 0..=4 {
                    for tp2 in 0..=4 {
                        for fp2 in 0..=4 {
                            let compare = |tp, fp| fp * denominator <= (tp + fp) * numerator;
                            let exact = |tp, fp| tp + fp == 0 || Ratio::new(fp, tp + fp) <= bound;
                            assert_eq!(compare(tp1, fp1), exact(tp1, fp1));
                            if compare(tp1, fp1) && compare(tp2, fp2) {
                                assert!(exact(tp1 + tp2, fp1 + fp2));
                            }
                        }
                    }
                }
            }
        }
    }
    let top = u128::from(u64::MAX);
    let product = num_bigint::BigUint::from(2 * top) * num_bigint::BigUint::from(top);
    assert!(product.bits() > 128);
}
