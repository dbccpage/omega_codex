use inquiry_boundary::joint_report_stopping::{
    first_joint_stop, verify_joint_stop, JointObservation, JointStop, ReportOutsideCarrier,
};

fn observation(left: usize, right: usize, refused: bool) -> JointObservation<usize, usize> {
    JointObservation {
        left,
        right,
        refused,
    }
}

#[test]
fn mixed_radix_reports_attain_the_product_ceiling() {
    for width in 1..=6 {
        for height in 1..=6 {
            let left: Vec<_> = (0..width).collect();
            let right: Vec<_> = (0..height).collect();
            let limit = width * height;
            let sequence: Vec<_> = (0..=limit)
                .map(|tick| observation(tick % width, (tick / width) % height, false))
                .collect();
            assert_eq!(
                first_joint_stop(&left, &right, &sequence[..limit]),
                Ok(None)
            );
            let stop = JointStop::Repeat {
                first: 0,
                tick: limit,
            };
            assert_eq!(first_joint_stop(&left, &right, &sequence), Ok(Some(stop)));
            assert!(verify_joint_stop(&left, &right, &sequence, stop));
        }
    }
}

#[test]
fn earliest_event_matches_a_quadratic_scan() {
    let carrier = [0, 1];
    for pairs in 0..4_usize.pow(5) {
        for refusals in 0..32 {
            let sequence: Vec<_> = (0..5)
                .map(|tick| {
                    let pair = (pairs >> (2 * tick)) & 3;
                    observation(pair >> 1, pair & 1, (refusals & (1 << tick)) != 0)
                })
                .collect();
            let expected = sequence
                .iter()
                .enumerate()
                .find_map(|(tick, entry)| {
                    if entry.refused {
                        Some(JointStop::Refusal { tick })
                    } else {
                        sequence[..tick]
                            .iter()
                            .position(|earlier| {
                                (earlier.left, earlier.right) == (entry.left, entry.right)
                            })
                            .map(|first| JointStop::Repeat { first, tick })
                    }
                })
                .unwrap();
            assert_eq!(
                first_joint_stop(&carrier, &carrier, &sequence),
                Ok(Some(expected))
            );
            assert!(verify_joint_stop(&carrier, &carrier, &sequence, expected));
        }
    }
}

#[test]
fn replay_rejects_forged_late_and_out_of_carrier_stops() {
    let carrier = [0, 1];
    let sequence = [
        observation(0, 0, false),
        observation(0, 0, false),
        observation(0, 0, true),
    ];
    assert!(!verify_joint_stop(
        &carrier,
        &carrier,
        &sequence,
        JointStop::Refusal { tick: 2 }
    ));
    assert!(!verify_joint_stop(
        &carrier,
        &carrier,
        &sequence,
        JointStop::Repeat { first: 1, tick: 1 }
    ));
    assert!(!verify_joint_stop(
        &carrier,
        &carrier,
        &sequence,
        JointStop::Refusal { tick: usize::MAX }
    ));
    assert_eq!(first_joint_stop(&carrier, &carrier, &[]), Ok(None));

    let bad = [observation(0, 1, false), observation(2, 0, true)];
    assert_eq!(
        first_joint_stop(&carrier, &carrier, &bad),
        Err(ReportOutsideCarrier { tick: 1 })
    );
    assert!(!verify_joint_stop(
        &carrier,
        &carrier,
        &bad,
        JointStop::Refusal { tick: 1 }
    ));

    let tied = [observation(0, 1, false), observation(0, 1, true)];
    assert_eq!(
        first_joint_stop(&[0, 0], &carrier, &tied),
        Ok(Some(JointStop::Refusal { tick: 1 }))
    );
    assert!(!verify_joint_stop(
        &[0, 0],
        &carrier,
        &tied,
        JointStop::Repeat { first: 0, tick: 1 }
    ));
}
