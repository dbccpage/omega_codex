fn histories(schedule: &[usize], menus: [&[u8]; 2], initial: u8) -> Vec<u8> {
    let mut states = vec![initial];
    for &key in schedule {
        let bit = 1 << key;
        let mut successors = Vec::new();
        for state in states {
            for &value in menus[key] {
                successors.push((state & !bit) | (value << key));
            }
        }
        states = successors;
    }
    states
}

fn predicted_count(
    schedule: &[usize],
    menus: [&[u8]; 2],
    initial: u8,
    mask: u8,
    target: u8,
) -> usize {
    let mut unread = mask;
    let mut count = 1;
    for &key in schedule.iter().rev() {
        let bit = 1 << key;
        if unread & bit == 0 {
            count *= menus[key].len();
        } else {
            let required = (target >> key) & 1;
            count *= menus[key]
                .iter()
                .filter(|&&value| value == required)
                .count();
            unread &= !bit;
        }
    }
    if (initial ^ target) & unread == 0 {
        count
    } else {
        0
    }
}

#[test]
fn last_visible_write_counts_every_history() {
    let options: [&[u8]; 5] = [&[], &[0], &[1], &[0, 1], &[1, 1, 0]];
    let mut comparisons = 0;
    for len in 0..=5 {
        for keys in 0..(1 << len) {
            let schedule: Vec<usize> = (0..len).map(|i| (keys >> i) & 1).collect();
            for left in options {
                for right in options {
                    let menus = [left, right];
                    for initial in 0..4 {
                        let states = histories(&schedule, menus, initial);
                        for mask in 0..4 {
                            for target in 0..4 {
                                let actual = states
                                    .iter()
                                    .filter(|&&s| s & mask == target & mask)
                                    .count();
                                assert_eq!(actual, predicted_count(&schedule, menus, initial, mask, target),
                                    "schedule {schedule:?}, menus {menus:?}, initial {initial}, mask {mask}, target {target}");
                                comparisons += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(comparisons, 100_800);
}

#[test]
fn overwrites_duplicates_and_hidden_writes_have_distinct_effects() {
    let menus: [&[u8]; 2] = [&[0, 1, 1], &[0, 1]];
    assert_eq!(predicted_count(&[0], menus, 0, 1, 1), 2);
    assert_eq!(predicted_count(&[0, 0], menus, 0, 1, 1), 6);
    assert_eq!(predicted_count(&[0, 1, 0], menus, 0, 1, 1), 12);
    assert_eq!(predicted_count(&[0], menus, 0, 3, 3), 0);
    assert_eq!(predicted_count(&[1], [&[0], &[]], 0, 0, 0), 0);
}
