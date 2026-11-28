use std::collections::{HashMap, VecDeque};

fn words_through(depth: usize) -> Vec<Vec<bool>> {
    (0..=depth)
        .flat_map(|length| {
            (0..1usize << length).map(move |mask| {
                (0..length).map(|i| (mask >> i) & 1 != 0).collect()
            })
        })
        .collect()
}

fn after_pops(stack: &[bool], pops: usize, width: usize) -> Vec<bool> {
    let mut work: VecDeque<_> = stack.iter().copied().collect();
    for _ in 0..pops {
        work.pop_front();
    }
    work.into_iter().take(width).collect()
}

#[test]
fn sharp_prefix_for_every_small_positive_window() {
    let words = words_through(8);
    for pops in 0..=6 {
        for width in 1..=8 - pops {
            let needed = pops + width;
            let mut predictions = HashMap::new();
            let mut short_predictions = HashMap::new();
            let mut short_collision = false;
            for word in &words {
                let report = after_pops(word, pops, width);
                let key = &word[..word.len().min(needed)];
                if let Some(previous) = predictions.insert(key, report.clone()) {
                    assert_eq!(previous, report);
                }
                let shorter = &key[..key.len().min(needed - 1)];
                if let Some(previous) = short_predictions.insert(shorter, report.clone()) {
                    short_collision |= previous != report;
                }
            }
            assert!(short_collision, "missing witness for {pops} pops and width {width}");
        }
    }
}

#[test]
fn reattaching_the_tail_preserves_a_pop() {
    for word in words_through(8) {
        for depth in 1..=10 {
            let (top, tail) = word.split_at(depth.min(word.len()));
            let mut rebuilt = after_pops(top, 1, depth);
            rebuilt.extend_from_slice(tail);
            assert_eq!(rebuilt, after_pops(&word, 1, word.len()));
        }
    }
    let a = [false, false];
    let b = [false, true];
    assert_eq!(a.first(), b.first());
    assert_ne!(after_pops(&a, 1, 1), after_pops(&b, 1, 1));
}

#[test]
fn both_guarded_copy_clauses_are_needed() {
    let mut first_alone = Vec::new();
    let mut second_alone = Vec::new();
    for enabled in [false, true] {
        for old in [false, true] {
            for new in [false, true] {
                let first = !enabled || !new || old;
                let second = !enabled || new || !old;
                let correct = !enabled || new == old;
                assert_eq!(first && second, correct);
                if first && !correct { first_alone.push((enabled, old, new)); }
                if second && !correct { second_alone.push((enabled, old, new)); }
            }
        }
    }
    assert_eq!(first_alone, [(true, true, false)]);
    assert_eq!(second_alone, [(true, false, true)]);
}

#[test]
fn degree_three_conjugation_keeps_the_central_z() {
    // Each integer p represents the phase i^p. X exchanges the two basis states.
    // The diagonal operator iZ then contributes -i on |1> and i on |0>.
    let after_x = [1_u8, 0];
    let phase_with_z = after_x.map(|basis| (3 * if basis == 1 { 3 } else { 1 }) % 4);
    let phase_without_z = [3, 3];
    let phase_of_y = [1, 3];
    assert_eq!(phase_with_z, phase_of_y);
    assert_ne!(phase_without_z, phase_of_y);
}
