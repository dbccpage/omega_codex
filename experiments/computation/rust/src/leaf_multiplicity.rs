fn models(mask: u8) -> u32 {
    mask.count_ones()
}

#[test]
fn all_leaf_pairs_on_eight_assignments() {
    for left in 0..=u8::MAX {
        for right in 0..=u8::MAX {
            let union = left | right;
            let overlap = left & right;
            let sum = models(left) + models(right);
            assert_eq!(sum, models(union) + models(overlap));
            assert_eq!(union != 0, left != 0 || right != 0);
            assert_eq!(sum == models(union), overlap == 0);
        }
    }
}

#[test]
fn omitted_side_clause_and_unused_variable() {
    for n in 2..=4 {
        let mut counts = [0; 4];
        for assignment in 0..1 << n {
            let x = assignment & 1 != 0;
            let y = assignment & 2 != 0;
            let parent = x || y;
            let light = x;
            let guarded = !x && y;
            let erased = y;
            assert_eq!(u8::from(light) + u8::from(guarded), u8::from(parent));
            assert_eq!(light || erased, parent);
            for (total, passes) in counts.iter_mut().zip([parent, light, guarded, erased]) {
                *total += u32::from(passes);
            }
        }
        let free = 1 << (n - 2);
        assert_eq!(counts, [3 * free, 2 * free, free, 2 * free]);
    }
}

#[test]
fn missed_and_doubled_assignments_cancel_in_one_total() {
    let parent = 0b11;
    let left = 0b10;
    let right = 0b10;
    assert_eq!(models(left) + models(right), models(parent));
    assert_ne!(left | right, parent);
    assert_ne!(left & right, 0);
}

#[test]
fn width_zero_hides_an_empty_clause() {
    // For zero variables the unary header is a single zero and each slot is one bit.
    // Both CNFs use only empty clauses, so every slot is padding.
    let encode = |width: usize, clauses: usize| vec![false; 1 + width * clauses];
    assert_eq!(encode(0, 0), encode(0, 1));
    assert_ne!(encode(1, 0), encode(1, 1));
    let empty_formula: &[&[bool]] = &[];
    let false_formula: &[&[bool]] = &[&[]];
    let satisfied = |clauses: &[&[bool]]| clauses.iter().all(|clause| clause.iter().any(|&v| v));
    assert!(satisfied(empty_formula));
    assert!(!satisfied(false_formula));
}

#[test]
fn a_mark_budget_needs_to_cover_the_violations_that_survive_later_layers() {
    // Count marked subsets directly, independently of the Lean recurrence.
    let tally = |violations: u32, budget: u32| -> i32 {
        (0..1_u32 << violations)
            .map(u32::count_ones)
            .filter(|&weight| weight <= budget)
            .map(|weight| if weight % 2 == 0 { 1 } else { -1 })
            .sum()
    };
    for limit in 0..=10 {
        for budget in 0..=11 {
            let correct = (0..=limit).all(|v| tally(v, budget) == i32::from(v == 0));
            assert_eq!(correct, limit <= budget);
        }
    }
    // The marked layer contains (x) and (y). A later layer can require x to be true.
    let mut alone = 0;
    let mut with_later = 0;
    for x in [false, true] {
        for y in [false, true] {
            let first = tally(u32::from(!x) + u32::from(!y), 1);
            alone += first;
            with_later += first * tally(u32::from(!x), 1);
        }
    }
    assert_eq!((alone, with_later), (0, 1));
}
