use std::collections::BTreeSet;

// A function on n Boolean entries is encoded by its entire truth table.
// Bit t is its verdict on table t. This enumerator never uses a coverage bound.
fn reader_functions(n: usize, depth: usize) -> BTreeSet<u16> {
    let tables = 1usize << n;
    let universal = ((1u32 << tables) - 1) as u16;
    let mut previous = BTreeSet::from([0, universal]);
    for _ in 0..depth {
        let mut next = previous.clone();
        for i in 0..n {
            let mut yes = 0;
            for t in 0..tables {
                if t & (1 << i) != 0 {
                    yes |= 1 << t;
                }
            }
            for when_true in &previous {
                for when_false in &previous {
                    next.insert((when_true & yes) | (when_false & !yes));
                }
            }
        }
        previous = next;
    }
    previous
}

#[test]
fn all_small_adaptive_verifiers_give_the_predicted_threshold() {
    for n in 0..=3 {
        let target = (((1u32 << (1usize << n)) - 1) as u16) & !1;
        for q in 0..=3 {
            let sound: Vec<_> = reader_functions(n, q).into_iter().filter(|f| f & 1 == 0).collect();
            let mut families = BTreeSet::from([0]);
            for h in 0..=3 {
                assert_eq!(families.contains(&target), n <= h * q, "N={n}, H={h}, q={q}");
                let mut next = BTreeSet::new();
                for first in &families {
                    for last in &sound {
                        next.insert(first | last);
                    }
                }
                families = next;
            }
        }
    }
}

#[test]
fn truncated_blocks_handle_padding_and_empty_ranges() {
    for n in 0..=9 {
        for h in 0..=5 {
            for q in 0..=5 {
                // The extra bit is outside the task domain. A false positive here
                // would expose an unclipped final block.
                for table in 0..1usize << (n + 1) {
                    let mut accepts = false;
                    for cert in 0..h {
                        let mut queries = 0;
                        for i in cert*q..((cert+1)*q).min(n) {
                            queries += 1;
                            if table & (1 << i) != 0 {
                                accepts = true;
                                break;
                            }
                        }
                        assert!(queries <= q);
                    }
                    let covered_mask = (1 << n.min(h*q)) - 1;
                    assert_eq!(accepts, table & covered_mask != 0);
                    if n <= h*q {
                        assert_eq!(accepts, table & ((1 << n) - 1) != 0);
                    }
                }
            }
        }
    }
}

#[test]
fn framed_variable_length_changes_the_number_of_certificates() {
    let fixed: Vec<Vec<bool>> = vec![vec![false], vec![true]];
    let framed: Vec<Vec<bool>> = vec![vec![], vec![false], vec![true]];
    let can_check_one = |certs: &[Vec<bool>]| {
        (0..8usize).all(|table| {
            let accepts = certs.iter().any(|w| {
                let index = match w.as_slice() {
                    [] => 0,
                    [false] => 1,
                    [true] => 2,
                    _ => unreachable!(),
                };
                table & (1 << index) != 0
            });
            accepts == (table != 0)
        })
    };
    assert!(!can_check_one(&fixed));
    assert!(can_check_one(&framed));
}
