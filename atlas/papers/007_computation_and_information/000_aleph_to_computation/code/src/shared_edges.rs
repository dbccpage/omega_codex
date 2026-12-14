fn entry(table: u8, first: usize, second: usize) -> usize {
    usize::from((table >> (2 * first + second)) & 1)
}

fn by_edges(tables: [u8; 3]) -> usize {
    let mut total = 0;
    for ab in 0..2 {
        for ac in 0..2 {
            for bc in 0..2 {
                total += entry(tables[0], ab, ac) * entry(tables[1], ab, bc) * entry(tables[2], ac, bc);
            }
        }
    }
    total
}

fn by_rows(tables: [u8; 3], require_agreement: bool) -> usize {
    let mut total = 0;
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                if require_agreement && (a / 2 != b / 2 || a % 2 != c / 2 || b % 2 != c % 2) {
                    continue;
                }
                let rows = [a, b, c];
                if rows.iter().zip(tables).all(|(&row, mask)| mask & (1 << row) != 0) {
                    total += 1;
                }
            }
        }
    }
    total
}

#[test]
fn shared_edges_and_compatible_rows_give_the_same_count() {
    for a in 0..16 {
        for b in 0..16 {
            for c in 0..16 {
                let tables = [a, b, c];
                assert_eq!(by_rows(tables, true), by_edges(tables));
            }
        }
    }
    assert_eq!(by_edges([15; 3]), 8);
    assert_eq!(by_rows([15; 3], false), 64);
    // Each local table accepts some row, but the first edge must be both zero and one.
    let conflict = [0b0011, 0b1100, 0b1111];
    assert_eq!(by_edges(conflict), 0);
    assert_eq!(by_rows(conflict, false), 16);
}

#[test]
fn compact_cnf_word_omits_unused_variable() {
    let word = |n: u32| {
        let width = (2 * n).ilog2() + 1;
        let mut bits = vec![true, true, false];
        bits.extend(std::iter::repeat_n(true, width as usize));
        bits.push(false);
        for variable in 0..4 {
            let positive_slot = 2 * variable + 2;
            bits.extend((0..width).map(|j| positive_slot & (1 << j) != 0));
        }
        bits
    };
    let satisfying = |n: u32| (0_u32..(1_u32 << n))
        .filter(|&v| v & 3_u32 != 0 && v & 12_u32 != 0)
        .count();
    assert_eq!(word(4), word(5));
    assert_eq!(word(4).len(), 24);
    assert_eq!((satisfying(4), satisfying(5)), (9, 18));

    let domains = [4, 5, 6, 7];
    let counts = domains.map(satisfying);
    assert!(domains.into_iter().all(|n| word(n) == word(4)));
    assert_ne!(word(8), word(4));
    assert_eq!(counts, [9, 18, 36, 72]);
    for high in 0..2 {
        for low in 0..2 {
            let extra = low + 2 * high;
            assert_eq!(satisfying(4 + extra), 9_usize << extra);
        }
    }
    // Each of the sixteen tag functions identifies two different required answers.
    for tag_table in 0_u8..16 {
        let tag = |i: usize| (tag_table >> i) & 1;
        assert!((0..4).any(|i| (0..i).any(|j| tag(i) == tag(j) && counts[i] != counts[j])));
    }
}
