// The external code has arbitrary natural numbers. These tests restrict the
// ambient variable count to u128 and never allocate a formula on that domain.
fn regime(level: u128, n: u128, width: u32) -> bool {
    n != 0
        && level.checked_pow(17).is_some_and(|p| p <= n)
        && width.checked_pow(4).is_some_and(|p| p <= n.ilog2())
}

fn actual_width(clauses: &[Vec<usize>]) -> usize {
    clauses.iter().map(Vec::len).max().unwrap_or(0).max(3)
}

#[test]
fn input_header_can_choose_the_wrong_machine() {
    let formula = [vec![0]];
    let n = 1u128 << 81;
    let width = actual_width(&formula) as u32;
    assert_eq!(width, 3);
    for header in [3, 4] {
        assert!(formula.iter().all(|c| c.len() <= header));
        assert!(regime(2, n, width));
        assert_eq!(regime(2, n, header as u32), header == 3);
    }
    assert_eq!(actual_width(&[]), 3);
    assert_eq!(actual_width(&[vec![], vec![0, 1, 2, 3]]), 4);
}

#[test]
fn width_and_level_thresholds_include_equality() {
    let transition = 1u128 << 81;
    assert!(!regime(2, transition - 1, 3));
    assert!(regime(2, transition, 3));
    // Level 32 puts its own threshold at 2^85, beyond the width-three test.
    assert!(!regime(32, (1u128 << 85) - 1, 3));
    assert!(regime(32, 1u128 << 85, 3));
    assert!(!regime(2, u128::MAX, 4));
    assert!(!regime(u128::MAX, u128::MAX, 3));
    assert!(!regime(0, 0, 3));
}

#[test]
fn bit_length_agrees_with_integer_powers() {
    for width in 0u32..=6 {
        for level in [0u128, 1, 2, 3, 32] {
            for p in 0..128 {
                let pivot = 1u128 << p;
                for n in [pivot-1, pivot, pivot+1] {
                    let direct = 2u128.checked_pow(width.pow(4)).is_some_and(|w| w <= n)
                        && level.pow(17) <= n;
                    assert_eq!(regime(level,n,width), direct);
                }
            }
        }
    }
}

#[test]
fn truth_table_does_not_determine_the_branch() {
    let short = [vec![0], vec![0, 1]];
    let long = [vec![0], vec![0, 1, 2, 3]];
    let eval = |formula: &[Vec<usize>], mask: u16| {
        formula.iter().all(|clause| clause.iter().any(|&index| mask & (1 << index) != 0))
    };
    for assignment in 0..16 {
        assert_eq!(eval(&short, assignment), eval(&long, assignment));
    }
    let n = 1u128 << 81;
    let word_length = |formula: &[Vec<usize>]| {
        let k = 4u128;
        let slot_bits = u128::from((2u128 * n).ilog2()) + 1;
        k + n + 2 + (formula.len() as u128) * k * slot_bits
    };
    assert_eq!(word_length(&short), n + 670);
    assert_eq!(word_length(&long), n + 670);
    assert!(regime(2, n, actual_width(&short) as u32));
    assert!(!regime(2, n, actual_width(&long) as u32));
}
