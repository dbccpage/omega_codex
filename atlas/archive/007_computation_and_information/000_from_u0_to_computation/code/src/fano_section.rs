// The six report triples of the punctured Fano plane, indexed by seven labelled bits.
const LINES: [[usize; 3]; 6] = [
    [0, 3, 4], [0, 5, 6], [1, 3, 5],
    [1, 4, 6], [2, 3, 6], [2, 4, 5],
];

fn bit(configuration: usize, vertex: usize) -> usize {
    (configuration >> vertex) & 1
}

fn legal(configuration: usize) -> bool {
    LINES.iter().all(|&[a, b, c]| {
        bit(configuration, a) != bit(configuration, b) || bit(configuration, a) != bit(configuration, c)
    })
}

#[test]
fn signed_counts_and_exact_recovery_at_both_poles() {
    let mut signs = [[0usize; 2]; 2];
    let mut codes = [[0usize; 5]; 2];
    for configuration in (0..128).filter(|&x| legal(x)) {
        let a = bit(configuration, 0);
        assert_eq!(bit(configuration, 1), a);
        assert_eq!(bit(configuration, 2), a);
        let exceptional: Vec<_> = (3..7).filter(|&vertex| bit(configuration, vertex) == a).collect();
        assert!(exceptional.len() <= 1);
        let code = exceptional.first().map_or(0, |&v| v - 2);
        codes[a][code] += 1;
        let neg = (a ^ bit(configuration, 3)) & (a ^ bit(configuration, 4));
        signs[a][neg] += 1;
        for vertex in 3..7 {
            let recovered = if code == vertex - 2 { a } else { 1 - a };
            assert_eq!(recovered, bit(configuration, vertex));
        }
    }
    assert_eq!(signs, [[2, 3]; 2]);
    assert_eq!(codes, [[1; 5]; 2]);
}

#[test]
fn a_section_can_select_either_sign_at_each_pole() {
    for a in [0usize, 1] {
        // First use the canonical completion, then switch only its first hidden port.
        let canonical = if a == 0 { 0b1111000 } else { 0b0000111 };
        let alternative = canonical ^ (1 << 3);
        for (configuration, expected_negative) in [(canonical, 1), (alternative, 0)] {
            assert!(legal(configuration));
            assert_eq!(configuration & 7, 7 * a);
            assert_eq!((a ^ bit(configuration, 3)) & (a ^ bit(configuration, 4)), expected_negative);
        }
    }
}
