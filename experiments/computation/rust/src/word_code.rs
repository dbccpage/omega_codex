fn marked(mask: u32, place: u32, labels: u32) -> u32 {
    (mask >> (place * labels)) & ((1 << labels) - 1)
}

// Literal validity rule: at most one label per place, and any empty place follows a stop.
fn valid(mask: u32, width: u32, alphabet: u32) -> bool {
    let labels = alphabet + 1;
    let mut earlier_stop = false;
    for p in 0..width {
        let row = marked(mask, p, labels);
        if row.count_ones() > 1 || (row == 0 && !earlier_stop) {
            return false;
        }
        earlier_stop |= row & 1 == 1;
    }
    true
}

// Slot zero within each group of bits is the end marker.
fn word_codes(width: u32, alphabet: u32) -> Vec<u32> {
    let labels = alphabet + 1;
    let mut frontier = vec![0];
    let mut codes = Vec::new();
    for p in 0..width {
        let mut next = Vec::new();
        for prefix in frontier {
            codes.push(prefix | (1 << (p*labels)));
            for a in 1..=alphabet {
                next.push(prefix | (1 << (p*labels + a)));
            }
        }
        frontier = next;
    }
    codes
}

#[test]
fn legal_subsets_and_counts_match_the_raw_input_bits() {
    for alphabet in 0_u32..=3 {
        for width in 0_u32..=4 {
            let codes = word_codes(width, alphabet);
            let legal: Vec<_> = (0..1 << (width*(alphabet+1)))
                .filter(|&m| valid(m, width, alphabet)).collect();
            assert_eq!(2*legal.len() as u32, (alphabet+2).pow(width) + alphabet.pow(width));
            assert_eq!(codes.len() as u32, (0..width).map(|n| alphabet.pow(n)).sum());
            for word in codes {
                let below: Vec<_> = legal.iter().copied().filter(|&r| r & word == r).collect();
                assert_eq!(below, [word]);
            }
        }
    }
}

#[test]
fn two_word_values_leave_three_binary_coefficients_free() {
    let legal: Vec<_> = (0..16).filter(|&m| valid(m, 2, 1)).collect();
    assert_eq!(legal.len(), 5);
    let words = word_codes(2, 1);
    assert_eq!(words, [1, 6]);
    let mut fibers = [0; 4];
    for coefficients in 0_u32..1 << legal.len() {
        let mut answers = 0;
        for (place, &w) in words.iter().enumerate() {
            let active = legal.iter().enumerate()
                .filter(|&(i, &r)| coefficients & (1 << i) != 0 && r & w == r).count();
            answers |= (active % 2) << place;
        }
        fibers[answers] += 1;
    }
    assert_eq!(fibers, [8; 4]);
}

#[test]
fn zero_step_witness_and_printed_word_sum_agree_on_the_required_words() {
    // Enumerate the t=0 assignments. The state has one choice; M=3 possible head places.
    let mut coeffs = [0; 16];
    for (input, c) in coeffs.iter_mut().enumerate() {
        let x = input as u32;
        for place in 0..3 {
            let sep = place < 2 && marked(x, place, 2) & 1 != 0;
            if valid(x, 2, 1) && place == 0 && sep {
                *c += 1;
            }
        }
    }
    let nonzero: Vec<_> = (0..16).filter(|&m| coeffs[m] != 0).collect();
    assert_eq!(nonzero, [1, 5, 9]);
    for x in 0..16 {
        let clause: usize = (0..16).filter(|&m| m & x == m).map(|m| coeffs[m]).sum();
        let word_sum = x & 1;
        assert_eq!(clause % 2, word_sum * (1 ^ ((x >> 2) & 1) ^ ((x >> 3) & 1)));
        if x == 1 || x == 6 {
            assert_eq!(clause % 2, word_sum);
        }
        if x == 5 {
            assert_ne!(clause % 2, word_sum);
        }
    }
}
