use std::collections::BTreeSet;

fn pack(table: u16, addresses: &[usize]) -> u16 {
    addresses
        .iter()
        .enumerate()
        .fold(0, |word, (j, &addr)| word | (((table >> addr) & 1) << j))
}

#[test]
fn restriction_cost_on_every_binary_operand_relation() {
    // The four addresses are 00, 01, 10 and 11. A mask gives the set an operand map reaches.
    for reached in 0..16u16 {
        let addresses: Vec<_> = (0..4).filter(|i| reached & (1 << i) != 0).collect();
        let mut meanings = BTreeSet::new();
        for table in 0..16u16 {
            let code = pack(table, &addresses);
            meanings.insert(code);
            for (j, &addr) in addresses.iter().enumerate() {
                assert_eq!((code >> j) & 1, (table >> addr) & 1);
            }
        }
        assert_eq!(meanings.len(), 1 << addresses.len());
        for sampled in 0..16u16 {
            let determines = (0..16u16).all(|left| {
                (0..16u16).all(|right| {
                    (left & sampled) != (right & sampled) || (left & reached) == (right & reached)
                })
            });
            assert_eq!(determines, reached & !sampled == 0);
        }
    }
}

#[test]
fn two_diagonal_addresses_exhaust_one_bit_readers() {
    // Each of the four truth assignments to 00 and 11 requires its own reader row.
    // With one code bit, a decoder has four output bits in all (two codes times two addresses).
    let admits = |decoder: u16, table: u16| (0..2).any(|code| (decoder >> (2 * code)) & 3 == table);
    for decoder in 0..16u16 {
        assert!((0..4).any(|table| !admits(decoder, table)));
    }
    // XOR and false coincide on the diagonal, while AND and false differ at 11.
    let diagonal = [0, 3];
    assert_eq!(pack(0b0110, &diagonal), pack(0, &diagonal));
    assert_ne!(pack(0b1000, &diagonal), pack(0, &diagonal));
    assert_eq!(pack(0b1000, &[0]), pack(0, &[0]));
}
