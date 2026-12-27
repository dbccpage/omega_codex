use inquiry_boundary::minimum_rsi::{run, step, Instruction::*};

#[test]
fn all_511_cards_and_adopted_trace() {
    let mut checked = 0;
    for length in 0..=8 {
        for mask in 0..(1 << length) {
            let input: Vec<_> = (0..length)
                .map(|i| if mask & (1 << i) != 0 { Tap } else { Delete })
                .collect();
            let mut expected = input.clone();
            if let Some(index) = expected.iter().position(|&i| i == Tap) {
                expected.remove(index);
            }
            for program in [&[Tap, Tap, Delete][..], &[Tap, Delete], &[Delete]] {
                assert_eq!(run(program, &input), (expected.clone(), program.len()));
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 511);
    let mut adopted = vec![Tap, Tap, Delete];
    for (successor, cost) in [
        (vec![Tap, Delete], 3),
        (vec![Delete], 2),
        (vec![Delete], 1),
        (vec![Delete], 1),
    ] {
        let (next, spent) = step(&adopted);
        assert_eq!((next.clone(), spent), (successor, cost));
        adopted = next;
    }
}
