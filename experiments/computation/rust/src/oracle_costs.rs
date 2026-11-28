// Independent transcription of the 20-state machine. The work tape grows in
// either direction. Input begins one cell to the right of the blank start.
use std::collections::BTreeMap;

#[derive(Debug)]
enum Instruction {
    Move(u8, isize),
    Erase(u8),
    WriteOracle(u8, bool),
    Query,
}

fn instruction(state: u8, cell: Option<bool>) -> Option<Instruction> {
    use Instruction::*;
    Some(match (state, cell) {
        (0, None) => Move(1, 1),
        (1, Some(false)) => Move(2, 1),
        (1, Some(true)) => Move(3, 1),
        (2, Some(false)) | (3, Some(true)) => Move(1, 1),
        (3, Some(false)) => Move(4, 1),
        (4, Some(bit)) => WriteOracle(5, bit),
        (4, None) => Move(6, -1),
        (5, _) => Move(4, 1),
        (6, Some(_)) => Move(6, -1),
        (6, None) => Move(7, 1),
        (7, Some(false)) => Erase(8),
        (7, Some(true)) => Erase(9),
        (8, _) => Move(10, 1),
        (9, _) => Move(12, 1),
        (10, Some(false)) | (12, Some(true)) => Erase(11),
        (11, _) => Move(13, 1),
        (12, Some(false)) => Move(16, 1),
        (13, Some(_)) => Move(13, 1),
        (13, None) => Move(14, -1),
        (14, Some(_)) => Erase(15),
        (15, _) => Move(17, -1),
        (16, None) => Query,
        (17, Some(_)) => Move(17, -1),
        (17, None) => Move(7, 1),
        _ => return None,
    })
}

fn run(input: &[bool], oracle: impl Fn(&[bool]) -> bool) -> (u8, usize, Vec<Vec<bool>>) {
    let mut tape: BTreeMap<isize, bool> = input
        .iter()
        .enumerate()
        .map(|(i, &b)| (i as isize + 1, b))
        .collect();
    let (mut head, mut state) = (0, 0);
    let (mut pending, mut queries) = (Vec::new(), Vec::new());
    for steps in 0..=10 * (input.len() + 1).pow(2) {
        match instruction(state, tape.get(&head).copied()) {
            None => return (state, steps, queries),
            Some(Instruction::Move(next, by)) => {
                head += by;
                state = next;
            }
            Some(Instruction::Erase(next)) => {
                tape.remove(&head);
                state = next;
            }
            Some(Instruction::WriteOracle(next, bit)) => {
                pending.push(bit);
                state = next;
            }
            Some(Instruction::Query) => {
                state = if oracle(&pending) { 18 } else { 19 };
                queries.push(std::mem::take(&mut pending));
            }
        }
    }
    panic!("verifier exceeded the claimed clock");
}

// Determine which word should be queried by decoding the initial input.
fn query_for(input: &[bool]) -> Option<&[bool]> {
    let mut pairs = 0;
    for chunk in input.chunks_exact(2) {
        if chunk[0] == chunk[1] {
            pairs += 1;
        } else {
            let tail = &input[2 * (pairs + 1)..];
            return (chunk == [true, false] && tail.len() == pairs).then_some(tail);
        }
    }
    None
}

#[test]
fn all_inputs_through_twelve_bits() {
    let mut count = 0;
    for width in 0..=12 {
        for mask in 0..1usize << width {
            let input: Vec<_> = (0..width).map(|i| mask & (1 << i) != 0).collect();
            let expected = query_for(&input);
            for polarity in [false, true] {
                let oracle = |w: &[bool]| w.iter().fold(polarity, |acc, &b| acc ^ b);
                let (state, steps, queries) = run(&input, oracle);
                assert_eq!(state == 18, expected.is_some_and(oracle));
                assert_eq!(
                    queries,
                    expected
                        .into_iter()
                        .map(<[bool]>::to_vec)
                        .collect::<Vec<_>>()
                );
                if let Some(word) = expected {
                    let n = word.len();
                    assert_eq!(steps, 3 * n * n + 17 * n + 11);
                }
                count += 1;
            }
        }
    }
    assert_eq!(count, 16_382);
}

#[test]
fn transcript_budget_is_attained() {
    // A positive answer halts the reader early. Exercise all 256 tables.
    for table in 0u16..256 {
        let mut ticks = 0;
        let mut marked = false;
        for word in 0u8..8 {
            let mut buffer = 0;
            for i in (0..3).rev() {
                buffer = 2 * buffer + ((word >> i) & 1);
                ticks += 1;
            }
            ticks += 1;
            if table & (1 << buffer) != 0 {
                marked = true;
                break;
            }
        }
        assert_eq!(marked, table != 0);
        let words_read = if table == 0 {
            8
        } else {
            table.trailing_zeros() + 1
        };
        assert_eq!(ticks, 4 * words_read);
    }
    // Each fixed three-bit query starts with a fresh tape. Test the zero table
    // against every table with a single marked word, for each stopping point.
    for stop in 0usize..=8 {
        let zero = vec![false; stop];
        for marked in 0..8 {
            let observed: Vec<_> = (0..stop).map(|word| word == marked).collect();
            assert_eq!(observed == zero, marked >= stop);
        }
        let mut actions = Vec::new();
        for word in 0usize..stop {
            for i in (0..3).rev() {
                actions.push(Some(word & (1 << i) != 0));
            }
            actions.push(None);
        }
        let (mut address, mut visited) = (Vec::new(), Vec::new());
        for action in &actions {
            if let Some(b) = action {
                address.push(*b);
            } else {
                visited.push(std::mem::take(&mut address));
            }
        }
        assert!(address.is_empty());
        assert_eq!(visited.len(), stop);
        for (number, bits) in visited.iter().enumerate() {
            assert_eq!(bits.len(), 3);
            assert_eq!(bits.iter().fold(0, |x, &b| 2 * x + usize::from(b)), number);
        }
        assert_eq!(actions.len(), 4 * stop);
    }
}

#[test]
fn default_zero_and_strict_entry_limit() {
    assert_eq!(
        None::<i32>.unwrap_or_default(),
        Some(0i32).unwrap_or_default()
    );
    for b in 0..15 {
        let endpoint: i32 = 1 << b;
        for z in -endpoint..=endpoint {
            assert!(z.unsigned_abs() < 1u32 << (b + 1));
            assert_eq!(z.unsigned_abs() < endpoint as u32, z.abs() != endpoint);
        }
    }
}

#[test]
fn priced_triangle_counts_repeated_reads_in_every_signed_table() {
    let mut trace = Vec::new();
    for a in 0..2 {
        for b in 0..2 {
            for c in 0..2 {
                trace.push([2 * a + b, 4 + 2 * a + c, 8 + 2 * b + c]);
            }
        }
    }
    let mut visits = [0; 12];
    for &q in trace.iter().flatten() {
        visits[q] += 1;
    }
    assert_eq!(visits, [2; 12]);
    for price in [1, 3] {
        let charge: usize = trace.iter().map(|reads| 4 + price * reads.len()).sum();
        assert_eq!(charge, 32 + 24 * price);
    }
    for table in 0_u16..4096 {
        let entry = |q: usize| if table & (1 << q) == 0 { 1_i32 } else { -1 };
        let enumerated: i32 = trace
            .iter()
            .map(|qs| qs.iter().map(|&q| entry(q)).product::<i32>())
            .sum();
        let mut grouped = 0;
        for b in 0..2 {
            for c in 0..2 {
                let shared_edge_sum: i32 = (0..2)
                    .map(|a| entry(2 * a + b) * entry(4 + 2 * a + c))
                    .sum();
                grouped += shared_edge_sum * entry(8 + 2 * b + c);
            }
        }
        assert_eq!(enumerated, grouped, "table {table}");
    }
}
