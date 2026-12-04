#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Record {
    address: usize,
    payload: bool,
}

fn sequential(initial: &[Record], writes: &[Record], reads: &[Record]) -> bool {
    assert_eq!(reads.len(), writes.len());
    let mut heap = initial.to_vec();
    for (load, allocation) in reads.iter().zip(writes) {
        if !heap.contains(load) {
            return false;
        }
        heap.push(*allocation);
    }
    true
}

fn pooled(initial: &[Record], writes: &[Record], reads: &[Record]) -> bool {
    assert_eq!(reads.len(), writes.len());
    reads
        .iter()
        .all(|r| initial.contains(r) || writes.contains(r))
}

fn old_enough(base: usize, initial: &[Record], reads: &[Record]) -> bool {
    reads
        .iter()
        .enumerate()
        .all(|(i, r)| initial.contains(r) || r.address <= base + i)
}

#[test]
fn full_record_membership_and_age_recover_sequential_reads() {
    let mut cases = 0;
    for base in [0, 2] {
        let seeds = [
            Record {
                address: base,
                payload: false,
            },
            Record {
                address: base + 1,
                payload: true,
            },
            Record {
                address: base + 4,
                payload: false,
            },
        ];
        for mask in 0..8 {
            let initial: Vec<_> = seeds
                .iter()
                .enumerate()
                .filter_map(|(i, r)| (mask & (1 << i) != 0).then_some(*r))
                .collect();
            for length in 0..=3 {
                for payloads in 0..(1 << length) {
                    let writes: Vec<_> = (0..length)
                        .map(|i| Record {
                            address: base + i + 1,
                            payload: payloads & (1 << i) != 0,
                        })
                        .collect();
                    // Both payloads at each of five addresses, including an initial record
                    // above the first fresh address and an address missing from some heaps.
                    for mut code in 0..10usize.pow(length as u32) {
                        let mut reads = Vec::with_capacity(length);
                        for _ in 0..length {
                            let digit = code % 10;
                            reads.push(Record {
                                address: base + digit / 2,
                                payload: digit % 2 == 1,
                            });
                            code /= 10;
                        }
                        assert_eq!(
                            sequential(&initial, &writes, &reads),
                            pooled(&initial, &writes, &reads) && old_enough(base, &initial, &reads),
                            "base={base}, initial={initial:?}, writes={writes:?}, reads={reads:?}"
                        );
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 16 * (1 + 20 + 400 + 8000));
}

#[test]
fn each_check_has_a_separate_counterexample() {
    let r = Record {
        address: 1,
        payload: false,
    };
    assert!(pooled(&[], &[r], &[r]));
    assert!(!sequential(&[], &[r], &[r]));
    assert!(!old_enough(0, &[], &[r]));

    let initial = [Record {
        address: 0,
        payload: false,
    }];
    let wrong = [Record {
        address: 0,
        payload: true,
    }];
    assert!(old_enough(0, &initial, &wrong));
    assert!(!pooled(&initial, &[r], &wrong));
    assert!(!sequential(&initial, &[r], &wrong));

    let future = Record {
        address: 2,
        payload: true,
    };
    assert!(pooled(&initial, &[r, future], &[future, initial[0]]));
    assert!(!sequential(&initial, &[r, future], &[future, initial[0]]));

    // Without the fresh-address premise, even the two tests together can accept a self-read.
    let reused = Record {
        address: 0,
        payload: false,
    };
    assert!(pooled(&[], &[reused], &[reused]));
    assert!(old_enough(0, &[], &[reused]));
    assert!(!sequential(&[], &[reused], &[reused]));
}
