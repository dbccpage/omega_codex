use inquiry_boundary::memory_updates::{check_memory_contract, minimum_future_memory};
use inquiry_boundary::report_fibers::InvalidTransitionTable;

#[test]
fn identity_and_swap_have_different_optimal_capacity() {
    let reports = [0, 0, 1, 1];
    let identity = [vec![0, 1, 2, 3]];
    let swap = [vec![0, 2, 1, 3]];
    for (world, classes, bits) in [(&identity, 2, 1), (&swap, 4, 2)] {
        let memory = minimum_future_memory(&reports, world).unwrap();
        assert_eq!(memory.decode.len(), classes);
        assert_eq!(memory.fixed_length_bits, bits);
        assert_eq!(
            check_memory_contract(
                &reports,
                &memory.encode,
                &memory.decode,
                world,
                &memory.updates
            ),
            Ok(())
        );
    }
}

#[test]
fn empty_and_singleton_carriers_use_zero_bits() {
    for reports in [&[][..], &[42][..]] {
        let memory = minimum_future_memory(reports, &[]).unwrap();
        assert_eq!(memory.fixed_length_bits, 0);
        assert_eq!(memory.decode, reports);
    }
    assert_eq!(
        minimum_future_memory(&[0], &[vec![1]]),
        Err(InvalidTransitionTable)
    );
}

#[test]
fn capacity_matches_exhaustive_encoders_on_three_states() {
    let maps: Vec<_> = (0..27).map(|n| vec![n % 3, n / 3 % 3, n / 9]).collect();
    for bits in 0..8 {
        let reports: Vec<_> = (0..3).map(|state| (bits >> state) & 1).collect();
        for action in &maps {
            let world = std::slice::from_ref(action);
            let memory = minimum_future_memory(&reports, world).unwrap();
            let minimum = maps
                .iter()
                .filter(|encoder| {
                    (0..3).all(|left| {
                        (0..3).all(|right| {
                            encoder[left] != encoder[right]
                                || (reports[left] == reports[right]
                                    && encoder[action[left]] == encoder[action[right]])
                        })
                    })
                })
                .map(|encoder| {
                    let mut used = [false; 3];
                    for &label in encoder {
                        used[label] = true;
                    }
                    used.into_iter().filter(|&used| used).count()
                })
                .min();
            assert_eq!(minimum, Some(memory.decode.len()));
            assert_eq!(
                check_memory_contract(
                    &reports,
                    &memory.encode,
                    &memory.decode,
                    world,
                    &memory.updates
                ),
                Ok(())
            );
            let bits = memory.fixed_length_bits;
            assert!(1 << bits >= memory.decode.len());
            if bits > 0 {
                assert!(1 << (bits - 1) < memory.decode.len());
            }
        }
    }
}
