use inquiry_boundary::memory_updates::{check_memory_contract, ContractError};

#[test]
fn reversed_pair_memory_matches_identity_and_swap() {
    let reports = [false, false, true, true];
    let reverse = [0, 2, 1, 3];
    let decode = [false, true, false, true];
    let updates = [vec![0, 1, 2, 3], reverse.to_vec()];
    assert_eq!(
        check_memory_contract(&reports, &reverse, &decode, &updates, &updates),
        Ok(())
    );

    // Retaining only the first bit still decodes the current report.
    // After swap, state 01 requires memory 1 while state 00 requires memory 0.
    assert_eq!(
        check_memory_contract(
            &reports,
            &[0, 0, 1, 1],
            &[false, true],
            &updates,
            &[vec![0, 1], vec![0, 1]]
        ),
        Err(ContractError::UpdateMismatch {
            state: 1,
            action: 1
        })
    );
}

#[test]
fn checks_readouts_and_validates_all_tables() {
    assert_eq!(
        check_memory_contract(&[true], &[0], &[false], &[], &[]),
        Err(ContractError::ReadoutMismatch { state: 0 })
    );
    assert_eq!(
        check_memory_contract(&[false], &[0], &[false, false], &[vec![0]], &[vec![0, 2]]),
        Err(ContractError::MalformedTables)
    );
    assert_eq!(
        check_memory_contract(&[false], &[1], &[false], &[], &[]),
        Err(ContractError::MalformedTables)
    );
    assert_eq!(
        check_memory_contract(&[false], &[0], &[false], &[vec![0]], &[]),
        Err(ContractError::MalformedTables)
    );
    assert_eq!(
        check_memory_contract::<bool>(&[], &[], &[], &[vec![]], &[vec![]]),
        Ok(())
    );
}

#[test]
fn exhaustive_two_state_tables_match_every_observed_prefix() {
    let maps = [[0, 0], [0, 1], [1, 0], [1, 1]];
    let mut cases = 0;
    for encode in maps {
        for report in maps {
            for decode in maps {
                for world in maps {
                    for memory in maps {
                        let accepted = check_memory_contract(
                            &report,
                            &encode,
                            &decode,
                            &[world.to_vec()],
                            &[memory.to_vec()],
                        )
                        .is_ok();
                        let agrees = (0..2).all(|initial| {
                            let mut state = initial;
                            let mut stored = encode[initial];
                            for _ in 0..=4 {
                                if encode[state] != stored || report[state] != decode[stored] {
                                    return false;
                                }
                                state = world[state];
                                stored = memory[stored];
                            }
                            true
                        });
                        assert_eq!(accepted, agrees);
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 1024);
}
