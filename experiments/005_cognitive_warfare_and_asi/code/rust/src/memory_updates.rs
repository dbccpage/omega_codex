use std::hash::Hash;

use crate::report_fibers::{future_partition, validate_updates, InvalidTransitionTable};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContractError {
    MalformedTables,
    ReadoutMismatch { state: usize },
    UpdateMismatch { state: usize, action: usize },
}

/// Check decoder correspondence and one-step commutation on complete finite tables.
///
/// Each world action row indexes world states. The matching memory action row
/// indexes memory states. The encoder has one entry per world state and the
/// decoder one entry per memory state. The checker validates both tables in
/// full, including memory states outside the image of the encoder.
pub fn check_memory_contract<R: Eq>(
    reports: &[R],
    encode: &[usize],
    decode: &[R],
    world_updates: &[Vec<usize>],
    memory_updates: &[Vec<usize>],
) -> Result<(), ContractError> {
    let world_count = reports.len();
    let memory_count = decode.len();
    if encode.len() != world_count
        || encode.iter().any(|&state| state >= memory_count)
        || world_updates.len() != memory_updates.len()
        || validate_updates(world_count, world_updates).is_err()
        || validate_updates(memory_count, memory_updates).is_err()
    {
        return Err(ContractError::MalformedTables);
    }

    for (state, &memory) in encode.iter().enumerate() {
        if decode[memory] != reports[state] {
            return Err(ContractError::ReadoutMismatch { state });
        }
        for (action, (world, update)) in world_updates.iter().zip(memory_updates).enumerate() {
            if encode[world[state]] != update[memory] {
                return Err(ContractError::UpdateMismatch { state, action });
            }
        }
    }
    Ok(())
}

/// Exact memory tables indexed by the occupied future-equivalence classes.
#[derive(Debug, Eq, PartialEq)]
pub struct FutureMemory<R> {
    pub encode: Vec<usize>,
    pub decode: Vec<R>,
    pub updates: Vec<Vec<usize>>,
    pub fixed_length_bits: u32,
}

/// Construct a minimum-state exact memory for the declared total action tables.
///
/// Class labels are dense and assigned by first occurrence. A carrier with
/// zero or one occupied class requires zero bits.
pub fn minimum_future_memory<R: Eq + Hash + Clone>(
    reports: &[R],
    world_updates: &[Vec<usize>],
) -> Result<FutureMemory<R>, InvalidTransitionTable> {
    let encode = future_partition(reports, world_updates)?;
    let mut representatives = Vec::new();
    for (state, &class) in encode.iter().enumerate() {
        if class == representatives.len() {
            representatives.push(state);
        }
    }
    let decode = representatives
        .iter()
        .map(|&state| reports[state].clone())
        .collect();
    let updates = world_updates
        .iter()
        .map(|row| {
            representatives
                .iter()
                .map(|&state| encode[row[state]])
                .collect()
        })
        .collect();
    let fixed_length_bits = usize::BITS - representatives.len().saturating_sub(1).leading_zeros();
    Ok(FutureMemory {
        encode,
        decode,
        updates,
        fixed_length_bits,
    })
}
