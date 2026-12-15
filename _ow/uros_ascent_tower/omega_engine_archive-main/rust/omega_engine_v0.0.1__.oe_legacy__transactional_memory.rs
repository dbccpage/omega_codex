

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Address(pub usize);

#[derive(Debug, Clone, PartialEq)]
pub struct ReadEntry {
    pub address: Address,
    pub snapshot_value: i64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct WriteEntry {
    pub address: Address,
    pub new_value: i64,
}

#[derive(Debug, Clone)]
pub struct Transaction {
    pub id: usize,
    pub read_set: Vec<ReadEntry>,
    pub write_set: Vec<WriteEntry>,
}

#[derive(Debug, Clone)]
pub struct GlobalMemory {
    pub cells: Vec<(Address, i64)>,
}

#[derive(Debug, Clone)]
pub struct CommitVerdict {
    pub committed: bool,
    pub h1_obstruction: f64,
    pub conflicts: Vec<Address>,
}

pub fn validate_read_set(transaction: &Transaction, global: &GlobalMemory) -> Vec<Address> {
    transaction
        .read_set
        .iter()
        .filter_map(|read| {
            global
                .cells
                .iter()
                .find(|(addr, _)| *addr == read.address)
                .and_then(|(addr, current_val)| {
                    match *current_val == read.snapshot_value {
                        true => None,         // Consistent: no conflict
                        false => Some(*addr), // Conflict: value changed
                    }
                })
        })
        .collect()
}

pub fn try_commit(transaction: &Transaction, global: &GlobalMemory) -> CommitVerdict {
    let conflicts = validate_read_set(transaction, global);

    match conflicts.is_empty() {
        true => CommitVerdict {
            committed: true,
            h1_obstruction: 0.0,
            conflicts: vec![],
        },
        false => CommitVerdict {
            committed: false,
            h1_obstruction: conflicts.len() as f64,
            conflicts,
        },
    }
}

pub fn apply_writes(transaction: &Transaction, global: &GlobalMemory) -> GlobalMemory {
    let cells: Vec<(Address, i64)> = global
        .cells
        .iter()
        .map(|(addr, val)| {
            transaction
                .write_set
                .iter()
                .find(|w| w.address == *addr)
                .map(|w| (*addr, w.new_value))
                .unwrap_or((*addr, *val))
        })
        .collect();
    GlobalMemory { cells }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn initial_memory() -> GlobalMemory {
        GlobalMemory {
            cells: vec![(Address(0), 10), (Address(1), 20), (Address(2), 30)],
        }
    }

    #[test]
    fn test_clean_commit() {
        let tx = Transaction {
            id: 0,
            read_set: vec![ReadEntry {
                address: Address(0),
                snapshot_value: 10,
            }],
            write_set: vec![WriteEntry {
                address: Address(1),
                new_value: 99,
            }],
        };
        let verdict = try_commit(&tx, &initial_memory());
        assert!(verdict.committed, "No conflicts → commit succeeds");
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_conflict_abort() {
        let tx = Transaction {
            id: 0,
            read_set: vec![ReadEntry {
                address: Address(0),
                snapshot_value: 999,
            }], // Stale!
            write_set: vec![WriteEntry {
                address: Address(1),
                new_value: 42,
            }],
        };
        let verdict = try_commit(&tx, &initial_memory());
        assert!(!verdict.committed, "Read-set conflict → abort");
        assert!(
            verdict.h1_obstruction > 0.0,
            "H¹ > 0: sections disagree on overlap"
        );
    }

    #[test]
    fn test_apply_writes() {
        let tx = Transaction {
            id: 0,
            read_set: vec![],
            write_set: vec![WriteEntry {
                address: Address(1),
                new_value: 99,
            }],
        };
        let updated = apply_writes(&tx, &initial_memory());
        let val = updated
            .cells
            .iter()
            .find(|(a, _)| *a == Address(1))
            .map(|(_, v)| *v);
        assert_eq!(val, Some(99), "Write-set applied to global memory");
    }
}
