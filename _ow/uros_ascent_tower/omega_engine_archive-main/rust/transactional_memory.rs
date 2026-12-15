// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__transactional_memory.rs bytes=7472 sha256=0b5681bbd32cc22f7afb33c31a23564a728c6e8b2561ddc4ce59b57aa88a3a59
//! --- yaml
//! title: transactional_memory
//! file_name: transactional_memory.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/transactional_memory.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Section Commit Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 530 — Transactional Memory as Local Section Commit
//!
//! **Theorem:**
//! Software/Hardware Transactional Memory (STM/HTM) is a local section
//! commit protocol. A transaction is a local section; committing is gluing
//! that section into the global memory sheaf. Abort = the section failed
//! to glue (conflict with a concurrent section).
//!
//! **Topological Recast:**
//! - A transaction T reads/writes a set of memory addresses (its read-set
//!   and write-set). This defines a local section $s_T \in \mathcal{F}(U_T)$.
//! - Commit checks that $s_T$ is compatible with the current global section
//!   on the overlap (no other transaction has modified the read-set).
//! - If compatible, $s_T$ is glued into the global section.
//! - If not, the transaction aborts: the sections disagree on the overlap
//!   ($H^1 > 0$), and the local section is discarded.
//!
//! ## Tower Bridges
//! ```text
//! peer → Bounty 525 (CAS: the atomic commit primitive)
//! peer → Bounty 529 (2PC: distributed analog of local commit)
//! peer → Bounty 528 (Linearizability: committed transactions are linearizable)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A memory address.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Address(pub usize);

/// A read-set entry: (address, value-read-at-start).
#[derive(Debug, Clone, PartialEq)]
pub struct ReadEntry {
    pub address: Address,
    pub snapshot_value: i64,
}

/// A write-set entry: (address, new-value).
#[derive(Debug, Clone, PartialEq)]
pub struct WriteEntry {
    pub address: Address,
    pub new_value: i64,
}

/// A transaction: a local section of the memory sheaf.
#[derive(Debug, Clone)]
pub struct Transaction {
    pub id: usize,
    pub read_set: Vec<ReadEntry>,
    pub write_set: Vec<WriteEntry>,
}

/// The global memory state (the current global section).
#[derive(Debug, Clone)]
pub struct GlobalMemory {
    pub cells: Vec<(Address, i64)>,
}

/// The commit verdict.
#[derive(Debug, Clone)]
pub struct CommitVerdict {
    pub committed: bool,
    /// H¹ obstruction: non-zero if the read-set was invalidated.
    pub h1_obstruction: f64,
    /// Addresses that conflicted.
    pub conflicts: Vec<Address>,
}

// ============================================================================
// Transaction Commit: Section Gluing
// ============================================================================

/// Validates a transaction's read-set against the current global memory.
///
/// **Theorem:** A transaction can commit iff its read-set snapshot matches
/// the current global section on the overlap. This is the sheaf condition:
/// the local section must agree with the global section on their intersection.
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

/// Attempts to commit a transaction (glue the local section).
///
/// **Algorithm:**
/// 1. Validate the read-set (check overlap consistency).
/// 2. If valid, apply write-set to global memory (install the section).
/// 3. If invalid, abort (discard the local section).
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

/// Applies a committed transaction's write-set to the global memory.
///
/// Returns a new GlobalMemory (no mutation).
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

// ============================================================================
// Tests
// ============================================================================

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__transactional_memory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__transactional_memory.rs bytes=4315 sha256=ea10921dda68cbf1344195989efd844b9d7a8c9f8fbab4a22090ee297391b6fc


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__transactional_memory.rs
