// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__crdt_semilattice.rs bytes=11643 sha256=44834b94e3fece3dd59e2394d48d9cf669a9e7c4a64e44a1bbf533991cca9dc4
//! --- yaml
//! title: crdt_semilattice
//! file_name: crdt_semilattice.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/crdt_semilattice.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Categorical Lattice Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 526 — CRDTs Derived Categorically
//!
//! **Theorem:**
//! A Conflict-free Replicated Data Type (CRDT) is a presheaf equipped with a
//! join-semilattice structure ensuring automatic section merging without
//! coordination.
//!
//! **Topological Recast:**
//! Define the CRDT presheaf $\mathcal{F}_{CRDT}: \mathbf{Rep}^{op} \to \mathbf{SLat}$
//! where $\mathbf{Rep}$ is the category of replicas and $\mathbf{SLat}$ is
//! the category of join-semilattices.
//!
//! For each replica $r$, $\mathcal{F}(r)$ is the local state (a join-semilattice).
//! When two replicas $r_1, r_2$ merge, the join operation $\sqcup$ is:
//!
//!   $\text{merge}(s_1, s_2) = s_1 \sqcup s_2$
//!
//! **The Key Invariant:** Because $\sqcup$ is:
//! - Commutative: $a \sqcup b = b \sqcup a$
//! - Associative: $(a \sqcup b) \sqcup c = a \sqcup (b \sqcup c)$
//! - Idempotent:  $a \sqcup a = a$
//!
//! The merge is **automatically convergent** regardless of message ordering.
//! This means $H^1 = 0$ categorically: the presheaf is always a sheaf
//! because the semilattice structure guarantees unique gluing.
//!
//! **The Obstruction:**
//! CRDTs sacrifice **strong consistency** for **eventual consistency**.
//! The $H^1$ obstruction of the CAP theorem (Bounty 521) is resolved
//! not by eliminating it, but by weakening the sheaf condition to an
//! "eventual sheaf" — sections glue eventually, not instantaneously.
//!
//! ## Tower Bridges
//! ```text
//! down → L060 (Category Theory: presheaves)
//! down → L020 (Set Theory: lattice structures)
//! peer → Bounty 521 (CAP: CRDTs choose AP)
//! peer → Bounty 535 (Vector Clocks: causal ordering for CRDTs)
//!  up  → Bounty 534 (PoS: weighted lattice merge)
//! ```

// ============================================================================
// Core Types: The Semilattice Presheaf
// ============================================================================

/// A replica identifier in the distributed system.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReplicaId(pub usize);

/// The join-semilattice trait: the categorical structure enabling CRDTs.
///
/// Any type implementing this trait can be merged conflict-free.
/// The three laws (commutativity, associativity, idempotence) ensure
/// convergence regardless of merge order.
pub trait JoinSemilattice: Clone + PartialEq {
    /// The join operation: $a \sqcup b$.
    /// Must be commutative, associative, and idempotent.
    fn join(&self, other: &Self) -> Self;

    /// The bottom element: $\bot$.
    /// $\bot \sqcup a = a$ for all $a$.
    fn bottom() -> Self;
}

// ============================================================================
// Concrete CRDTs: GCounter and LWWRegister
// ============================================================================

/// A G-Counter (Grow-only Counter) CRDT.
///
/// Each replica maintains its own local count. The global count is the
/// sum of all replicas' counts. The join operation takes the pointwise
/// maximum.
///
/// Categorically: $\mathcal{F}(r) = \mathbb{N}^{|R|}$ with pointwise max
/// as the join, forming a complete lattice.
#[derive(Debug, Clone, PartialEq)]
pub struct GCounter {
    pub counts: Vec<u64>,
}

impl GCounter {
    pub fn new(num_replicas: usize) -> Self {
        GCounter {
            counts: vec![0; num_replicas],
        }
    }

    /// Increment the counter at a specific replica.
    /// Returns a new GCounter (no mutation).
    pub fn increment(&self, replica: usize) -> Self {
        let counts: Vec<u64> = self
            .counts
            .iter()
            .enumerate()
            .map(|(i, &c)| match i == replica {
                true => c + 1,
                false => c,
            })
            .collect();
        GCounter { counts }
    }

    /// The global value: sum of all replica counts.
    pub fn value(&self) -> u64 {
        self.counts.iter().sum()
    }
}

impl JoinSemilattice for GCounter {
    /// Pointwise maximum: the join of two G-Counters.
    fn join(&self, other: &Self) -> Self {
        let counts: Vec<u64> = self
            .counts
            .iter()
            .zip(other.counts.iter())
            .map(|(&a, &b)| a.max(b))
            .collect();
        GCounter { counts }
    }

    fn bottom() -> Self {
        GCounter { counts: vec![] }
    }
}

/// A Last-Writer-Wins Register (LWW-Register) CRDT.
///
/// Stores a value with a timestamp. The join selects the value with
/// the highest timestamp. Ties are broken by replica id.
///
/// Categorically: $\mathcal{F}(r) = V \times \mathbb{T}$ with
/// $\max$ on the timestamp component as the join.
#[derive(Debug, Clone, PartialEq)]
pub struct LwwRegister {
    pub value: i64,
    pub timestamp: u64,
    pub replica_id: usize,
}

impl JoinSemilattice for LwwRegister {
    fn join(&self, other: &Self) -> Self {
        match self.timestamp.cmp(&other.timestamp) {
            std::cmp::Ordering::Greater => self.clone(),
            std::cmp::Ordering::Less => other.clone(),
            std::cmp::Ordering::Equal => {
                // Tie-break by replica id (deterministic)
                match self.replica_id > other.replica_id {
                    true => self.clone(),
                    false => other.clone(),
                }
            }
        }
    }

    fn bottom() -> Self {
        LwwRegister {
            value: 0,
            timestamp: 0,
            replica_id: 0,
        }
    }
}

// ============================================================================
// The CRDT Presheaf: Merge and Convergence
// ============================================================================

/// A replica state in the CRDT presheaf.
#[derive(Debug, Clone)]
pub struct ReplicaState<T: JoinSemilattice> {
    pub replica: ReplicaId,
    pub state: T,
}

/// The merge functor: given a collection of replica states, compute
/// the global merged state via iterated join.
///
/// **Theorem:** Because join is commutative, associative, and idempotent,
/// the result is independent of the order of merging.
/// This is the sheaf gluing condition for CRDTs.
pub fn merge_all<T: JoinSemilattice>(replicas: &[ReplicaState<T>]) -> T {
    replicas
        .iter()
        .map(|r| r.state.clone())
        .fold(T::bottom(), |acc, state| acc.join(&state))
}

/// Verifies the three semilattice laws for a given triple of elements.
///
/// Returns (commutative, associative, idempotent).
pub fn verify_semilattice_laws<T: JoinSemilattice>(a: &T, b: &T, c: &T) -> (bool, bool, bool) {
    let commutative = a.join(b) == b.join(a);
    let associative = a.join(b).join(c) == a.join(&b.join(c));
    let idempotent = a.join(a) == *a;
    (commutative, associative, idempotent)
}

/// The H¹ analysis for CRDTs.
///
/// **Theorem:** For a valid CRDT (one satisfying the semilattice laws),
/// H¹ = 0 always. The semilattice structure is the categorical guarantee
/// that all local sections glue to a unique global section (the join of all).
///
/// If the semilattice laws are violated, H¹ > 0 (merge is non-deterministic).
pub fn crdt_h1_obstruction<T: JoinSemilattice>(a: &T, b: &T, c: &T) -> f64 {
    let (comm, assoc, idemp) = verify_semilattice_laws(a, b, c);
    let violations = [comm, assoc, idemp].iter().filter(|&&law| !law).count();
    violations as f64
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gcounter_semilattice_laws() {
        let a = GCounter {
            counts: vec![1, 0, 3],
        };
        let b = GCounter {
            counts: vec![0, 2, 1],
        };
        let c = GCounter {
            counts: vec![2, 1, 0],
        };
        let (comm, assoc, idemp) = verify_semilattice_laws(&a, &b, &c);
        assert!(comm, "GCounter join must be commutative");
        assert!(assoc, "GCounter join must be associative");
        assert!(idemp, "GCounter join must be idempotent");
    }

    #[test]
    fn test_gcounter_merge_convergence() {
        // Two replicas independently increment
        let base = GCounter::new(3);
        let replica_0 = base.increment(0).increment(0); // [2, 0, 0]
        let replica_1 = base.increment(1).increment(1).increment(1); // [0, 3, 0]

        // Merge in either order → same result
        let merge_01 = replica_0.join(&replica_1);
        let merge_10 = replica_1.join(&replica_0);
        assert_eq!(
            merge_01, merge_10,
            "Merge must converge regardless of order"
        );
        assert_eq!(merge_01.value(), 5, "Global count = 2 + 3 = 5");
    }

    #[test]
    fn test_gcounter_h1_zero() {
        let a = GCounter { counts: vec![1, 0] };
        let b = GCounter { counts: vec![0, 2] };
        let c = GCounter { counts: vec![1, 1] };
        let h1 = crdt_h1_obstruction(&a, &b, &c);
        assert_eq!(h1, 0.0, "Valid CRDT: H¹ = 0 (automatic convergence)");
    }

    #[test]
    fn test_lww_register_last_writer_wins() {
        let a = LwwRegister {
            value: 42,
            timestamp: 10,
            replica_id: 0,
        };
        let b = LwwRegister {
            value: 99,
            timestamp: 20,
            replica_id: 1,
        };
        let merged = a.join(&b);
        assert_eq!(merged.value, 99, "Higher timestamp wins");
        assert_eq!(merged.timestamp, 20);
    }

    #[test]
    fn test_lww_register_semilattice_laws() {
        let a = LwwRegister {
            value: 1,
            timestamp: 10,
            replica_id: 0,
        };
        let b = LwwRegister {
            value: 2,
            timestamp: 20,
            replica_id: 1,
        };
        let c = LwwRegister {
            value: 3,
            timestamp: 15,
            replica_id: 2,
        };
        let (comm, assoc, idemp) = verify_semilattice_laws(&a, &b, &c);
        assert!(comm, "LWW join must be commutative");
        assert!(assoc, "LWW join must be associative");
        assert!(idemp, "LWW join must be idempotent");
    }

    #[test]
    fn test_merge_all_replicas() {
        let replicas = vec![
            ReplicaState {
                replica: ReplicaId(0),
                state: GCounter {
                    counts: vec![3, 0, 0],
                },
            },
            ReplicaState {
                replica: ReplicaId(1),
                state: GCounter {
                    counts: vec![0, 5, 0],
                },
            },
            ReplicaState {
                replica: ReplicaId(2),
                state: GCounter {
                    counts: vec![0, 0, 7],
                },
            },
        ];
        let merged = merge_all(&replicas);
        assert_eq!(merged.counts, vec![3, 5, 7], "Merge all: pointwise max");
        assert_eq!(merged.value(), 15, "Global count = 3 + 5 + 7");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__crdt_semilattice.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__crdt_semilattice.rs bytes=6384 sha256=c6038353de13887f29311e7c5863226bfa0657f9b8468f19a6558383dd97916a


#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReplicaId(pub usize);

pub trait JoinSemilattice: Clone + PartialEq {
    fn join(&self, other: &Self) -> Self;

    fn bottom() -> Self;
}

#[derive(Debug, Clone, PartialEq)]
pub struct GCounter {
    pub counts: Vec<u64>,
}

impl GCounter {
    pub fn new(num_replicas: usize) -> Self {
        GCounter {
            counts: vec![0; num_replicas],
        }
    }

    pub fn increment(&self, replica: usize) -> Self {
        let counts: Vec<u64> = self
            .counts
            .iter()
            .enumerate()
            .map(|(i, &c)| match i == replica {
                true => c + 1,
                false => c,
            })
            .collect();
        GCounter { counts }
    }

    pub fn value(&self) -> u64 {
        self.counts.iter().sum()
    }
}

impl JoinSemilattice for GCounter {
    fn join(&self, other: &Self) -> Self {
        let counts: Vec<u64> = self
            .counts
            .iter()
            .zip(other.counts.iter())
            .map(|(&a, &b)| a.max(b))
            .collect();
        GCounter { counts }
    }

    fn bottom() -> Self {
        GCounter { counts: vec![] }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct LwwRegister {
    pub value: i64,
    pub timestamp: u64,
    pub replica_id: usize,
}

impl JoinSemilattice for LwwRegister {
    fn join(&self, other: &Self) -> Self {
        match self.timestamp.cmp(&other.timestamp) {
            std::cmp::Ordering::Greater => self.clone(),
            std::cmp::Ordering::Less => other.clone(),
            std::cmp::Ordering::Equal => {
                match self.replica_id > other.replica_id {
                    true => self.clone(),
                    false => other.clone(),
                }
            }
        }
    }

    fn bottom() -> Self {
        LwwRegister {
            value: 0,
            timestamp: 0,
            replica_id: 0,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ReplicaState<T: JoinSemilattice> {
    pub replica: ReplicaId,
    pub state: T,
}

pub fn merge_all<T: JoinSemilattice>(replicas: &[ReplicaState<T>]) -> T {
    replicas
        .iter()
        .map(|r| r.state.clone())
        .fold(T::bottom(), |acc, state| acc.join(&state))
}

pub fn verify_semilattice_laws<T: JoinSemilattice>(a: &T, b: &T, c: &T) -> (bool, bool, bool) {
    let commutative = a.join(b) == b.join(a);
    let associative = a.join(b).join(c) == a.join(&b.join(c));
    let idempotent = a.join(a) == *a;
    (commutative, associative, idempotent)
}

pub fn crdt_h1_obstruction<T: JoinSemilattice>(a: &T, b: &T, c: &T) -> f64 {
    let (comm, assoc, idemp) = verify_semilattice_laws(a, b, c);
    let violations = [comm, assoc, idemp].iter().filter(|&&law| !law).count();
    violations as f64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gcounter_semilattice_laws() {
        let a = GCounter {
            counts: vec![1, 0, 3],
        };
        let b = GCounter {
            counts: vec![0, 2, 1],
        };
        let c = GCounter {
            counts: vec![2, 1, 0],
        };
        let (comm, assoc, idemp) = verify_semilattice_laws(&a, &b, &c);
        assert!(comm, "GCounter join must be commutative");
        assert!(assoc, "GCounter join must be associative");
        assert!(idemp, "GCounter join must be idempotent");
    }

    #[test]
    fn test_gcounter_merge_convergence() {
        let base = GCounter::new(3);
        let replica_0 = base.increment(0).increment(0); // [2, 0, 0]
        let replica_1 = base.increment(1).increment(1).increment(1); // [0, 3, 0]

        let merge_01 = replica_0.join(&replica_1);
        let merge_10 = replica_1.join(&replica_0);
        assert_eq!(
            merge_01, merge_10,
            "Merge must converge regardless of order"
        );
        assert_eq!(merge_01.value(), 5, "Global count = 2 + 3 = 5");
    }

    #[test]
    fn test_gcounter_h1_zero() {
        let a = GCounter { counts: vec![1, 0] };
        let b = GCounter { counts: vec![0, 2] };
        let c = GCounter { counts: vec![1, 1] };
        let h1 = crdt_h1_obstruction(&a, &b, &c);
        assert_eq!(h1, 0.0, "Valid CRDT: H¹ = 0 (automatic convergence)");
    }

    #[test]
    fn test_lww_register_last_writer_wins() {
        let a = LwwRegister {
            value: 42,
            timestamp: 10,
            replica_id: 0,
        };
        let b = LwwRegister {
            value: 99,
            timestamp: 20,
            replica_id: 1,
        };
        let merged = a.join(&b);
        assert_eq!(merged.value, 99, "Higher timestamp wins");
        assert_eq!(merged.timestamp, 20);
    }

    #[test]
    fn test_lww_register_semilattice_laws() {
        let a = LwwRegister {
            value: 1,
            timestamp: 10,
            replica_id: 0,
        };
        let b = LwwRegister {
            value: 2,
            timestamp: 20,
            replica_id: 1,
        };
        let c = LwwRegister {
            value: 3,
            timestamp: 15,
            replica_id: 2,
        };
        let (comm, assoc, idemp) = verify_semilattice_laws(&a, &b, &c);
        assert!(comm, "LWW join must be commutative");
        assert!(assoc, "LWW join must be associative");
        assert!(idemp, "LWW join must be idempotent");
    }

    #[test]
    fn test_merge_all_replicas() {
        let replicas = vec![
            ReplicaState {
                replica: ReplicaId(0),
                state: GCounter {
                    counts: vec![3, 0, 0],
                },
            },
            ReplicaState {
                replica: ReplicaId(1),
                state: GCounter {
                    counts: vec![0, 5, 0],
                },
            },
            ReplicaState {
                replica: ReplicaId(2),
                state: GCounter {
                    counts: vec![0, 0, 7],
                },
            },
        ];
        let merged = merge_all(&replicas);
        assert_eq!(merged.counts, vec![3, 5, 7], "Merge all: pointwise max");
        assert_eq!(merged.value(), 15, "Global count = 3 + 5 + 7");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__crdt_semilattice.rs
