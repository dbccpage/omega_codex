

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
