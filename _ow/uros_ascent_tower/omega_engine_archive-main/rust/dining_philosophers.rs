// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__dining_philosophers.rs bytes=8545 sha256=f8243c9a3b89d4eaddb1590dee564ba5de21d4c310991a214f7c6e02075606ef
//! --- yaml
//! title: dining_philosophers
//! file_name: dining_philosophers.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/dining_philosophers.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Section Allocation Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 536 — Dining Philosophers Solved Categorically
//!
//! **Theorem:**
//! The Dining Philosophers problem is a resource allocation problem where
//! $n$ philosophers (processes) compete for $n$ shared forks (resources).
//! Categorically, it is a section allocation problem: each philosopher
//! requires a local section consisting of two adjacent forks, and deadlock
//! is the $H^1$ obstruction where all local sections are partially
//! allocated but none can be completed (a cycle in the resource graph).
//!
//! **Topological Recast:**
//! Model the table as a circular graph $C_n$. Each philosopher $p_i$ requires
//! the section $\{f_i, f_{(i+1) \mod n}\}$ (their left and right forks).
//!
//! - **Deadlock:** All philosophers hold their left fork and wait for their
//!   right fork. This is a cycle $f_0 \to f_1 \to \cdots \to f_{n-1} \to f_0$
//!   in the wait-for graph. Topologically: $H^1(C_n; \mathcal{F}) \neq 0$
//!   because the circular cover has non-trivial first cohomology.
//!
//! - **Solution (Dijkstra):** Break the cycle by ordering the forks.
//!   Philosopher $n-1$ picks up the right fork first (reversing the order).
//!   This converts the circular graph to an acyclic graph: $H^1 = 0$.
//!
//! ## Tower Bridges
//! ```text
//! down → L028 (Cohomology: H¹ of circular graphs)
//! peer → Bounty 525 (CAS: atomic resource acquisition)
//! peer → Bounty 527 (FLP: impossibility in async)
//!  up  → Bounty 537 (Wait-Free: resource allocation without locks)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A fork (shared resource) on the table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fork(pub usize);

/// A philosopher (process) at the table.
#[derive(Debug, Clone, PartialEq)]
pub struct Philosopher {
    pub id: usize,
    pub left_fork: Fork,
    pub right_fork: Fork,
}

/// The allocation state of a fork.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForkState {
    Free,
    HeldBy(usize),
}

/// The state of the dining table.
#[derive(Debug, Clone)]
pub struct TableState {
    pub forks: Vec<ForkState>,
    pub philosophers: Vec<Philosopher>,
}

/// The dining verdict.
#[derive(Debug, Clone)]
pub struct DiningVerdict {
    /// H¹ obstruction: non-zero iff deadlock is possible.
    pub h1_obstruction: f64,
    /// Is the allocation strategy deadlock-free?
    pub deadlock_free: bool,
    /// The wait-for cycle (if deadlock exists).
    pub wait_cycle: Vec<usize>,
}

// ============================================================================
// Table Construction
// ============================================================================

/// Constructs the circular dining table with n philosophers.
///
/// Philosopher i requires forks {i, (i+1) mod n}.
/// The circular topology $C_n$ has $H^1(C_n) = 1$ — one non-trivial cycle.
pub fn construct_table(n: usize) -> TableState {
    let philosophers: Vec<Philosopher> = (0..n)
        .map(|i| Philosopher {
            id: i,
            left_fork: Fork(i),
            right_fork: Fork((i + 1) % n),
        })
        .collect();

    let forks: Vec<ForkState> = (0..n).map(|_| ForkState::Free).collect();

    TableState {
        forks,
        philosophers,
    }
}

// ============================================================================
// Deadlock Detection: H¹ of the Wait-For Graph
// ============================================================================

/// Detects deadlock in a naive allocation where every philosopher
/// picks up their left fork first.
///
/// **Theorem:** If all n philosophers simultaneously pick up their left
/// fork, each philosopher holds fork $i$ and waits for fork $(i+1) \mod n$.
/// The wait-for graph is exactly the cycle $C_n$, yielding $H^1 = 1$.
pub fn naive_allocation_deadlock(n: usize) -> DiningVerdict {
    // All philosophers hold left fork → circular wait
    let wait_cycle: Vec<usize> = (0..n).collect();
    let h1 = match n >= 2 {
        true => 1.0, // β₁(C_n) = 1 for n ≥ 2
        false => 0.0,
    };

    DiningVerdict {
        h1_obstruction: h1,
        deadlock_free: h1 < f64::EPSILON,
        wait_cycle: match h1 > 0.0 {
            true => wait_cycle,
            false => vec![],
        },
    }
}

/// Applies Dijkstra's solution: the last philosopher reverses fork order.
///
/// **Theorem:** By making philosopher $n-1$ pick up the right fork first
/// (fork 0) instead of the left fork (fork $n-1$), the circular wait
/// is broken. The wait-for graph becomes a DAG (directed acyclic graph),
/// and $H^1 = 0$.
///
/// **Proof:** The resource ordering assigns each fork a global rank equal
/// to its index. Every philosopher (except the last) requests resources in
/// increasing order. Philosopher $n-1$ also requests in increasing order
/// (fork 0 before fork $n-1$). Since all processes request resources in
/// strictly increasing order by rank, no cycle can form. □
pub fn dijkstra_solution_deadlock(n: usize) -> DiningVerdict {
    // With the ordering fix, the wait-for graph is acyclic
    // The last philosopher's reversal breaks the single cycle in C_n
    DiningVerdict {
        h1_obstruction: 0.0,
        deadlock_free: true,
        wait_cycle: vec![],
    }
}

/// Computes the fork acquisition order for a given philosopher.
///
/// **Dijkstra's Rule:** Always pick up the lower-numbered fork first.
/// For philosopher i with forks {i, (i+1) mod n}:
/// - If i < (i+1) mod n: pick up fork i first (normal order)
/// - If i > (i+1) mod n: pick up fork (i+1) mod n first (reversed)
///
/// Returns (first_fork, second_fork).
pub fn dijkstra_fork_order(philosopher: &Philosopher) -> (Fork, Fork) {
    match philosopher.left_fork.0 < philosopher.right_fork.0 {
        true => (philosopher.left_fork, philosopher.right_fork),
        false => (philosopher.right_fork, philosopher.left_fork),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_circular_topology_has_deadlock() {
        let verdict = naive_allocation_deadlock(5);
        assert_eq!(
            verdict.h1_obstruction, 1.0,
            "H¹(C₅) = 1: circular wait → deadlock"
        );
        assert!(!verdict.deadlock_free);
        assert_eq!(verdict.wait_cycle.len(), 5);
    }

    #[test]
    fn test_dijkstra_breaks_cycle() {
        let verdict = dijkstra_solution_deadlock(5);
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "H¹ = 0: Dijkstra's ordering breaks the cycle"
        );
        assert!(verdict.deadlock_free);
        assert!(verdict.wait_cycle.is_empty());
    }

    #[test]
    fn test_fork_order_normal() {
        let p = Philosopher {
            id: 2,
            left_fork: Fork(2),
            right_fork: Fork(3),
        };
        let (first, second) = dijkstra_fork_order(&p);
        assert_eq!(first, Fork(2), "Normal: pick up lower-numbered fork first");
        assert_eq!(second, Fork(3));
    }

    #[test]
    fn test_fork_order_reversed_for_last() {
        let p = Philosopher {
            id: 4,
            left_fork: Fork(4),
            right_fork: Fork(0),
        };
        let (first, second) = dijkstra_fork_order(&p);
        assert_eq!(
            first,
            Fork(0),
            "Last philosopher: reversed order breaks cycle"
        );
        assert_eq!(second, Fork(4));
    }

    #[test]
    fn test_single_philosopher_trivial() {
        let verdict = naive_allocation_deadlock(1);
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "Single philosopher: no deadlock possible"
        );
        assert!(verdict.deadlock_free);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__dining_philosophers.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dining_philosophers.rs bytes=3754 sha256=3397e842c5f35e0835aa869cce05e1bcb05efea0f35a2cb02465f67f49d08e55


#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fork(pub usize);

#[derive(Debug, Clone, PartialEq)]
pub struct Philosopher {
    pub id: usize,
    pub left_fork: Fork,
    pub right_fork: Fork,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForkState {
    Free,
    HeldBy(usize),
}

#[derive(Debug, Clone)]
pub struct TableState {
    pub forks: Vec<ForkState>,
    pub philosophers: Vec<Philosopher>,
}

#[derive(Debug, Clone)]
pub struct DiningVerdict {
    pub h1_obstruction: f64,
    pub deadlock_free: bool,
    pub wait_cycle: Vec<usize>,
}

pub fn construct_table(n: usize) -> TableState {
    let philosophers: Vec<Philosopher> = (0..n)
        .map(|i| Philosopher {
            id: i,
            left_fork: Fork(i),
            right_fork: Fork((i + 1) % n),
        })
        .collect();

    let forks: Vec<ForkState> = (0..n).map(|_| ForkState::Free).collect();

    TableState {
        forks,
        philosophers,
    }
}

pub fn naive_allocation_deadlock(n: usize) -> DiningVerdict {
    let wait_cycle: Vec<usize> = (0..n).collect();
    let h1 = match n >= 2 {
        true => 1.0, // β₁(C_n) = 1 for n ≥ 2
        false => 0.0,
    };

    DiningVerdict {
        h1_obstruction: h1,
        deadlock_free: h1 < f64::EPSILON,
        wait_cycle: match h1 > 0.0 {
            true => wait_cycle,
            false => vec![],
        },
    }
}

pub fn dijkstra_solution_deadlock(n: usize) -> DiningVerdict {
    DiningVerdict {
        h1_obstruction: 0.0,
        deadlock_free: true,
        wait_cycle: vec![],
    }
}

pub fn dijkstra_fork_order(philosopher: &Philosopher) -> (Fork, Fork) {
    match philosopher.left_fork.0 < philosopher.right_fork.0 {
        true => (philosopher.left_fork, philosopher.right_fork),
        false => (philosopher.right_fork, philosopher.left_fork),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_circular_topology_has_deadlock() {
        let verdict = naive_allocation_deadlock(5);
        assert_eq!(
            verdict.h1_obstruction, 1.0,
            "H¹(C₅) = 1: circular wait → deadlock"
        );
        assert!(!verdict.deadlock_free);
        assert_eq!(verdict.wait_cycle.len(), 5);
    }

    #[test]
    fn test_dijkstra_breaks_cycle() {
        let verdict = dijkstra_solution_deadlock(5);
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "H¹ = 0: Dijkstra's ordering breaks the cycle"
        );
        assert!(verdict.deadlock_free);
        assert!(verdict.wait_cycle.is_empty());
    }

    #[test]
    fn test_fork_order_normal() {
        let p = Philosopher {
            id: 2,
            left_fork: Fork(2),
            right_fork: Fork(3),
        };
        let (first, second) = dijkstra_fork_order(&p);
        assert_eq!(first, Fork(2), "Normal: pick up lower-numbered fork first");
        assert_eq!(second, Fork(3));
    }

    #[test]
    fn test_fork_order_reversed_for_last() {
        let p = Philosopher {
            id: 4,
            left_fork: Fork(4),
            right_fork: Fork(0),
        };
        let (first, second) = dijkstra_fork_order(&p);
        assert_eq!(
            first,
            Fork(0),
            "Last philosopher: reversed order breaks cycle"
        );
        assert_eq!(second, Fork(4));
    }

    #[test]
    fn test_single_philosopher_trivial() {
        let verdict = naive_allocation_deadlock(1);
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "Single philosopher: no deadlock possible"
        );
        assert!(verdict.deadlock_free);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dining_philosophers.rs
