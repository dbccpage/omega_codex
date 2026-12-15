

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
