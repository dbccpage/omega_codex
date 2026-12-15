// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_2__consensus_hierarchy.rs bytes=11738 sha256=d576dbd8b68299f462e10141fe8e7b78120884391b124564128b16dc0c00cc03
//! --- yaml
//! title: consensus_hierarchy
//! lambda: L070_2
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Herlihy Consensus Hierarchy as Categorical Chain
//! substrate: Rust
//! ---
//!
//! # L070_2 — The Universal Consensus Hierarchy (Herlihy)
//!
//! **Bounty 539:** Objects ranked by consensus number form a totally ordered
//! chain in the power category of shared-memory primitives, with CAS at
//! the top (consensus number ∞).
//!
//! ## The Chain
//!
//! The Herlihy hierarchy is a totally ordered poset:
//!   Registers (1) ≤ Test-and-Set (2) ≤ ... ≤ CAS (∞)
//!
//! Categorically: the power category Pow(SharedMem) has objects = shared-memory
//! primitives, morphisms = wait-free implementations. The consensus number
//! functor CN: Pow(SharedMem) → (ℕ ∪ {∞}, ≤) assigns each object its maximum
//! solvable consensus number.
//!
//! ## The Obstruction
//!
//! **FLP Impossibility (Fischer-Lynch-Paterson):** Consensus is impossible
//! in an asynchronous system with even one crash failure using only
//! registers (CN=1). This is the H¹ obstruction at level 1 of the chain.
//!
//! ## Tower bridges
//! ```text
//! down → L070 (Computational Complexity: hierarchy of solvability)
//! down → L082 (Sheaf Theory: consensus sections must glue consistently)
//! peer → L070_1 (Distributed GC: GC correctness depends on consensus level)
//! peer → L070_3 (Concurrency Unification: hierarchy is the index category)
//! ```

use std::collections::BTreeMap;

// ============================================================================
// Core Types: Shared-Memory Primitives
// ============================================================================

/// A shared-memory primitive: an object in Pow(SharedMem).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SharedMemPrimitive {
    /// Atomic read/write register: consensus number 1.
    Register,
    /// Test-and-Set: consensus number 2.
    TestAndSet,
    /// Fetch-and-Add: consensus number 2.
    FetchAndAdd,
    /// k-slot sticky register: consensus number k.
    StickyRegister { slots: usize },
    /// Queue (FIFO): consensus number 2.
    Queue,
    /// Stack (LIFO): consensus number 2.
    Stack,
    /// Move (swap): consensus number 2 (Herlihy 1991).
    Swap,
    /// Compare-and-Swap (CAS): consensus number ∞.
    CompareAndSwap,
    /// Load-Linked/Store-Conditional: consensus number ∞.
    LoadLinkedStoreConditional,
    /// Augmented Queue (with peek): consensus number ∞.
    AugmentedQueue,
}

/// The consensus number of a primitive.
///
/// Morphism: SharedMemPrimitive → ConsensusNumber
///
/// This is the central functor CN: Pow(SharedMem) → (ℕ ∪ {∞}, ≤).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConsensusNumber {
    Finite(usize),
    Infinite,
}

/// A morphism in Pow(SharedMem): a wait-free implementation.
///
/// f: A → B means "A can be wait-free implemented using B".
/// This exists iff CN(A) ≤ CN(B).
#[derive(Debug, Clone)]
pub struct WaitFreeImplementation {
    pub source: SharedMemPrimitive,
    pub target: SharedMemPrimitive,
    pub exists: bool,
}

/// The hierarchy: the totally ordered chain.
#[derive(Debug, Clone)]
pub struct HerlihyHierarchy {
    pub levels: Vec<(SharedMemPrimitive, ConsensusNumber)>,
    pub is_totally_ordered: bool,
}

/// FLP impossibility verdict.
#[derive(Debug, Clone)]
pub struct FlpVerdict {
    pub primitive: SharedMemPrimitive,
    pub consensus_number: ConsensusNumber,
    pub can_solve_consensus: bool,
    pub flp_obstruction: bool,
}

// ============================================================================
// The Consensus Number Functor
// ============================================================================

/// **Theorem (Consensus Number Functor):**
///
/// CN: Pow(SharedMem) → (ℕ ∪ {∞}, ≤) is a functor preserving the
/// partial order induced by wait-free reducibility.
///
/// CN(Register) = 1
/// CN(Test-and-Set) = CN(Queue) = CN(Stack) = CN(Swap) = CN(FAA) = 2
/// CN(CAS) = CN(LL/SC) = ∞
pub fn consensus_number(prim: &SharedMemPrimitive) -> ConsensusNumber {
    match prim {
        SharedMemPrimitive::Register => ConsensusNumber::Finite(1),
        SharedMemPrimitive::TestAndSet => ConsensusNumber::Finite(2),
        SharedMemPrimitive::FetchAndAdd => ConsensusNumber::Finite(2),
        SharedMemPrimitive::Queue => ConsensusNumber::Finite(2),
        SharedMemPrimitive::Stack => ConsensusNumber::Finite(2),
        SharedMemPrimitive::Swap => ConsensusNumber::Finite(2),
        SharedMemPrimitive::StickyRegister { slots } => ConsensusNumber::Finite(*slots),
        SharedMemPrimitive::CompareAndSwap => ConsensusNumber::Infinite,
        SharedMemPrimitive::LoadLinkedStoreConditional => ConsensusNumber::Infinite,
        SharedMemPrimitive::AugmentedQueue => ConsensusNumber::Infinite,
    }
}

/// Check if a wait-free implementation morphism exists: A → B iff CN(A) ≤ CN(B).
pub fn wait_free_implementation(
    source: &SharedMemPrimitive,
    target: &SharedMemPrimitive,
) -> WaitFreeImplementation {
    let cn_source = consensus_number(source);
    let cn_target = consensus_number(target);
    WaitFreeImplementation {
        source: source.clone(),
        target: target.clone(),
        exists: cn_source <= cn_target,
    }
}

// ============================================================================
// Theorem: The Hierarchy is a Totally Ordered Chain
// ============================================================================

/// **Theorem:** The consensus hierarchy forms a totally ordered chain
/// in Pow(SharedMem).
///
/// Proof: The consensus number functor CN maps to (ℕ ∪ {∞}, ≤), which
/// is a total order. For any two primitives A, B:
///   CN(A) ≤ CN(B) ∨ CN(B) ≤ CN(A)
/// since ℕ ∪ {∞} is totally ordered.
///
/// The chain is: {1} < {2} < ... < {∞}
/// where each level {k} contains all primitives with CN = k. □
pub fn build_hierarchy() -> HerlihyHierarchy {
    let all_primitives = vec![
        SharedMemPrimitive::Register,
        SharedMemPrimitive::TestAndSet,
        SharedMemPrimitive::FetchAndAdd,
        SharedMemPrimitive::Queue,
        SharedMemPrimitive::Stack,
        SharedMemPrimitive::Swap,
        SharedMemPrimitive::CompareAndSwap,
        SharedMemPrimitive::LoadLinkedStoreConditional,
        SharedMemPrimitive::AugmentedQueue,
    ];

    let mut levels: Vec<(SharedMemPrimitive, ConsensusNumber)> = all_primitives
        .iter()
        .map(|p| (p.clone(), consensus_number(p)))
        .collect();
    levels.sort_by(|(_, cn1), (_, cn2)| cn1.cmp(cn2));

    // Verify total ordering: all pairs are comparable
    let is_totally_ordered = levels
        .iter()
        .flat_map(|(_, cn1)| levels.iter().map(move |(_, cn2)| (cn1, cn2)))
        .all(|(cn1, cn2)| cn1 <= cn2 || cn2 <= cn1);

    HerlihyHierarchy {
        levels,
        is_totally_ordered,
    }
}

/// CAS is the top element: CN(CAS) = ∞ ≥ CN(X) for all X.
///
/// **Theorem (CAS Universality):**
/// CAS can wait-free implement any shared-memory object.
/// It is the terminal object in the consensus hierarchy.
pub fn cas_is_universal() -> bool {
    let all = vec![
        SharedMemPrimitive::Register,
        SharedMemPrimitive::TestAndSet,
        SharedMemPrimitive::FetchAndAdd,
        SharedMemPrimitive::Queue,
        SharedMemPrimitive::Stack,
        SharedMemPrimitive::Swap,
        SharedMemPrimitive::StickyRegister { slots: 100 },
    ];
    all.iter()
        .map(|p| wait_free_implementation(p, &SharedMemPrimitive::CompareAndSwap))
        .all(|wfi| wfi.exists)
}

// ============================================================================
// The FLP Obstruction
// ============================================================================

/// **Obstruction (FLP Impossibility):**
///
/// Consensus is impossible in an asynchronous system with one crash
/// failure using only CN=1 objects (registers).
///
/// This is the H¹ obstruction at level 1: the consensus presheaf
/// has no global section when restricted to register-only processes.
///
/// Formally: for n ≥ 2 processes, there is no wait-free consensus
/// protocol using only registers. CN(Register) = 1 means consensus
/// can be solved only for 1 process (trivially).
pub fn flp_check(prim: &SharedMemPrimitive, num_processes: usize) -> FlpVerdict {
    let cn = consensus_number(prim);
    let can_solve = match &cn {
        ConsensusNumber::Finite(k) => num_processes <= *k,
        ConsensusNumber::Infinite => true,
    };
    let flp = match (&cn, num_processes > 1) {
        (ConsensusNumber::Finite(1), true) => true,
        _ => false,
    };

    FlpVerdict {
        primitive: prim.clone(),
        consensus_number: cn,
        can_solve_consensus: can_solve,
        flp_obstruction: flp,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_register_cn_1() {
        assert_eq!(
            consensus_number(&SharedMemPrimitive::Register),
            ConsensusNumber::Finite(1)
        );
    }

    #[test]
    fn test_tas_cn_2() {
        assert_eq!(
            consensus_number(&SharedMemPrimitive::TestAndSet),
            ConsensusNumber::Finite(2)
        );
    }

    #[test]
    fn test_cas_cn_infinite() {
        assert_eq!(
            consensus_number(&SharedMemPrimitive::CompareAndSwap),
            ConsensusNumber::Infinite
        );
    }

    #[test]
    fn test_hierarchy_is_chain() {
        let h = build_hierarchy();
        assert!(h.is_totally_ordered, "Hierarchy is a totally ordered chain");
    }

    #[test]
    fn test_cas_is_universal_top() {
        assert!(
            cas_is_universal(),
            "CAS is the terminal object (consensus ∞)"
        );
    }

    #[test]
    fn test_register_cannot_implement_cas() {
        let wfi = wait_free_implementation(
            &SharedMemPrimitive::CompareAndSwap,
            &SharedMemPrimitive::Register,
        );
        assert!(
            !wfi.exists,
            "CAS → Register: no wait-free implementation (CN(CAS) > CN(Reg))"
        );
    }

    #[test]
    fn test_flp_obstruction_at_registers() {
        let v = flp_check(&SharedMemPrimitive::Register, 2);
        assert!(
            !v.can_solve_consensus,
            "2-process consensus impossible with registers"
        );
        assert!(v.flp_obstruction, "FLP obstruction at CN=1");
    }

    #[test]
    fn test_cas_solves_any_consensus() {
        let v = flp_check(&SharedMemPrimitive::CompareAndSwap, 1000);
        assert!(v.can_solve_consensus, "CAS solves 1000-process consensus");
        assert!(!v.flp_obstruction);
    }

    #[test]
    fn test_sticky_register_k_consensus() {
        let v = flp_check(&SharedMemPrimitive::StickyRegister { slots: 5 }, 5);
        assert!(
            v.can_solve_consensus,
            "5-slot sticky solves 5-process consensus"
        );
        let v2 = flp_check(&SharedMemPrimitive::StickyRegister { slots: 5 }, 6);
        assert!(
            !v2.can_solve_consensus,
            "5-slot sticky cannot solve 6-process consensus"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_2__consensus_hierarchy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__consensus_hierarchy.rs bytes=6604 sha256=821be0202fbad15e8901467d635bd4717a15f9241395e04f66c0ff163e98b6ee

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SharedMemPrimitive {
    Register,
    TestAndSet,
    FetchAndAdd,
    StickyRegister { slots: usize },
    Queue,
    Stack,
    Swap,
    CompareAndSwap,
    LoadLinkedStoreConditional,
    AugmentedQueue,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConsensusNumber {
    Finite(usize),
    Infinite,
}

#[derive(Debug, Clone)]
pub struct WaitFreeImplementation {
    pub source: SharedMemPrimitive,
    pub target: SharedMemPrimitive,
    pub exists: bool,
}

#[derive(Debug, Clone)]
pub struct HerlihyHierarchy {
    pub levels: Vec<(SharedMemPrimitive, ConsensusNumber)>,
    pub is_totally_ordered: bool,
}

#[derive(Debug, Clone)]
pub struct FlpVerdict {
    pub primitive: SharedMemPrimitive,
    pub consensus_number: ConsensusNumber,
    pub can_solve_consensus: bool,
    pub flp_obstruction: bool,
}

pub fn consensus_number(prim: &SharedMemPrimitive) -> ConsensusNumber {
    match prim {
        SharedMemPrimitive::Register => ConsensusNumber::Finite(1),
        SharedMemPrimitive::TestAndSet => ConsensusNumber::Finite(2),
        SharedMemPrimitive::FetchAndAdd => ConsensusNumber::Finite(2),
        SharedMemPrimitive::Queue => ConsensusNumber::Finite(2),
        SharedMemPrimitive::Stack => ConsensusNumber::Finite(2),
        SharedMemPrimitive::Swap => ConsensusNumber::Finite(2),
        SharedMemPrimitive::StickyRegister { slots } => ConsensusNumber::Finite(*slots),
        SharedMemPrimitive::CompareAndSwap => ConsensusNumber::Infinite,
        SharedMemPrimitive::LoadLinkedStoreConditional => ConsensusNumber::Infinite,
        SharedMemPrimitive::AugmentedQueue => ConsensusNumber::Infinite,
    }
}

pub fn wait_free_implementation(
    source: &SharedMemPrimitive,
    target: &SharedMemPrimitive,
) -> WaitFreeImplementation {
    let cn_source = consensus_number(source);
    let cn_target = consensus_number(target);
    WaitFreeImplementation {
        source: source.clone(),
        target: target.clone(),
        exists: cn_source <= cn_target,
    }
}

pub fn build_hierarchy() -> HerlihyHierarchy {
    let all_primitives = vec![
        SharedMemPrimitive::Register,
        SharedMemPrimitive::TestAndSet,
        SharedMemPrimitive::FetchAndAdd,
        SharedMemPrimitive::Queue,
        SharedMemPrimitive::Stack,
        SharedMemPrimitive::Swap,
        SharedMemPrimitive::CompareAndSwap,
        SharedMemPrimitive::LoadLinkedStoreConditional,
        SharedMemPrimitive::AugmentedQueue,
    ];

    let mut levels: Vec<(SharedMemPrimitive, ConsensusNumber)> = all_primitives
        .iter()
        .map(|p| (p.clone(), consensus_number(p)))
        .collect();
    levels.sort_by(|(_, cn1), (_, cn2)| cn1.cmp(cn2));

    let is_totally_ordered = levels
        .iter()
        .flat_map(|(_, cn1)| levels.iter().map(move |(_, cn2)| (cn1, cn2)))
        .all(|(cn1, cn2)| cn1 <= cn2 || cn2 <= cn1);

    HerlihyHierarchy {
        levels,
        is_totally_ordered,
    }
}

pub fn cas_is_universal() -> bool {
    let all = vec![
        SharedMemPrimitive::Register,
        SharedMemPrimitive::TestAndSet,
        SharedMemPrimitive::FetchAndAdd,
        SharedMemPrimitive::Queue,
        SharedMemPrimitive::Stack,
        SharedMemPrimitive::Swap,
        SharedMemPrimitive::StickyRegister { slots: 100 },
    ];
    all.iter()
        .map(|p| wait_free_implementation(p, &SharedMemPrimitive::CompareAndSwap))
        .all(|wfi| wfi.exists)
}

pub fn flp_check(prim: &SharedMemPrimitive, num_processes: usize) -> FlpVerdict {
    let cn = consensus_number(prim);
    let can_solve = match &cn {
        ConsensusNumber::Finite(k) => num_processes <= *k,
        ConsensusNumber::Infinite => true,
    };
    let flp = match (&cn, num_processes > 1) {
        (ConsensusNumber::Finite(1), true) => true,
        _ => false,
    };

    FlpVerdict {
        primitive: prim.clone(),
        consensus_number: cn,
        can_solve_consensus: can_solve,
        flp_obstruction: flp,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_register_cn_1() {
        assert_eq!(
            consensus_number(&SharedMemPrimitive::Register),
            ConsensusNumber::Finite(1)
        );
    }

    #[test]
    fn test_tas_cn_2() {
        assert_eq!(
            consensus_number(&SharedMemPrimitive::TestAndSet),
            ConsensusNumber::Finite(2)
        );
    }

    #[test]
    fn test_cas_cn_infinite() {
        assert_eq!(
            consensus_number(&SharedMemPrimitive::CompareAndSwap),
            ConsensusNumber::Infinite
        );
    }

    #[test]
    fn test_hierarchy_is_chain() {
        let h = build_hierarchy();
        assert!(h.is_totally_ordered, "Hierarchy is a totally ordered chain");
    }

    #[test]
    fn test_cas_is_universal_top() {
        assert!(
            cas_is_universal(),
            "CAS is the terminal object (consensus ∞)"
        );
    }

    #[test]
    fn test_register_cannot_implement_cas() {
        let wfi = wait_free_implementation(
            &SharedMemPrimitive::CompareAndSwap,
            &SharedMemPrimitive::Register,
        );
        assert!(
            !wfi.exists,
            "CAS → Register: no wait-free implementation (CN(CAS) > CN(Reg))"
        );
    }

    #[test]
    fn test_flp_obstruction_at_registers() {
        let v = flp_check(&SharedMemPrimitive::Register, 2);
        assert!(
            !v.can_solve_consensus,
            "2-process consensus impossible with registers"
        );
        assert!(v.flp_obstruction, "FLP obstruction at CN=1");
    }

    #[test]
    fn test_cas_solves_any_consensus() {
        let v = flp_check(&SharedMemPrimitive::CompareAndSwap, 1000);
        assert!(v.can_solve_consensus, "CAS solves 1000-process consensus");
        assert!(!v.flp_obstruction);
    }

    #[test]
    fn test_sticky_register_k_consensus() {
        let v = flp_check(&SharedMemPrimitive::StickyRegister { slots: 5 }, 5);
        assert!(
            v.can_solve_consensus,
            "5-slot sticky solves 5-process consensus"
        );
        let v2 = flp_check(&SharedMemPrimitive::StickyRegister { slots: 5 }, 6);
        assert!(
            !v2.can_solve_consensus,
            "5-slot sticky cannot solve 6-process consensus"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__consensus_hierarchy.rs
