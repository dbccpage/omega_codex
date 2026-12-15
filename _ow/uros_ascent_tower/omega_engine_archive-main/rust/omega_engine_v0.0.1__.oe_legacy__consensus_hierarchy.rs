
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
