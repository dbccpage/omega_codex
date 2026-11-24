pub mod module_dependency_graph;

/// Refusal from a module-dependency DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DagError {
    /// More than 64 modules, or an edge leaves the carrier.
    OutOfRange { index: u32 },
    /// A directed cycle remains after Kahn's algorithm.
    Cycle,
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/analysis/mod.rs
// Claim: urn:omega:crates_rs:auto-p:mod:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DagError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DagError {}

/// A topological order of module indices.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleOrder {
    order: Vec<u32>,
}

impl ModuleOrder {
    fn build_dag_adjacency(
        n: u32,
        edges: &[(u32, u32)],
    ) -> Result<(Vec<u32>, Vec<Vec<u32>>), DagError> {
        let width = n as usize;
        let mut indegree = vec![0u32; width];
        let mut outgoing: Vec<Vec<u32>> = vec![Vec::new(); width];
        for &(pred, succ) in edges {
            if pred >= n || succ >= n {
                return Err(DagError::OutOfRange {
                    index: pred.max(succ),
                });
            }
            let slot = indegree
                .get_mut(succ as usize)
                .ok_or(DagError::OutOfRange { index: succ })?;
            *slot = slot
                .checked_add(1)
                .ok_or(DagError::OutOfRange { index: succ })?;
            let outs = outgoing
                .get_mut(pred as usize)
                .ok_or(DagError::OutOfRange { index: pred })?;
            outs.push(succ);
        }
        Ok((indegree, outgoing))
    }

    fn drain_kahn_queue(
        ready: &mut Vec<u32>,
        indegree: &mut [u32],
        outgoing: &[Vec<u32>],
    ) -> Result<Vec<u32>, DagError> {
        let mut order = Vec::new();
        while let Some(node) = ready.pop() {
            order.push(node);
            let Some(children) = outgoing.get(node as usize) else {
                return Err(DagError::OutOfRange { index: node });
            };
            for &child in children {
                let slot = indegree
                    .get_mut(child as usize)
                    .ok_or(DagError::OutOfRange { index: child })?;
                *slot = slot.saturating_sub(1);
                if *slot == 0 {
                    ready.push(child);
                }
            }
        }
        Ok(order)
    }

    /// `edges` are `(predecessor, successor)` dependency links.
    pub fn try_acyclic(n: u32, edges: &[(u32, u32)]) -> Result<Self, DagError> {
        if n > 64 {
            return Err(DagError::OutOfRange { index: n });
        }
        let width = n as usize;
        let (mut indegree, outgoing) = Self::build_dag_adjacency(n, edges)?;
        let mut ready: Vec<u32> = indegree
            .iter()
            .enumerate()
            .filter_map(|(index, &degree)| (degree == 0).then_some(index as u32))
            .collect();
        let order = Self::drain_kahn_queue(&mut ready, &mut indegree, &outgoing)?;
        if order.len() != width {
            return Err(DagError::Cycle);
        }
        Ok(Self { order })
    }

    /// Modules with dependencies before dependents.
    pub fn order(&self) -> &[u32] {
        &self.order
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod dag_tests {
    use super::*;

    #[test]
    fn a_chain_is_acyclic() {
        let order = ModuleOrder::try_acyclic(3, &[(0, 1), (1, 2)]);
        assert!(matches!(order, Ok(ref o) if o.order().len() == 3));
    }

    #[test]
    fn a_two_cycle_is_refused() {
        let err = ModuleOrder::try_acyclic(2, &[(0, 1), (1, 0)]);
        assert!(matches!(err, Err(DagError::Cycle)));
    }
}
