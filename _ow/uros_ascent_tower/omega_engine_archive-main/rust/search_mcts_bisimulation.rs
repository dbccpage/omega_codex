use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct BisimulationEntry {
    pub node_id: usize,
}

#[derive(Debug, Default, Clone)]
pub struct BisimulationTracker {
    pub equivalence_classes: HashMap<u64, BisimulationEntry>,
}

impl BisimulationTracker {
    pub fn new() -> Self {
        Self {
            equivalence_classes: HashMap::new(),
        }
    }

    /// Structural equivalence metadata only.
    pub fn representative(&self, hash: u64) -> Option<usize> {
        self.equivalence_classes
            .get(&hash)
            .map(|entry| entry.node_id)
    }

    /// Record structural equivalence metadata.
    /// This must not reject, rank, or suppress candidates.
    pub fn register(&mut self, hash: u64, id: usize) {
        self.equivalence_classes
            .entry(hash)
            .or_insert(BisimulationEntry { node_id: id });
    }
}
