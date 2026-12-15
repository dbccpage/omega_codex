use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct FlipRecord {
    pub vertex_idx: usize,
    pub step: usize,
    pub old_sign: i8,
    pub new_sign: i8,
}

#[derive(Debug, Clone, Default)]
pub struct VertexFlipHistory {
    /// Ordered list of all flips.
    history: Vec<FlipRecord>,
    /// Per-vertex flip count.
    flip_count: HashMap<usize, usize>,
    /// Per-vertex last step flipped.
    last_flip_step: HashMap<usize, usize>,
}

impl VertexFlipHistory {
    pub fn new() -> Self {
        Self::default()
    }

    /// Record a vertex flip.
    pub fn record_flip(&mut self, vertex_idx: usize, step: usize, old_sign: i8, new_sign: i8) {
        self.history.push(FlipRecord {
            vertex_idx,
            step,
            old_sign,
            new_sign,
        });
        *self.flip_count.entry(vertex_idx).or_insert(0) += 1;
        self.last_flip_step.insert(vertex_idx, step);
    }

    /// Ordered flip provenance.
    pub fn history(&self) -> &[FlipRecord] {
        &self.history
    }

    /// Number of times a vertex has been flipped.
    pub fn flip_count(&self, vertex_idx: usize) -> usize {
        self.flip_count.get(&vertex_idx).copied().unwrap_or(0)
    }

    /// Last step at which a vertex was flipped.
    pub fn last_flip_step(&self, vertex_idx: usize) -> Option<usize> {
        self.last_flip_step.get(&vertex_idx).copied()
    }

    /// Raw per-vertex flip counts.
    pub fn flip_counts(&self) -> &HashMap<usize, usize> {
        &self.flip_count
    }

    /// Total number of recorded flips.
    pub fn len(&self) -> usize {
        self.history.len()
    }

    pub fn is_empty(&self) -> bool {
        self.history.is_empty()
    }

    /// Number of distinct vertices that have been flipped.
    pub fn distinct_vertices_flipped(&self) -> usize {
        self.flip_count.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_record_and_count() {
        let mut history = VertexFlipHistory::new();
        history.record_flip(3, 0, 1, -1);
        history.record_flip(7, 1, -1, 1);
        history.record_flip(3, 2, -1, 1);

        assert_eq!(history.len(), 3);
        assert_eq!(history.flip_count(3), 2);
        assert_eq!(history.flip_count(7), 1);
        assert_eq!(history.last_flip_step(3), Some(2));
    }

    #[test]
    fn test_history_access() {
        let mut history = VertexFlipHistory::new();
        history.record_flip(3, 0, 1, -1);

        let records = history.history();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].vertex_idx, 3);
        assert_eq!(records[0].old_sign, 1);
        assert_eq!(records[0].new_sign, -1);
    }

    #[test]
    fn test_distinct_vertices_flipped() {
        let mut history = VertexFlipHistory::new();
        history.record_flip(3, 0, 1, -1);
        history.record_flip(3, 1, -1, 1);
        history.record_flip(7, 2, 1, -1);

        assert_eq!(history.distinct_vertices_flipped(), 2);
    }
}
