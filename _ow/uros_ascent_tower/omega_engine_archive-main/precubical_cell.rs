use crate::obstruction_engine::types::mcts_scheduler::NodeId;

/// A precubical cell in the higher-dimensional automaton.
/// 0-cells = states, 1-cells = transitions, n-cells = n independent concurrent actions.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PrecubicalCell {
    /// Dimension of the cell (0 = state, 1 = transition, 2 = concurrent pair, ...).
    pub dimension: usize,
    /// The set of independent action IDs that form this cell.
    pub actions: Vec<NodeId>,
    /// Source state signature (input wire configuration).
    pub source: Vec<usize>,
    /// Target state signature (output wire configuration).
    pub target: Vec<usize>,
}
