#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReasoningTopology {
    Linear,
    Tree,
    Dag,
    Cyclic,
    Disconnected,
}
