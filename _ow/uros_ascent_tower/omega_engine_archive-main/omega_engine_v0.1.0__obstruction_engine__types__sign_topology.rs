use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignEdge {
    pub target: u32,
    pub sign: i32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignTopologyGraph {
    nodes: Vec<u32>,
    adj: HashMap<u32, Vec<SignEdge>>,
}
