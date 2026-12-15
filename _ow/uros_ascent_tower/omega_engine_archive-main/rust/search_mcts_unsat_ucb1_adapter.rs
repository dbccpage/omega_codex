use crate::obstruction_engine::types::expr::Expr;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

#[derive(Clone, Debug)]
pub enum UnsatAction {
    NumericRepair,
    StructuralLift,
    LogicalRepair,
    Reconcile,
    PredicateSplit(Expr),
}

impl UnsatAction {
    pub fn name(&self) -> &'static str {
        match self {
            UnsatAction::NumericRepair => "numeric_repair",
            UnsatAction::StructuralLift => "structural_lift",
            UnsatAction::LogicalRepair => "logical_repair",
            UnsatAction::Reconcile => "reconcile",
            UnsatAction::PredicateSplit(_) => "predicate_split",
        }
    }
}

pub fn apply_predicate_split(
    graph: &FinitePosetGraph,
    tau: &[f64],
    _candidate: &Expr,
) -> Result<(FinitePosetGraph, Vec<f64>), String> {
    let mut nodes = graph.nodes().to_vec();
    let mut node_index = graph.node_index().clone();
    let mut edges = graph.edges().to_vec();
    let mut next_tau = tau.to_vec();

    let split_node = nodes.len();
    let mut split_name = "predicate_split".to_string();
    let mut suffix = 0usize;

    while node_index.contains_key(&split_name) {
        suffix += 1;
        split_name = format!("predicate_split_{suffix}");
    }

    nodes.push(split_name.clone());
    node_index.insert(split_name, split_node);

    for node in 0..graph.num_nodes() {
        edges.push((split_node, node));
    }

    let next_graph =
        FinitePosetGraph::new(nodes, node_index, edges).map_err(|error| error.to_string())?;

    while next_tau.len() < next_graph.num_edges() {
        next_tau.push(0.0);
    }

    Ok((next_graph, next_tau))
}
