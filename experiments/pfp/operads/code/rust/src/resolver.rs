//! Deterministic shortest-tree planar `OpResolver`.
//!
//! Searches bounded well-typed planar trees whose open leaves form an ordered
//! planar subsequence of the supplied input colours, minimizing `(op_count, canonical_json)`.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use crate::colours::{Colour, OpError, Polarity, RefusalCode};
use crate::planar::{identity_op_for_wing, validate_tree, OperadOp, PlanarTree};
use crate::polarized::{AntiOp, AntiOpVerdict, PolarizedOperad};
use crate::slices::{AgentSlice, SwarmWing};

/// Hard safety cap on resolver `max_ops` to prevent combinatorial blowup.
pub const MAX_ALLOWED_OPS: usize = 8;

/// Hard safety cap on resolver input length.
pub const MAX_ALLOWED_INPUTS: usize = 128;

/// Deterministic planar tree resolver over a finite inventory of `OperadOp`s.
#[derive(Debug, Clone)]
pub struct OpResolver {
    ops: Vec<OperadOp>,
}

impl OpResolver {
    pub fn new(ops: Vec<OperadOp>) -> Result<Self, OpError> {
        let mut seen = BTreeSet::new();
        for op in &ops {
            op.validate()?;
            if !seen.insert(op.op_id.as_str()) {
                return Err(OpError::new(
                    RefusalCode::DuplicateOperation,
                    format!("duplicate operation id '{}'", op.op_id),
                ));
            }
        }
        let mut sorted = ops;
        sorted.sort_by(|a, b| a.op_id.cmp(&b.op_id));
        Ok(Self { ops: sorted })
    }

    pub fn from_polarized(operad: &PolarizedOperad) -> Result<Self, OpError> {
        Self::new(operad.positive_ops())
    }

    /// Resolves the shortest deterministic well-typed `PlanarTree` producing `goal`
    /// from an ordered subsequence of `inputs` within `max_ops` non-identity operations.
    pub fn resolve(
        &self,
        inputs: &[Colour],
        goal: Colour,
        max_ops: usize,
    ) -> Result<PlanarTree, OpError> {
        self.resolve_with_slice(inputs, goal, max_ops, None)
    }

    /// Resolves with optional `AgentSlice` least-privilege confinement.
    ///
    /// If a valid path exists in the operad but violates `agent_slice`, fails closed
    /// with `RefusalCode::SliceViolation`.
    pub fn resolve_with_slice(
        &self,
        inputs: &[Colour],
        goal: Colour,
        max_ops: usize,
        agent_slice: Option<&AgentSlice>,
    ) -> Result<PlanarTree, OpError> {
        if inputs.len() > MAX_ALLOWED_INPUTS {
            return Err(OpError::new(
                RefusalCode::CompositionLimit,
                format!(
                    "input length {} exceeds limit {}",
                    inputs.len(),
                    MAX_ALLOWED_INPUTS
                ),
            ));
        }
        if max_ops > MAX_ALLOWED_OPS {
            return Err(OpError::new(
                RefusalCode::CompositionLimit,
                format!("max_ops {} exceeds limit {}", max_ops, MAX_ALLOWED_OPS),
            ));
        }

        // Direct identity path when goal is already present in inputs.
        if inputs.contains(&goal) {
            let wing = agent_slice.map(|s| s.wing).unwrap_or(SwarmWing::Techne);
            let id_tree = PlanarTree::corolla(identity_op_for_wing(goal, wing))?;
            if let Some(slice) = agent_slice {
                if slice.check_tree(&id_tree).is_ok() {
                    return Ok(id_tree);
                }
            } else {
                return Ok(id_tree);
            }
        }

        let positive_ops: Vec<&OperadOp> = self
            .ops
            .iter()
            .filter(|op| !op.is_identity && op.polarity == Polarity::Plus)
            .collect();

        let permitted_ops: Vec<&OperadOp> = match agent_slice {
            Some(slice) => positive_ops
                .iter()
                .copied()
                .filter(|op| slice.check_op(op).is_ok())
                .collect(),
            None => positive_ops.clone(),
        };

        if let Some(tree) = search_best(&permitted_ops, inputs, goal, max_ops) {
            let _ = tree.total_cost()?;
            return Ok(tree);
        }

        if let Some(slice) = agent_slice {
            if search_best(&positive_ops, inputs, goal, max_ops).is_some() {
                return Err(OpError::new(
                    RefusalCode::SliceViolation,
                    format!(
                        "path to {} exists in operad but violates slice '{}'",
                        goal, slice.agent_id
                    ),
                ));
            }
        }

        // Check whether a Minus-polarity op would have reached the goal (fail closed: PolarityBlocked).
        let all_non_id: Vec<&OperadOp> = self.ops.iter().filter(|op| !op.is_identity).collect();
        if search_best(&all_non_id, inputs, goal, max_ops).is_some() {
            return Err(OpError::new(
                RefusalCode::PolarityBlocked,
                format!(
                    "all candidate paths to {} require MINUS-polarity operations",
                    goal
                ),
            ));
        }

        Err(OpError::new(
            RefusalCode::NoAdmissiblePath,
            format!(
                "no well-typed planar path to {} within max_ops={} from {:?}",
                goal, max_ops, inputs
            ),
        ))
    }

    /// Resolves and immediately screens the selected tree against a `PolarizedOperad`.
    pub fn resolve_and_gate<D>(
        &self,
        inputs: &[Colour],
        goal: Colour,
        max_ops: usize,
        agent_slice: Option<&AgentSlice>,
        operad: &PolarizedOperad,
        detector: &mut D,
    ) -> Result<(PlanarTree, Vec<String>), OpError>
    where
        D: FnMut(&AntiOp, &PlanarTree) -> AntiOpVerdict,
    {
        let tree = self.resolve_with_slice(inputs, goal, max_ops, agent_slice)?;
        let report = operad.gate_tree(&tree, detector)?;
        Ok((tree, report.cleared_anti_ops))
    }
}

fn search_best(
    ops: &[&OperadOp],
    inputs: &[Colour],
    goal: Colour,
    max_ops: usize,
) -> Option<PlanarTree> {
    let avail = colour_counts(inputs);
    let mut candidates = Vec::new();
    let active = BTreeSet::new();
    enumerate_candidates(ops, goal, &avail, max_ops, &active, false, &mut candidates);

    let mut best: Option<(usize, String, PlanarTree)> = None;
    for (tree, _) in candidates {
        let leaves = tree.leaves();
        if !is_ordered_subsequence(&leaves, inputs) {
            continue;
        }
        if validate_tree(&tree).is_err() {
            continue;
        }
        let cost = tree.op_count();
        let key = tree.canonical_json();
        let is_better = match &best {
            None => true,
            Some((best_cost, best_key, _)) => (cost, &key) < (*best_cost, best_key),
        };
        if is_better {
            best = Some((cost, key, tree));
        }
    }
    best.map(|(_, _, tree)| tree)
}

fn colour_counts(colours: &[Colour]) -> BTreeMap<Colour, usize> {
    let mut map = BTreeMap::new();
    for &c in colours {
        *map.entry(c).or_insert(0) += 1;
    }
    map
}

/// Checks whether `sub` is an ordered subsequence of `seq` (preserving left-to-right planar order).
pub fn is_ordered_subsequence(sub: &[Colour], seq: &[Colour]) -> bool {
    let mut iter = seq.iter();
    for needed in sub {
        if !iter.any(|c| c == needed) {
            return false;
        }
    }
    true
}

fn enumerate_candidates(
    ops: &[&OperadOp],
    goal: Colour,
    avail: &BTreeMap<Colour, usize>,
    budget: usize,
    active_ops: &BTreeSet<String>,
    allow_leaf: bool,
    out: &mut Vec<(PlanarTree, BTreeMap<Colour, usize>)>,
) {
    if allow_leaf {
        if let Some(&count) = avail.get(&goal) {
            if count > 0 {
                let mut next = avail.clone();
                if count == 1 {
                    next.remove(&goal);
                } else {
                    next.insert(goal, count - 1);
                }
                out.push((PlanarTree::Leaf(goal), next));
            }
        }
    }

    if budget == 0 {
        return;
    }

    for &op in ops {
        if op.output != goal || active_ops.contains(&op.op_id) {
            continue;
        }
        let mut next_active = active_ops.clone();
        next_active.insert(op.op_id.clone());
        let mut children_acc = Vec::with_capacity(op.inputs.len());
        fill_slots(
            ops,
            &op.inputs,
            0,
            avail,
            budget - 1,
            &next_active,
            &mut children_acc,
            op,
            out,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn fill_slots(
    ops: &[&OperadOp],
    slots: &[Colour],
    idx: usize,
    avail: &BTreeMap<Colour, usize>,
    budget: usize,
    active_ops: &BTreeSet<String>,
    chosen: &mut Vec<PlanarTree>,
    root_op: &OperadOp,
    out: &mut Vec<(PlanarTree, BTreeMap<Colour, usize>)>,
) {
    if idx == slots.len() {
        out.push((
            PlanarTree::Node {
                op: root_op.clone(),
                children: chosen.clone(),
            },
            avail.clone(),
        ));
        return;
    }

    let mut sub_candidates = Vec::new();
    enumerate_candidates(
        ops,
        slots[idx],
        avail,
        budget,
        active_ops,
        true,
        &mut sub_candidates,
    );
    for (sub_tree, next_avail) in sub_candidates {
        let used = sub_tree.op_count();
        if used <= budget {
            chosen.push(sub_tree);
            fill_slots(
                ops,
                slots,
                idx + 1,
                &next_avail,
                budget - used,
                active_ops,
                chosen,
                root_op,
                out,
            );
            chosen.pop();
        }
    }
}
