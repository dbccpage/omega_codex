//! Coloured planar operad syntax, explicit structural identity operations,
//! partial composition `compose_at`, normalization, and ordered value evaluation.
//!
//! Canonical wire JSON matches Python `pfp_operads.planar.tree_canonical_json`:
//! - `Leaf`: `{"colour":"<C>","kind":"leaf"}`
//! - `Node`: `{"children":[...],"inputs":[...],"is_identity":bool,"kind":"node","op_id":"...","output":"<C>"}`
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use crate::colours::{Colour, OpError, Polarity, RefusalCode, ResidualEffect, Terms};
use crate::json::JsonValue;
use crate::ratio::Ratio;
use crate::sha256::sha256_hex;
use crate::slices::SwarmWing;

/// Maximum representable operation cost (bounded to non-negative `i64` for canonical JSON parity).
pub const MAX_OP_COST: u64 = i64::MAX as u64;

/// A typed multi-input operation in the coloured planar operad.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperadOp {
    pub op_id: String,
    pub inputs: Vec<Colour>,
    pub output: Colour,
    pub polarity: Polarity,
    pub residual_effect: ResidualEffect,
    pub capability_slice: SwarmWing,
    pub terms: Terms,
    pub is_identity: bool,
    pub cost: u64,
}

impl OperadOp {
    /// Constructs a validated non-identity operation.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        op_id: impl Into<String>,
        inputs: Vec<Colour>,
        output: Colour,
        polarity: Polarity,
        residual_effect: ResidualEffect,
        capability_slice: SwarmWing,
        terms: Terms,
    ) -> Result<Self, OpError> {
        Self::with_cost(
            op_id,
            inputs,
            output,
            polarity,
            residual_effect,
            capability_slice,
            terms,
            1,
        )
    }

    /// Constructs a validated non-identity operation with explicit non-negative cost.
    #[allow(clippy::too_many_arguments)]
    pub fn with_cost(
        op_id: impl Into<String>,
        inputs: Vec<Colour>,
        output: Colour,
        polarity: Polarity,
        residual_effect: ResidualEffect,
        capability_slice: SwarmWing,
        terms: Terms,
        cost: u64,
    ) -> Result<Self, OpError> {
        let op = Self {
            op_id: op_id.into(),
            inputs,
            output,
            polarity,
            residual_effect,
            capability_slice,
            terms,
            is_identity: false,
            cost,
        };
        op.validate()?;
        Ok(op)
    }

    pub fn arity(&self) -> usize {
        self.inputs.len()
    }

    /// Validates structural invariants on the operation definition.
    pub fn validate(&self) -> Result<(), OpError> {
        if self.op_id.trim().is_empty() {
            return Err(OpError::new(
                RefusalCode::EmptyOpId,
                "operation op_id must be non-empty",
            ));
        }
        if self.cost > MAX_OP_COST {
            return Err(OpError::new(
                RefusalCode::InvalidRational,
                format!(
                    "operation '{}' cost {} exceeds representable domain {}",
                    self.op_id, self.cost, MAX_OP_COST
                ),
            ));
        }
        if self.is_identity {
            if self.inputs.len() != 1 || self.inputs[0] != self.output {
                return Err(OpError::new(
                    RefusalCode::InvalidIdentity,
                    format!(
                        "identity op '{}' must have signature [{}] -> {}",
                        self.op_id, self.output, self.output
                    ),
                ));
            }
            if self.polarity != Polarity::Plus {
                return Err(OpError::new(
                    RefusalCode::InvalidIdentity,
                    format!("identity op '{}' must have PLUS polarity", self.op_id),
                ));
            }
            if self.residual_effect != ResidualEffect::Neutral {
                return Err(OpError::new(
                    RefusalCode::InvalidIdentity,
                    format!(
                        "identity op '{}' must have NEUTRAL residual_effect",
                        self.op_id
                    ),
                ));
            }
            if self.cost != 0 {
                return Err(OpError::new(
                    RefusalCode::InvalidIdentity,
                    format!("identity op '{}' must have cost == 0", self.op_id),
                ));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> Result<JsonValue, OpError> {
        let cost_i64 = i64::try_from(self.cost).map_err(|_| {
            OpError::new(
                RefusalCode::InvalidRational,
                format!(
                    "operation '{}' cost {} exceeds representable JSON i64 domain",
                    self.op_id, self.cost
                ),
            )
        })?;
        let mut map = BTreeMap::new();
        map.insert(
            "capability_slice".to_string(),
            JsonValue::Str(self.capability_slice.as_str().to_string()),
        );
        map.insert("cost".to_string(), JsonValue::Int(cost_i64));
        map.insert(
            "inputs".to_string(),
            JsonValue::Array(
                self.inputs
                    .iter()
                    .map(|c| JsonValue::Str(c.as_str().to_string()))
                    .collect(),
            ),
        );
        map.insert("is_identity".to_string(), JsonValue::Bool(self.is_identity));
        map.insert("op_id".to_string(), JsonValue::Str(self.op_id.clone()));
        map.insert(
            "output".to_string(),
            JsonValue::Str(self.output.as_str().to_string()),
        );
        map.insert(
            "polarity".to_string(),
            JsonValue::Str(self.polarity.as_str().to_string()),
        );
        map.insert(
            "residual_effect".to_string(),
            JsonValue::Str(self.residual_effect.as_str().to_string()),
        );
        map.insert("terms".to_string(), self.terms.to_json());
        Ok(JsonValue::Object(map))
    }
}

/// Constructs the canonical structural identity operation `id_c : (c) -> c`.
pub fn identity_op(colour: Colour) -> OperadOp {
    identity_op_for_wing(colour, SwarmWing::Techne)
}

/// Constructs the canonical structural identity operation bound to a specific wing.
pub fn identity_op_for_wing(colour: Colour, wing: SwarmWing) -> OperadOp {
    OperadOp {
        op_id: format!("id_{}", colour.as_str()),
        inputs: vec![colour],
        output: colour,
        polarity: Polarity::Plus,
        residual_effect: ResidualEffect::Neutral,
        capability_slice: wing,
        terms: Terms::holds_only(["structural_identity"]),
        is_identity: true,
        cost: 0,
    }
}

/// Inductive rooted planar operad tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanarTree {
    Leaf(Colour),
    Node {
        op: OperadOp,
        children: Vec<PlanarTree>,
    },
}

impl PlanarTree {
    pub const fn leaf(colour: Colour) -> Self {
        Self::Leaf(colour)
    }

    /// Constructs a corolla `op(Leaf(c_0), ..., Leaf(c_{n-1}))` for a validated op.
    pub fn corolla(op: OperadOp) -> Result<Self, OpError> {
        op.validate()?;
        let children = op.inputs.iter().copied().map(Self::Leaf).collect();
        Ok(Self::Node { op, children })
    }

    /// Constructs a validated node with explicit children.
    pub fn node(op: OperadOp, children: Vec<PlanarTree>) -> Result<Self, OpError> {
        let tree = Self::Node { op, children };
        validate_tree(&tree)?;
        Ok(tree)
    }

    /// Output colour at the root of this tree.
    pub fn output_colour(&self) -> Colour {
        match self {
            Self::Leaf(c) => *c,
            Self::Node { op, .. } => op.output,
        }
    }

    /// Ordered left-to-right list of open leaf colours.
    pub fn leaves(&self) -> Vec<Colour> {
        let mut out = Vec::new();
        self.collect_leaves(&mut out);
        out
    }

    fn collect_leaves(&self, out: &mut Vec<Colour>) {
        match self {
            Self::Leaf(c) => out.push(*c),
            Self::Node { children, .. } => {
                for ch in children {
                    ch.collect_leaves(out);
                }
            }
        }
    }

    /// Total number of open external leaves.
    pub fn arity(&self) -> usize {
        match self {
            Self::Leaf(_) => 1,
            Self::Node { children, .. } => children.iter().map(Self::arity).sum(),
        }
    }

    /// Number of non-identity operation nodes in this tree.
    pub fn op_count(&self) -> usize {
        match self {
            Self::Leaf(_) => 0,
            Self::Node { op, children } => {
                let self_count = usize::from(!op.is_identity);
                self_count + children.iter().map(Self::op_count).sum::<usize>()
            }
        }
    }

    /// Total cost summed once per node across the tree with overflow & domain checking.
    pub fn total_cost(&self) -> Result<u64, OpError> {
        match self {
            Self::Leaf(_) => Ok(0),
            Self::Node { op, children } => {
                if op.cost > MAX_OP_COST {
                    return Err(OpError::new(
                        RefusalCode::InvalidRational,
                        format!(
                            "operation '{}' cost {} exceeds representable domain {}",
                            op.op_id, op.cost, MAX_OP_COST
                        ),
                    ));
                }
                let mut acc = op.cost;
                for ch in children {
                    let sub = ch.total_cost()?;
                    acc = acc.checked_add(sub).filter(|&s| s <= MAX_OP_COST).ok_or_else(|| {
                        OpError::new(
                            RefusalCode::InvalidRational,
                            "tree total_cost exceeds representable i64 domain",
                        )
                    })?;
                }
                Ok(acc)
            }
        }
    }

    /// Total number of `Node` vertices (including structural identity nodes).
    pub fn node_count(&self) -> usize {
        match self {
            Self::Leaf(_) => 0,
            Self::Node { children, .. } => 1 + children.iter().map(Self::node_count).sum::<usize>(),
        }
    }

    /// Collects references to all operations in post-order (children left-to-right, then root).
    pub fn post_order_ops(&self) -> Vec<&OperadOp> {
        let mut out = Vec::new();
        self.collect_post_order_ops(&mut out);
        out
    }

    fn collect_post_order_ops<'a>(&'a self, out: &mut Vec<&'a OperadOp>) {
        if let Self::Node { op, children } = self {
            for ch in children {
                ch.collect_post_order_ops(out);
            }
            out.push(op);
        }
    }

    /// Collects references to all operations in pre-order (root, then children left-to-right).
    pub fn pre_order_ops(&self) -> Vec<&OperadOp> {
        let mut out = Vec::new();
        self.collect_pre_order_ops(&mut out);
        out
    }

    fn collect_pre_order_ops<'a>(&'a self, out: &mut Vec<&'a OperadOp>) {
        if let Self::Node { op, children } = self {
            out.push(op);
            for ch in children {
                ch.collect_pre_order_ops(out);
            }
        }
    }

    /// Merges all `Terms` across every node in the tree.
    pub fn merged_terms(&self) -> Terms {
        let mut acc = Terms::default();
        for op in self.post_order_ops() {
            acc = acc.merge(&op.terms);
        }
        acc
    }

    /// Eliminates structural identity nodes (`op.is_identity == true`) while keeping
    /// any non-identity operation intact (even if its `op_id` starts with `"id_"`).
    pub fn normalize(&self) -> Self {
        match self {
            Self::Leaf(c) => Self::Leaf(*c),
            Self::Node { op, children } => {
                let norm_children: Vec<Self> = children.iter().map(Self::normalize).collect();
                if op.is_identity && norm_children.len() == 1 {
                    norm_children
                        .into_iter()
                        .next()
                        .unwrap_or(Self::Leaf(op.output))
                } else {
                    Self::Node {
                        op: op.clone(),
                        children: norm_children,
                    }
                }
            }
        }
    }

    /// Canonical wire JSON matching Python `pfp_operads.planar.PlanarTree.to_dict()`.
    pub fn to_wire_json(&self) -> JsonValue {
        let mut map = BTreeMap::new();
        match self {
            Self::Leaf(c) => {
                map.insert(
                    "colour".to_string(),
                    JsonValue::Str(c.as_str().to_string()),
                );
                map.insert("kind".to_string(), JsonValue::Str("leaf".to_string()));
            }
            Self::Node { op, children } => {
                map.insert(
                    "children".to_string(),
                    JsonValue::Array(children.iter().map(Self::to_wire_json).collect()),
                );
                map.insert(
                    "inputs".to_string(),
                    JsonValue::Array(
                        op.inputs
                            .iter()
                            .map(|c| JsonValue::Str(c.as_str().to_string()))
                            .collect(),
                    ),
                );
                map.insert("is_identity".to_string(), JsonValue::Bool(op.is_identity));
                map.insert("kind".to_string(), JsonValue::Str("node".to_string()));
                map.insert("op_id".to_string(), JsonValue::Str(op.op_id.clone()));
                map.insert(
                    "output".to_string(),
                    JsonValue::Str(op.output.as_str().to_string()),
                );
            }
        }
        JsonValue::Object(map)
    }

    /// Canonical compact sorted-key ASCII JSON string matching Python `tree_canonical_json`.
    pub fn canonical_json(&self) -> String {
        self.to_wire_json().to_canonical_json_ascii()
    }

    /// Content-addressed SHA-256 digest of the canonical wire JSON.
    pub fn tree_digest(&self) -> String {
        sha256_hex(self.canonical_json().as_bytes())
    }
}

/// Validates arity, colour typing, and structural operation invariants recursively.
pub fn validate_tree(tree: &PlanarTree) -> Result<(), OpError> {
    match tree {
        PlanarTree::Leaf(_) => Ok(()),
        PlanarTree::Node { op, children } => {
            op.validate()?;
            if children.len() != op.inputs.len() {
                return Err(OpError::new(
                    RefusalCode::ArityMismatch,
                    format!(
                        "op '{}' expects {} children, got {}",
                        op.op_id,
                        op.inputs.len(),
                        children.len()
                    ),
                ));
            }
            for (idx, (child, expected)) in children.iter().zip(op.inputs.iter()).enumerate() {
                validate_tree(child)?;
                let actual = child.output_colour();
                if actual != *expected {
                    return Err(OpError::new(
                        RefusalCode::ColourMismatch,
                        format!(
                            "op '{}' slot {} expects {}, got {}",
                            op.op_id, idx, expected, actual
                        ),
                    ));
                }
            }
            Ok(())
        }
    }
}

/// Partial operadic composition `tree o_{leaf_index} subtree`.
///
/// Replaces the 0-based `leaf_index`-th open leaf (counted left-to-right) of `tree`
/// with `subtree`, checking type compatibility and preserving planar order.
pub fn compose_at(
    tree: &PlanarTree,
    leaf_index: usize,
    subtree: &PlanarTree,
) -> Result<PlanarTree, OpError> {
    validate_tree(tree)?;
    validate_tree(subtree)?;
    let leaves = tree.leaves();
    if leaf_index >= leaves.len() {
        return Err(OpError::new(
            RefusalCode::SlotOutOfRange,
            format!(
                "leaf index {} out of bounds for tree with {} open leaves",
                leaf_index,
                leaves.len()
            ),
        ));
    }
    let expected = leaves[leaf_index];
    let actual = subtree.output_colour();
    if actual != expected {
        return Err(OpError::new(
            RefusalCode::ColourMismatch,
            format!(
                "cannot graft subtree outputting {} into leaf slot {} expecting {}",
                actual, leaf_index, expected
            ),
        ));
    }
    let (composed, remaining) = graft_recursive(tree, leaf_index, subtree);
    debug_assert_eq!(remaining, 0);
    validate_tree(&composed)?;
    Ok(composed)
}

fn graft_recursive(
    tree: &PlanarTree,
    offset: usize,
    subtree: &PlanarTree,
) -> (PlanarTree, usize) {
    match tree {
        PlanarTree::Leaf(_) => {
            debug_assert_eq!(offset, 0);
            (subtree.clone(), 0)
        }
        PlanarTree::Node { op, children } => {
            let mut rem = offset;
            let mut replaced = false;
            let mut new_children = Vec::with_capacity(children.len());
            for ch in children {
                let ch_arity = ch.arity();
                if !replaced && rem < ch_arity {
                    let (grafted, _) = graft_recursive(ch, rem, subtree);
                    new_children.push(grafted);
                    replaced = true;
                } else {
                    if !replaced {
                        rem -= ch_arity;
                    }
                    new_children.push(ch.clone());
                }
            }
            (
                PlanarTree::Node {
                    op: op.clone(),
                    children: new_children,
                },
                0,
            )
        }
    }
}

/// Evaluates a validated `PlanarTree` against an ordered sequence of leaf values
/// (one atomic value per open leaf, left-to-right), preserving repeated-colour
/// distinctions and evaluating structural identity nodes as exact no-ops.
pub fn eval_tree<V, F>(
    tree: &PlanarTree,
    leaf_values: &[V],
    eval_op: &mut F,
) -> Result<V, OpError>
where
    V: Clone,
    F: FnMut(&OperadOp, &[V]) -> Result<V, OpError>,
{
    validate_tree(tree)?;
    let _ = tree.total_cost()?;
    let expected = tree.arity();
    if leaf_values.len() != expected {
        return Err(OpError::new(
            RefusalCode::ArityMismatch,
            format!(
                "tree expects {} ordered leaf values, got {}",
                expected,
                leaf_values.len()
            ),
        ));
    }
    let mut cursor = 0usize;
    let out = eval_recursive(tree, leaf_values, &mut cursor, eval_op)?;
    debug_assert_eq!(cursor, expected);
    Ok(out)
}

fn eval_recursive<V, F>(
    tree: &PlanarTree,
    leaf_values: &[V],
    cursor: &mut usize,
    eval_op: &mut F,
) -> Result<V, OpError>
where
    V: Clone,
    F: FnMut(&OperadOp, &[V]) -> Result<V, OpError>,
{
    match tree {
        PlanarTree::Leaf(_) => {
            let v = leaf_values[*cursor].clone();
            *cursor += 1;
            Ok(v)
        }
        PlanarTree::Node { op, children } => {
            let mut arg_vals = Vec::with_capacity(children.len());
            for ch in children {
                arg_vals.push(eval_recursive(ch, leaf_values, cursor, eval_op)?);
            }
            if op.is_identity {
                return Ok(arg_vals
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| unreachable!()));
            }
            eval_op(op, &arg_vals)
        }
    }
}

/// Evaluates a tree and accumulates exact rational residual change ONCE per
/// non-identity node (fixing the legacy double-addition defect).
pub fn eval_tree_with_residual<V, F>(
    tree: &PlanarTree,
    leaf_values: &[V],
    eval_op: &mut F,
) -> Result<(V, Ratio), OpError>
where
    V: Clone,
    F: FnMut(&OperadOp, &[V]) -> Result<(V, Ratio), OpError>,
{
    validate_tree(tree)?;
    let _ = tree.total_cost()?;
    let expected = tree.arity();
    if leaf_values.len() != expected {
        return Err(OpError::new(
            RefusalCode::ArityMismatch,
            format!(
                "tree expects {} ordered leaf values, got {}",
                expected,
                leaf_values.len()
            ),
        ));
    }
    let mut cursor = 0usize;
    let mut total_delta = Ratio::ZERO;
    let out = eval_residual_recursive(tree, leaf_values, &mut cursor, &mut total_delta, eval_op)?;
    Ok((out, total_delta))
}

fn eval_residual_recursive<V, F>(
    tree: &PlanarTree,
    leaf_values: &[V],
    cursor: &mut usize,
    total_delta: &mut Ratio,
    eval_op: &mut F,
) -> Result<V, OpError>
where
    V: Clone,
    F: FnMut(&OperadOp, &[V]) -> Result<(V, Ratio), OpError>,
{
    match tree {
        PlanarTree::Leaf(_) => {
            let v = leaf_values[*cursor].clone();
            *cursor += 1;
            Ok(v)
        }
        PlanarTree::Node { op, children } => {
            let mut arg_vals = Vec::with_capacity(children.len());
            for ch in children {
                arg_vals.push(eval_residual_recursive(
                    ch,
                    leaf_values,
                    cursor,
                    total_delta,
                    eval_op,
                )?);
            }
            if op.is_identity {
                return Ok(arg_vals
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| unreachable!()));
            }
            let (val, delta) = eval_op(op, &arg_vals)?;
            *total_delta = total_delta.checked_add(delta).map_err(|e| {
                OpError::new(RefusalCode::InvalidRational, format!("residual overflow: {e}"))
            })?;
            Ok(val)
        }
    }
}
