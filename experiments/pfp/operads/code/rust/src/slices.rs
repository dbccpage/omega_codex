//! Capability slice confinement (`AgentSlice`) and the four swarm wings.
//!
//! Least-privilege confinement is a permission check over operadic trees:
//! composing operations whose required capabilities lie inside a slice keeps
//! the resulting tree confined within that slice.
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::fmt;

use crate::colours::{Colour, OpError, RefusalCode};
use crate::planar::{OperadOp, PlanarTree};

/// The four canonical swarm wings (`008_oeop/levels/README.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SwarmWing {
    Techne,
    Panepistimion,
    Ooutwire,
    Thanatos,
}

impl SwarmWing {
    pub const ALL: [Self; 4] = [
        Self::Techne,
        Self::Panepistimion,
        Self::Ooutwire,
        Self::Thanatos,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Techne => "Techne",
            Self::Panepistimion => "Panepistimion",
            Self::Ooutwire => "Ooutwire",
            Self::Thanatos => "Thanatos",
        }
    }

    pub fn parse(s: &str) -> Result<Self, OpError> {
        match s {
            "Techne" | "TECHNE" | "techne" => Ok(Self::Techne),
            "Panepistimion" | "PANEPISTIMION" | "panepistimion" => Ok(Self::Panepistimion),
            "Ooutwire" | "OOUTWIRE" | "ooutwire" => Ok(Self::Ooutwire),
            "Thanatos" | "THANATOS" | "thanatos" => Ok(Self::Thanatos),
            other => Err(OpError::new(
                RefusalCode::SliceViolation,
                format!("unknown swarm wing '{other}'"),
            )),
        }
    }
}

impl fmt::Display for SwarmWing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Least-privilege capability slice partitioning operations and colours for an agent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgentSlice {
    pub agent_id: String,
    pub wing: SwarmWing,
    pub licensed_ops: BTreeSet<String>,
    pub allowed_inputs: BTreeSet<Colour>,
    pub allowed_outputs: BTreeSet<Colour>,
    pub allow_identity: bool,
}

impl AgentSlice {
    pub fn new(
        agent_id: impl Into<String>,
        wing: SwarmWing,
        licensed_ops: impl IntoIterator<Item = String>,
        allowed_inputs: impl IntoIterator<Item = Colour>,
        allowed_outputs: impl IntoIterator<Item = Colour>,
    ) -> Self {
        Self {
            agent_id: agent_id.into(),
            wing,
            licensed_ops: licensed_ops.into_iter().collect(),
            allowed_inputs: allowed_inputs.into_iter().collect(),
            allowed_outputs: allowed_outputs.into_iter().collect(),
            allow_identity: true,
        }
    }

    /// Checks whether a single `OperadOp` is permitted inside this `AgentSlice`.
    pub fn check_op(&self, op: &OperadOp) -> Result<(), OpError> {
        op.validate()?;
        if op.is_identity {
            if !self.allow_identity {
                return Err(OpError::new(
                    RefusalCode::SliceViolation,
                    format!(
                        "slice '{}' disallows identity op '{}'",
                        self.agent_id, op.op_id
                    ),
                ));
            }
            if !self.allowed_inputs.contains(&op.output)
                && !self.allowed_outputs.contains(&op.output)
            {
                return Err(OpError::new(
                    RefusalCode::SliceViolation,
                    format!(
                        "identity colour '{}' outside slice '{}'",
                        op.output, self.agent_id
                    ),
                ));
            }
            return Ok(());
        }

        if op.capability_slice != self.wing {
            return Err(OpError::new(
                RefusalCode::SliceViolation,
                format!(
                    "op '{}' belongs to wing '{}' but slice '{}' is restricted to '{}'",
                    op.op_id, op.capability_slice, self.agent_id, self.wing
                ),
            ));
        }

        if !self.licensed_ops.contains(&op.op_id) {
            return Err(OpError::new(
                RefusalCode::SliceViolation,
                format!(
                    "op '{}' is not licensed in slice '{}'",
                    op.op_id, self.agent_id
                ),
            ));
        }

        for input_colour in &op.inputs {
            if !self.allowed_inputs.contains(input_colour) {
                return Err(OpError::new(
                    RefusalCode::SliceViolation,
                    format!(
                        "op '{}' requires input colour '{}' not allowed in slice '{}'",
                        op.op_id, input_colour, self.agent_id
                    ),
                ));
            }
        }

        if !self.allowed_outputs.contains(&op.output) {
            return Err(OpError::new(
                RefusalCode::SliceViolation,
                format!(
                    "op '{}' produces output colour '{}' not allowed in slice '{}'",
                    op.op_id, op.output, self.agent_id
                ),
            ));
        }

        Ok(())
    }

    /// Checks that every node and open leaf in a composed `PlanarTree` stays confined
    /// inside this `AgentSlice`.
    pub fn check_tree(&self, tree: &PlanarTree) -> Result<(), OpError> {
        crate::planar::validate_tree(tree)?;
        self.check_tree_recursive(tree)
    }

    fn check_tree_recursive(&self, tree: &PlanarTree) -> Result<(), OpError> {
        match tree {
            PlanarTree::Leaf(colour) => {
                if !self.allowed_inputs.contains(colour) && !self.allowed_outputs.contains(colour) {
                    return Err(OpError::new(
                        RefusalCode::SliceViolation,
                        format!(
                            "leaf colour '{}' outside slice '{}'",
                            colour, self.agent_id
                        ),
                    ));
                }
                Ok(())
            }
            PlanarTree::Node { op, children } => {
                self.check_op(op)?;
                for child in children {
                    self.check_tree_recursive(child)?;
                }
                Ok(())
            }
        }
    }
}
