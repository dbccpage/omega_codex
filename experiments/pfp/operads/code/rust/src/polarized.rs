//! Polarized operad `(O^+, O^-)`, anti-op detectors, fail-closed gating,
//! and exact rational somatic decay.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use crate::colours::{OpError, Polarity, RefusalCode};
use crate::planar::{validate_tree, OperadOp, PlanarTree};
use crate::ratio::Ratio;
use crate::receipt::AUTHORITY_EFFECT_NONE;

/// Graft site where an interrogative anti-op (`O^-`) attaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GraftSite {
    Vertex,
    Edge { seam_index: usize },
    Tree,
}

/// Deterministic detector outcome returned by an anti-op check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AntiOpVerdict {
    Cleared,
    Fired { reason: String },
    Unavailable { reason: String },
}

/// An interrogative anti-op / epistemic antibody in `O^-`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AntiOp {
    pub anti_op_id: String,
    pub target_op_id: Option<String>,
    pub slot: Option<usize>,
    pub site: GraftSite,
    pub weight: Ratio,
    pub decay_factor: Ratio,
    pub protected: bool,
}

impl AntiOp {
    pub fn new(
        anti_op_id: impl Into<String>,
        target_op_id: Option<String>,
        slot: Option<usize>,
        site: GraftSite,
        weight: Ratio,
        decay_factor: Ratio,
        protected: bool,
    ) -> Result<Self, OpError> {
        let id = anti_op_id.into();
        if id.trim().is_empty() {
            return Err(OpError::new(
                RefusalCode::EmptyOpId,
                "anti_op_id must be non-empty",
            ));
        }
        if weight < Ratio::ZERO || weight > Ratio::ONE {
            return Err(OpError::new(
                RefusalCode::InvalidRational,
                format!("anti-op weight must lie in [0, 1], got {weight}"),
            ));
        }
        if decay_factor < Ratio::ZERO || decay_factor > Ratio::ONE {
            return Err(OpError::new(
                RefusalCode::InvalidRational,
                format!("anti-op decay_factor must lie in [0, 1], got {decay_factor}"),
            ));
        }
        Ok(Self {
            anti_op_id: id,
            target_op_id,
            slot,
            site,
            weight,
            decay_factor,
            protected,
        })
    }

    /// Computes exact rational somatic decay `weight * decay_factor^steps` (zero floats).
    pub fn decayed_weight(&self, steps: u32) -> Result<Ratio, OpError> {
        somatic_decay(self.weight, self.decay_factor, steps)
    }
}

/// Exact rational somatic decay `weight * decay_factor^steps`.
///
/// Refuses weights or decay factors outside `[0, 1]` and overflows.
pub fn somatic_decay(weight: Ratio, decay_factor: Ratio, steps: u32) -> Result<Ratio, OpError> {
    if weight < Ratio::ZERO || weight > Ratio::ONE {
        return Err(OpError::new(
            RefusalCode::InvalidRational,
            format!("somatic weight must lie in [0, 1], got {weight}"),
        ));
    }
    if decay_factor < Ratio::ZERO || decay_factor > Ratio::ONE {
        return Err(OpError::new(
            RefusalCode::InvalidRational,
            format!("decay_factor must lie in [0, 1], got {decay_factor}"),
        ));
    }
    let factor = decay_factor.checked_pow(steps).map_err(|e| {
        OpError::new(
            RefusalCode::InvalidRational,
            format!("somatic decay exponent overflow: {e}"),
        )
    })?;
    weight.checked_mul(factor).map_err(|e| {
        OpError::new(
            RefusalCode::InvalidRational,
            format!("somatic decay multiplication overflow: {e}"),
        )
    })
}

/// Report emitted when every applicable anti-op clears a tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GateReport {
    pub cleared_anti_ops: Vec<String>,
    pub authority_effect: &'static str,
}

/// Polarized operad `(O^+, O^-)` separating constructive operations from
/// interrogative anti-op detectors with fail-closed gating.
#[derive(Debug, Clone, Default)]
pub struct PolarizedOperad {
    positive_ops: BTreeMap<String, OperadOp>,
    negative_ops: Vec<AntiOp>,
}

impl PolarizedOperad {
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a constructive (`O^+`) operation. Refuses `Minus` polarity ops.
    pub fn register_positive(&mut self, op: OperadOp) -> Result<(), OpError> {
        op.validate()?;
        if op.polarity != Polarity::Plus {
            return Err(OpError::new(
                RefusalCode::PolarityBlocked,
                format!(
                    "cannot register MINUS polarity op '{}' into constructive O^+",
                    op.op_id
                ),
            ));
        }
        self.positive_ops.insert(op.op_id.clone(), op);
        Ok(())
    }

    /// Registers an interrogative (`O^-`) anti-op guard.
    pub fn register_anti_op(&mut self, anti_op: AntiOp) -> Result<(), OpError> {
        if let Some(target_id) = &anti_op.target_op_id {
            if let Some(target) = self.positive_ops.get(target_id) {
                if let Some(slot) = anti_op.slot {
                    if slot >= target.arity() {
                        return Err(OpError::new(
                            RefusalCode::GuardSlotInvalid,
                            format!(
                                "anti-op '{}' targets slot {} on '{}' of arity {}",
                                anti_op.anti_op_id,
                                slot,
                                target.op_id,
                                target.arity()
                            ),
                        ));
                    }
                }
            }
        }
        self.negative_ops.push(anti_op);
        Ok(())
    }

    pub fn positive_ops(&self) -> Vec<OperadOp> {
        self.positive_ops.values().cloned().collect()
    }

    pub fn anti_ops(&self) -> &[AntiOp] {
        &self.negative_ops
    }

    /// Preflight checks all registered anti-op slots against registered constructive ops.
    pub fn validate_guards(&self) -> Result<(), OpError> {
        for anti in &self.negative_ops {
            if let Some(target_id) = &anti.target_op_id {
                if let Some(target) = self.positive_ops.get(target_id) {
                    if let Some(slot) = anti.slot {
                        if slot >= target.arity() {
                            return Err(OpError::new(
                                RefusalCode::GuardSlotInvalid,
                                format!(
                                    "anti-op '{}' slot {} out of bounds for '{}' (arity {})",
                                    anti.anti_op_id,
                                    slot,
                                    target.op_id,
                                    target.arity()
                                ),
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Fail-closed polarized gating of a `PlanarTree`.
    ///
    /// - Validates tree typing and guard slots before running any detector.
    /// - Refuses if any node in the tree has `Polarity::Minus`.
    /// - Runs every applicable `AntiOp`; if any fires or is unavailable, fails closed
    ///   with `PolarityBlocked` or `DetectorUnavailable` (zero false-pass admission).
    pub fn gate_tree<D>(
        &self,
        tree: &PlanarTree,
        detector: &mut D,
    ) -> Result<GateReport, OpError>
    where
        D: FnMut(&AntiOp, &PlanarTree) -> AntiOpVerdict,
    {
        validate_tree(tree)?;
        self.validate_guards()?;

        let tree_ops = tree.post_order_ops();
        for op in &tree_ops {
            if op.polarity == Polarity::Minus {
                return Err(OpError::new(
                    RefusalCode::PolarityBlocked,
                    format!("tree contains MINUS polarity op '{}'", op.op_id),
                ));
            }
        }

        // Check guard slots against every op present in the tree.
        for anti in &self.negative_ops {
            if let (Some(target_id), Some(slot)) = (&anti.target_op_id, anti.slot) {
                for op in &tree_ops {
                    if &op.op_id == target_id && slot >= op.arity() {
                        return Err(OpError::new(
                            RefusalCode::GuardSlotInvalid,
                            format!(
                                "anti-op '{}' slot {} out of bounds for '{}' (arity {})",
                                anti.anti_op_id,
                                slot,
                                op.op_id,
                                op.arity()
                            ),
                        ));
                    }
                }
            }
        }

        let mut cleared = Vec::new();
        for anti in &self.negative_ops {
            let applicable = match &anti.target_op_id {
                None => true,
                Some(target_id) => tree_ops.iter().any(|op| &op.op_id == target_id),
            };
            if !applicable {
                continue;
            }
            match detector(anti, tree) {
                AntiOpVerdict::Cleared => cleared.push(anti.anti_op_id.clone()),
                AntiOpVerdict::Fired { reason } => {
                    return Err(OpError::new(
                        RefusalCode::PolarityBlocked,
                        format!("anti-op '{}' fired: {}", anti.anti_op_id, reason),
                    ));
                }
                AntiOpVerdict::Unavailable { reason } => {
                    return Err(OpError::new(
                        RefusalCode::DetectorUnavailable,
                        format!("anti-op '{}' unavailable: {}", anti.anti_op_id, reason),
                    ));
                }
            }
        }

        cleared.sort();
        Ok(GateReport {
            cleared_anti_ops: cleared,
            authority_effect: AUTHORITY_EFFECT_NONE,
        })
    }
}
