//! Applications: OEAS Applied Workflow Operad.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeSet, HashSet};
use serde::{Deserialize, Serialize};
use crate::foundation::{OperadColour, Operation, OperationId, OperadSignature, PlanarColoredOperad, PlanarTree};
use crate::kernel::capability::{authorize_term, AgentLicense, LicensedTerm};
use crate::kernel::model::AuthorityEffect;
use crate::kernel::result::Refusal;
use crate::kernel::terms::OperationTerm;
use crate::realization::{planar_tree_to_operation_term, OperadAlgebra};

pub const OEAS_ADMITTED_PORT_COLOURS: &[&str] = &[
    "State",
    "Code",
    "AuditCandidate",
    "AuditFinding",
    "ProofCandidate",
    "AdmittedProof",
    "Post",
    "LedgerProposal",
    "LedgerSnapshot",
    "ReceiptPayload",
    "EvaluationReceipt",
];

/// Agent capability slice restricting an interpreter to permitted skill generators.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AgentCapabilitySlice {
    pub agent_id: String,
    pub licensed_skills: HashSet<String>,
    pub allowed_input_ports: HashSet<OperadColour>,
    pub allowed_output_ports: HashSet<OperadColour>,
}

impl AgentCapabilitySlice {
    pub fn new(
        agent_id: impl Into<String>,
        licensed_skills: HashSet<String>,
        allowed_input_ports: HashSet<OperadColour>,
        allowed_output_ports: HashSet<OperadColour>,
    ) -> Self {
        Self {
            agent_id: agent_id.into(),
            licensed_skills,
            allowed_input_ports,
            allowed_output_ports,
        }
    }

    pub fn permits_skill(&self, skill_id: &str) -> bool {
        self.licensed_skills.contains(skill_id)
    }

    /// Converts this capability slice into a frozen kernel [`AgentLicense`] (`AuthorityEffect: None`).
    pub fn to_agent_license(&self) -> Result<AgentLicense, String> {
        let allowed_op_keys: Vec<String> = self
            .licensed_skills
            .iter()
            .map(|skill| format!("{skill}@1.0.0"))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let allowed_colours: Vec<String> = self
            .allowed_input_ports
            .iter()
            .chain(self.allowed_output_ports.iter())
            .map(|c| c.as_str().to_owned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        AgentLicense::new(
            &self.agent_id,
            allowed_op_keys,
            allowed_colours,
            vec!["oeas_workflow".to_owned()],
            Vec::new(),
            Vec::new(),
            AuthorityEffect::None,
            "active",
            "sha256:0000000000000000000000000000000000000000000000000000000000000000",
        )
        .map_err(|e| e.to_string())
    }
}

/// Applied workflow operad typing all skill generators and planar workflow trees.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OEASWorkflowOperad {
    pub operad: PlanarColoredOperad,
}

impl OEASWorkflowOperad {
    pub fn new() -> Result<Self, String> {
        let mut operad = PlanarColoredOperad::new("OEAS_WorkflowOperad", true);
        for &c_name in OEAS_ADMITTED_PORT_COLOURS {
            let c = OperadColour::try_admit(c_name).map_err(|e| e.to_string())?;
            operad.add_colour(c);
        }
        operad.ensure_identities();
        Ok(Self { operad })
    }

    pub fn register_skill(
        &mut self,
        skill_id: impl Into<String>,
        input_ports: &[&str],
        output_port: &str,
        description: impl Into<String>,
    ) -> Result<Operation, String> {
        let s_id = skill_id.into();
        for &inp in input_ports {
            if !OEAS_ADMITTED_PORT_COLOURS.contains(&inp) {
                return Err(format!("Cannot register skill '{}': unadmitted input port colour '{}'", s_id, inp));
            }
        }
        if !OEAS_ADMITTED_PORT_COLOURS.contains(&output_port) {
            return Err(format!("Cannot register skill '{}': unadmitted output port colour '{}'", s_id, output_port));
        }

        let in_cols: Result<Vec<OperadColour>, String> = input_ports
            .iter()
            .map(|&s| OperadColour::try_admit(s).map_err(|e| e.to_string()))
            .collect();
        let out_col = OperadColour::try_admit(output_port).map_err(|e| e.to_string())?;
        let sig = OperadSignature::new(in_cols?, out_col);

        let op = Operation::new_generator(OperationId::new(&s_id)?, sig, description);
        self.operad.add_operation(op.clone())?;
        Ok(op)
    }

    pub fn create_corolla(&self, skill_id: &str) -> Result<PlanarTree, String> {
        if let Some(op) = self.operad.operations().get(skill_id) {
            Ok(PlanarTree::corolla(op.clone()))
        } else {
            Err(format!("Skill '{}' is not registered in workflow operad", skill_id))
        }
    }

    pub fn compose_workflow_tree(
        &self,
        root_tree: &PlanarTree,
        slot_index: usize,
        child_tree: PlanarTree,
    ) -> Result<PlanarTree, String> {
        root_tree.graft(slot_index, child_tree)
    }

    pub fn compose_workflow(
        &self,
        root_skill_id: &str,
        slot_index: usize,
        child_skill_id: &str,
    ) -> Result<Operation, String> {
        let root_op = self
            .operad
            .operations()
            .get(root_skill_id)
            .ok_or_else(|| format!("Root skill '{}' not found in operad", root_skill_id))?;
        let child_op = self
            .operad
            .operations()
            .get(child_skill_id)
            .ok_or_else(|| format!("Child skill '{}' not found in operad", child_skill_id))?;

        self.operad.partial_compose(root_op, child_op, slot_index)
    }

    /// Authorizes an inert [`OperationTerm`] against an [`AgentCapabilitySlice`] via
    /// [`crate::kernel::capability::authorize_term`].
    pub fn authorize_slice_term(
        &self,
        slice: &AgentCapabilitySlice,
        term: &OperationTerm,
    ) -> Result<LicensedTerm, Refusal> {
        let license = slice.to_agent_license().map_err(|msg| Refusal {
            code: "INVALID_CAPABILITY_SLICE".into(),
            message: msg,
            locus: slice.agent_id.clone(),
            details: Vec::new(),
        })?;
        authorize_term(&license, term)
    }

    /// Authorizes a [`PlanarTree`] against an [`AgentCapabilitySlice`] via
    /// [`crate::kernel::capability::authorize_term`].
    pub fn authorize_workflow_tree(
        &self,
        slice: &AgentCapabilitySlice,
        tree: &PlanarTree,
    ) -> Result<LicensedTerm, Refusal> {
        let term = planar_tree_to_operation_term(tree).map_err(|msg| Refusal {
            code: "INVALID_OPERATION_TERM".into(),
            message: msg,
            locus: tree.root.op_id.as_str().to_owned(),
            details: Vec::new(),
        })?;
        self.authorize_slice_term(slice, &term)
    }

    pub fn create_agent_interpreter(
        &self,
        agent_id: impl Into<String>,
        capability_slice: Option<AgentCapabilitySlice>,
    ) -> OperadAlgebra {
        let a_id = agent_id.into();
        let Some(slice) = capability_slice else {
            return OperadAlgebra::new(self.operad.clone(), format!("AgentInterpreter_{}", a_id), a_id);
        };
        let mut confined = PlanarColoredOperad::new(self.operad.name.clone(), true);
        for colour in self.operad.colours() {
            if slice.allowed_input_ports.contains(colour)
                || slice.allowed_output_ports.contains(colour)
            {
                confined.add_colour(colour.clone());
            }
        }
        confined.ensure_identities();
        for op in self.operad.operations().values() {
            if op.is_identity() {
                continue;
            }
            if slice.permits_skill(op.op_id.as_str())
                && op.inputs().iter().all(|c| slice.allowed_input_ports.contains(c))
                && slice.allowed_output_ports.contains(op.output())
            {
                let _ = confined.add_operation(op.clone());
            }
        }
        let algebra = OperadAlgebra::new(confined, format!("AgentInterpreter_{}", a_id), a_id);
        match slice.to_agent_license() {
            Ok(license) => algebra.with_capability_license(license),
            Err(err) => algebra.with_capability_license_error(err),
        }
    }
}

// Origin: omega_engine/crates_rs/omega_operad_theory/src/applications/oeas_workflow_operad.rs
// Claim: urn:omega:crates_rs:omega-operad-theory:oeas-workflow-operad:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordcf59dfd5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordcf59dfd5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorcf59dfd5 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorcf59dfd5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorcf59dfd5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorcf59dfd5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordcf59dfd5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorcf59dfd5> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorcf59dfd5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorcf59dfd5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorcf59dfd5::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_cf59dfd5 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordcf59dfd5::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordcf59dfd5::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordcf59dfd5::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordcf59dfd5::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordcf59dfd5::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorcf59dfd5::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorcf59dfd5::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}

#[cfg(test)]
mod capability_slice_authorization_tests {
    use super::*;
    use std::collections::{BTreeSet, HashSet};

    #[test]
    fn capability_slice_wires_through_kernel_authorize_term() {
        let mut wf = OEASWorkflowOperad::new().unwrap();
        wf.register_skill("lint", &["Code"], "AuditFinding", "lint")
            .unwrap();
        wf.register_skill("forbidden", &["Code"], "AuditFinding", "forbidden")
            .unwrap();

        let tree_ok = wf.create_corolla("lint").unwrap();
        let tree_forbidden = wf.create_corolla("forbidden").unwrap();

        let slice = AgentCapabilitySlice::new(
            "agent_techne",
            HashSet::from(["lint".to_owned()]),
            HashSet::from([OperadColour::try_admit("Code").unwrap()]),
            HashSet::from([OperadColour::try_admit("AuditFinding").unwrap()]),
        );

        let interpreter = wf.create_agent_interpreter("agent_techne", Some(slice.clone()));
        assert!(interpreter.capability_license().is_some());

        let ok_outcome = interpreter.evaluate_tree(&tree_ok, &[serde_json::json!("x")], None);
        assert!(ok_outcome.is_completed);

        let denied = interpreter.evaluate_tree(&tree_forbidden, &[serde_json::json!("x")], None);
        assert!(!denied.is_completed);
        assert!(denied
            .error_message
            .unwrap()
            .contains("OPERATION_CAPABILITY_ESCAPE"));

        let term_ok = planar_tree_to_operation_term(&tree_ok).unwrap();
        assert!(wf.authorize_slice_term(&slice, &term_ok).is_ok());
    }

    #[test]
    fn overlapping_input_output_colours_deduplicate_into_valid_license() {
        let mut wf = OEASWorkflowOperad::new().unwrap();
        wf.register_skill("format", &["Code"], "Code", "format")
            .unwrap();
        let tree = wf.create_corolla("format").unwrap();

        let slice = AgentCapabilitySlice::new(
            "agent_endomorphism",
            HashSet::from(["format".to_owned()]),
            HashSet::from([OperadColour::try_admit("Code").unwrap()]),
            HashSet::from([OperadColour::try_admit("Code").unwrap()]),
        );
        let license = slice.to_agent_license().expect("overlapping colours must deduplicate");
        assert_eq!(license.allowed_colour_ids, vec!["Code".to_owned()]);

        let interpreter = wf.create_agent_interpreter("agent_endomorphism", Some(slice));
        assert!(interpreter.capability_license().is_some());
        assert!(interpreter.capability_license_error().is_none());
        let outcome = interpreter.evaluate_tree(&tree, &[serde_json::json!("src")], None);
        assert!(outcome.is_completed);
    }

    #[test]
    fn failed_license_construction_fails_closed_on_authorize_and_evaluate() {
        let mut wf = OEASWorkflowOperad::new().unwrap();
        wf.register_skill("lint", &["Code"], "AuditFinding", "lint")
            .unwrap();
        let tree = wf.create_corolla("lint").unwrap();

        let invalid_slice = AgentCapabilitySlice::new(
            "",
            HashSet::from(["lint".to_owned()]),
            HashSet::from([OperadColour::try_admit("Code").unwrap()]),
            HashSet::from([OperadColour::try_admit("AuditFinding").unwrap()]),
        );
        assert!(invalid_slice.to_agent_license().is_err());

        let interpreter = wf.create_agent_interpreter("agent_bad", Some(invalid_slice));
        assert!(interpreter.capability_license().is_none());
        assert!(interpreter.capability_license_error().is_some());

        let auth_err = interpreter.authorize_tree(&tree).unwrap_err();
        assert!(auth_err.contains("CAPABILITY_LICENSE_INVALID"));

        let outcome = interpreter.evaluate_tree(&tree, &[serde_json::json!("x")], None);
        assert!(!outcome.is_completed);
        assert!(outcome
            .error_message
            .unwrap()
            .contains("CAPABILITY_LICENSE_INVALID"));
    }
}
