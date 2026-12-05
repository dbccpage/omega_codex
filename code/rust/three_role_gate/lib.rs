//! Three-role provenance gate: fail-closed check of (proposer, evaluator, authorizer).
//! AuthorityEffect: None.
//!
//! Scope fence: the gate checks the shape of a provenance packet and the separation of three
//! role bindings. It does not evaluate the claim, compute a defect or promote anything; an
//! admitted packet says only that the authorizer may act under the root it named. The observer
//! strings in the fixture are copies of the empirical-presheaf evaluator's constants, compared
//! as text; the gate is not connected to that evaluator.
//!
//! The packet is the WDP authority packet read on its provenance fields (WDP-CH15-D01): a claim,
//! a scope, three role bindings, the declared observer (WDP-CH10-D01: kernel, admissibility,
//! norm, terminal rule, layer) and the authority root the authorizer appeals to. Distinct
//! identifiers do not ensure independent actors, so each binding also names its principal, and
//! two bindings on one principal are not distinct.
//!
//! Fail-closed discipline: a missing field, an empty identifier, a non-string value or an
//! unknown policy is a typed refusal, never a default. The sentence "I verified this and certify
//! it", read as a packet, binds all three roles to one principal and is rejected on three counts.
//!
//! Replaces the Python module `three_role_gate.py` (removed); `tests/gate.rs` ports its test
//! suite. JSON object keys are always strings, so the Python non-string-key refusal has no
//! counterpart here; every other refusal is kept with the same reason and detail text.

use serde_json::{Map, Value};
use std::collections::BTreeSet;

pub mod action;
pub mod omitted_edge;

pub const AUTHORITY_EFFECT: &str = "None";
pub const OBSERVER_COMPONENTS: [&str; 5] = ["kernel", "admissibility", "norm", "terminal", "layer"];
pub const PACKET_FIELDS: [&str; 8] = [
    "claim_id",
    "scope",
    "proposer",
    "evaluator",
    "authorizer",
    "observer",
    "authority_root",
    "policy",
];
pub const BINDING_FIELDS: [&str; 2] = ["identifier", "principal"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Proposer,
    Evaluator,
    Authorizer,
}

impl Role {
    pub fn as_str(self) -> &'static str {
        match self {
            Role::Proposer => "proposer",
            Role::Evaluator => "evaluator",
            Role::Authorizer => "authorizer",
        }
    }
}

/// Declared by the regime, not derived from the evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RolePolicy {
    PairwiseDistinct,
    SelfAttestedPermitted,
}

impl RolePolicy {
    pub fn as_str(self) -> &'static str {
        match self {
            RolePolicy::PairwiseDistinct => "pairwise_distinct",
            RolePolicy::SelfAttestedPermitted => "self_attested_permitted",
        }
    }
    pub fn parse(text: &str) -> Option<Self> {
        [
            RolePolicy::PairwiseDistinct,
            RolePolicy::SelfAttestedPermitted,
        ]
        .into_iter()
        .find(|p| p.as_str() == text)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerdictCode {
    AdmittedForAuthorization,
    SelfAttested,
    Rejected,
}

impl VerdictCode {
    pub fn as_str(self) -> &'static str {
        match self {
            VerdictCode::AdmittedForAuthorization => "ADMITTED_FOR_AUTHORIZATION",
            VerdictCode::SelfAttested => "SELF_ATTESTED",
            VerdictCode::Rejected => "REJECTED",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefusalReason {
    MalformedPacket,
    MissingField,
    UnknownField,
    EmptyIdentifier,
    UnknownPolicy,
    UndeclaredObserver,
    SelfAuthorization,
    EvaluatorIsProposer,
    EvaluatorIsAuthorizer,
    SharedPrincipal,
    ScopeMismatch,
    UnadmittedRoot,
}

impl RefusalReason {
    pub const ALL: [RefusalReason; 12] = [
        RefusalReason::MalformedPacket,
        RefusalReason::MissingField,
        RefusalReason::UnknownField,
        RefusalReason::EmptyIdentifier,
        RefusalReason::UnknownPolicy,
        RefusalReason::UndeclaredObserver,
        RefusalReason::SelfAuthorization,
        RefusalReason::EvaluatorIsProposer,
        RefusalReason::EvaluatorIsAuthorizer,
        RefusalReason::SharedPrincipal,
        RefusalReason::ScopeMismatch,
        RefusalReason::UnadmittedRoot,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            RefusalReason::MalformedPacket => "MALFORMED_PACKET",
            RefusalReason::MissingField => "MISSING_FIELD",
            RefusalReason::UnknownField => "UNKNOWN_FIELD",
            RefusalReason::EmptyIdentifier => "EMPTY_IDENTIFIER",
            RefusalReason::UnknownPolicy => "UNKNOWN_POLICY",
            RefusalReason::UndeclaredObserver => "UNDECLARED_OBSERVER",
            RefusalReason::SelfAuthorization => "SELF_AUTHORIZATION",
            RefusalReason::EvaluatorIsProposer => "EVALUATOR_IS_PROPOSER",
            RefusalReason::EvaluatorIsAuthorizer => "EVALUATOR_IS_AUTHORIZER",
            RefusalReason::SharedPrincipal => "SHARED_PRINCIPAL",
            RefusalReason::ScopeMismatch => "SCOPE_MISMATCH",
            RefusalReason::UnadmittedRoot => "UNADMITTED_ROOT",
        }
    }
}

/// A packet that cannot be read as a provenance packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PacketShapeError {
    pub reason: RefusalReason,
    pub detail: String,
}

pub type Shape<T> = Result<T, PacketShapeError>;

fn refuse<T>(reason: RefusalReason, detail: impl Into<String>) -> Shape<T> {
    Err(PacketShapeError {
        reason,
        detail: detail.into(),
    })
}

fn blank(s: &str) -> bool {
    s.trim().is_empty()
}

fn require_str(payload: &Map<String, Value>, field: &str, place: &str) -> Shape<String> {
    match payload.get(field) {
        None => refuse(RefusalReason::MissingField, format!("{place}.{field}")),
        Some(Value::String(s)) if blank(s) => {
            refuse(RefusalReason::EmptyIdentifier, format!("{place}.{field}"))
        }
        Some(Value::String(s)) => Ok(s.clone()),
        Some(_) => refuse(
            RefusalReason::MalformedPacket,
            format!("{place}.{field} is not a string"),
        ),
    }
}

fn require_mapping<'a>(
    payload: &'a Map<String, Value>,
    field: &str,
    place: &str,
) -> Shape<&'a Map<String, Value>> {
    match payload.get(field) {
        None => refuse(RefusalReason::MissingField, format!("{place}.{field}")),
        Some(Value::Object(m)) => Ok(m),
        Some(_) => refuse(
            RefusalReason::MalformedPacket,
            format!("{place}.{field} is not a mapping"),
        ),
    }
}

fn reject_unknown(payload: &Map<String, Value>, allowed: &[&str], place: &str) -> Shape<()> {
    let unknown: BTreeSet<&str> = payload
        .keys()
        .map(String::as_str)
        .filter(|k| !allowed.contains(k))
        .collect();
    if !unknown.is_empty() {
        let names: Vec<&str> = unknown.into_iter().collect();
        return refuse(
            RefusalReason::UnknownField,
            format!("{place}: {}", names.join(", ")),
        );
    }
    Ok(())
}

/// A role, the identifier that signed, and the principal behind it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoleBinding {
    pub role: Role,
    pub identifier: String,
    pub principal: String,
}

impl RoleBinding {
    pub fn new(role: Role, identifier: &str, principal: &str) -> Shape<Self> {
        for (field, value) in BINDING_FIELDS.iter().zip([identifier, principal]) {
            if blank(value) {
                return refuse(
                    RefusalReason::EmptyIdentifier,
                    format!("{}.{field}", role.as_str()),
                );
            }
        }
        Ok(RoleBinding {
            role,
            identifier: identifier.to_string(),
            principal: principal.to_string(),
        })
    }

    pub fn from_mapping(role: Role, payload: &Map<String, Value>) -> Shape<Self> {
        reject_unknown(payload, &BINDING_FIELDS, role.as_str())?;
        let identifier = require_str(payload, "identifier", role.as_str())?;
        let principal = require_str(payload, "principal", role.as_str())?;
        RoleBinding::new(role, &identifier, &principal)
    }
}

/// The five observer components of WDP-CH10-D01, all declared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObserverDeclaration {
    pub kernel: String,
    pub admissibility: String,
    pub norm: String,
    pub terminal: String,
    pub layer: String,
}

impl ObserverDeclaration {
    pub fn new(
        kernel: &str,
        admissibility: &str,
        norm: &str,
        terminal: &str,
        layer: &str,
    ) -> Shape<Self> {
        let values = [kernel, admissibility, norm, terminal, layer];
        if let Some(i) = values.iter().position(|v| blank(v)) {
            return refuse(RefusalReason::UndeclaredObserver, OBSERVER_COMPONENTS[i]);
        }
        let [kernel, admissibility, norm, terminal, layer] = values.map(str::to_string);
        Ok(ObserverDeclaration {
            kernel,
            admissibility,
            norm,
            terminal,
            layer,
        })
    }

    pub fn from_mapping(payload: &Map<String, Value>) -> Shape<Self> {
        reject_unknown(payload, &OBSERVER_COMPONENTS, "observer")?;
        if let Some(missing) = OBSERVER_COMPONENTS
            .iter()
            .find(|c| !payload.contains_key(**c))
        {
            return refuse(RefusalReason::UndeclaredObserver, *missing);
        }
        let mut values = Vec::with_capacity(5);
        for component in OBSERVER_COMPONENTS {
            match &payload[component] {
                Value::String(s) if !blank(s) => values.push(s.as_str()),
                _ => return refuse(RefusalReason::UndeclaredObserver, component),
            }
        }
        ObserverDeclaration::new(values[0], values[1], values[2], values[3], values[4])
    }
}

/// The provenance fields of an authority packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenancePacket {
    pub claim_id: String,
    pub scope: String,
    pub proposer: RoleBinding,
    pub evaluator: RoleBinding,
    pub authorizer: RoleBinding,
    pub observer: ObserverDeclaration,
    pub authority_root: String,
    pub policy: RolePolicy,
}

impl ProvenancePacket {
    /// Checked constructor: each binding sits in its own slot and every identifier is nonempty.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        claim_id: &str,
        scope: &str,
        proposer: RoleBinding,
        evaluator: RoleBinding,
        authorizer: RoleBinding,
        observer: ObserverDeclaration,
        authority_root: &str,
        policy: RolePolicy,
    ) -> Shape<Self> {
        let slots = [
            ("proposer", &proposer, Role::Proposer),
            ("evaluator", &evaluator, Role::Evaluator),
            ("authorizer", &authorizer, Role::Authorizer),
        ];
        for (name, binding, role) in slots {
            if binding.role != role {
                return refuse(RefusalReason::MalformedPacket, format!("{name} binding"));
            }
        }
        for (field, value) in [
            ("claim_id", claim_id),
            ("scope", scope),
            ("authority_root", authority_root),
        ] {
            if blank(value) {
                return refuse(RefusalReason::EmptyIdentifier, field);
            }
        }
        Ok(ProvenancePacket {
            claim_id: claim_id.to_string(),
            scope: scope.to_string(),
            proposer,
            evaluator,
            authorizer,
            observer,
            authority_root: authority_root.to_string(),
            policy,
        })
    }

    /// Strict reading: every field present, typed, and nonempty.
    pub fn from_value(payload: &Value) -> Shape<Self> {
        let Value::Object(payload) = payload else {
            return refuse(RefusalReason::MalformedPacket, "packet is not a mapping");
        };
        reject_unknown(payload, &PACKET_FIELDS, "packet")?;
        let policy_text = require_str(payload, "policy", "packet")?;
        let Some(policy) = RolePolicy::parse(&policy_text) else {
            return refuse(RefusalReason::UnknownPolicy, policy_text);
        };
        let claim_id = require_str(payload, "claim_id", "packet")?;
        let scope = require_str(payload, "scope", "packet")?;
        let proposer = RoleBinding::from_mapping(
            Role::Proposer,
            require_mapping(payload, "proposer", "packet")?,
        )?;
        let evaluator = RoleBinding::from_mapping(
            Role::Evaluator,
            require_mapping(payload, "evaluator", "packet")?,
        )?;
        let authorizer = RoleBinding::from_mapping(
            Role::Authorizer,
            require_mapping(payload, "authorizer", "packet")?,
        )?;
        let observer =
            ObserverDeclaration::from_mapping(require_mapping(payload, "observer", "packet")?)?;
        let authority_root = require_str(payload, "authority_root", "packet")?;
        ProvenancePacket::new(
            &claim_id,
            &scope,
            proposer,
            evaluator,
            authorizer,
            observer,
            &authority_root,
            policy,
        )
    }

    pub fn bindings(&self) -> [&RoleBinding; 3] {
        [&self.proposer, &self.evaluator, &self.authorizer]
    }
}

/// The gate's answer. `authority_effect` is always "None".
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GateVerdict {
    pub code: VerdictCode,
    pub reasons: Vec<RefusalReason>,
    pub detail: String,
    pub authority_effect: &'static str,
}

impl GateVerdict {
    /// Checked constructor: no authority effect, a rejection names a reason, nothing else does.
    pub fn new(
        code: VerdictCode,
        reasons: Vec<RefusalReason>,
        detail: &str,
        authority_effect: &'static str,
    ) -> Result<Self, &'static str> {
        if authority_effect != AUTHORITY_EFFECT {
            return Err("a gate verdict carries no authority effect");
        }
        if code == VerdictCode::Rejected && reasons.is_empty() {
            return Err("a rejection names at least one reason");
        }
        if code != VerdictCode::Rejected && !reasons.is_empty() {
            return Err("an admitted or self-attested verdict names no refusal");
        }
        Ok(GateVerdict {
            code,
            reasons,
            detail: detail.to_string(),
            authority_effect,
        })
    }

    fn made(code: VerdictCode, reasons: Vec<RefusalReason>, detail: &str) -> Self {
        GateVerdict {
            code,
            reasons,
            detail: detail.to_string(),
            authority_effect: AUTHORITY_EFFECT,
        }
    }

    pub fn admitted(&self) -> bool {
        self.code == VerdictCode::AdmittedForAuthorization
    }
}

/// Checks packets against a scope and a set of admitted authority roots.
#[derive(Clone, Debug)]
pub struct ThreeRoleGate {
    scope: String,
    admitted_roots: BTreeSet<String>,
}

impl ThreeRoleGate {
    pub fn new(scope: &str, admitted_roots: &[&str]) -> Result<Self, &'static str> {
        if blank(scope) {
            return Err("the gate's scope must be a nonempty string");
        }
        if admitted_roots.is_empty() {
            return Err("the gate needs a nonempty set of admitted roots");
        }
        if admitted_roots.iter().any(|r| blank(r)) {
            return Err("every admitted root is a nonempty string");
        }
        Ok(ThreeRoleGate {
            scope: scope.to_string(),
            admitted_roots: admitted_roots.iter().map(|r| r.to_string()).collect(),
        })
    }

    pub fn scope(&self) -> &str {
        &self.scope
    }

    pub fn admitted_roots(&self) -> &BTreeSet<String> {
        &self.admitted_roots
    }

    /// The pairwise-distinctness failures of the three bindings, in a fixed order.
    pub fn separation_failures(packet: &ProvenancePacket) -> Vec<RefusalReason> {
        let [proposer, evaluator, authorizer] = packet.bindings();
        let mut failures = Vec::new();
        if proposer.identifier == authorizer.identifier {
            failures.push(RefusalReason::SelfAuthorization);
        }
        if evaluator.identifier == proposer.identifier {
            failures.push(RefusalReason::EvaluatorIsProposer);
        }
        if evaluator.identifier == authorizer.identifier {
            failures.push(RefusalReason::EvaluatorIsAuthorizer);
        }
        let b = packet.bindings();
        let pairs = [(b[0], b[1]), (b[0], b[2]), (b[1], b[2])];
        if pairs
            .iter()
            .any(|(x, y)| x.identifier != y.identifier && x.principal == y.principal)
        {
            failures.push(RefusalReason::SharedPrincipal);
        }
        failures
    }

    pub fn evaluate(&self, packet: &ProvenancePacket) -> GateVerdict {
        let mut reasons = Vec::new();
        if packet.scope != self.scope {
            reasons.push(RefusalReason::ScopeMismatch);
        }
        if !self.admitted_roots.contains(&packet.authority_root) {
            reasons.push(RefusalReason::UnadmittedRoot);
        }
        let separation = Self::separation_failures(packet);
        if !separation.is_empty() && packet.policy == RolePolicy::PairwiseDistinct {
            reasons.extend(separation.iter().copied());
        }
        if !reasons.is_empty() {
            return GateVerdict::made(VerdictCode::Rejected, reasons, &packet.claim_id);
        }
        if !separation.is_empty() {
            let detail = format!(
                "{}: separation not required by {}; valid only under that regime and scope",
                packet.claim_id,
                packet.policy.as_str()
            );
            return GateVerdict::made(VerdictCode::SelfAttested, Vec::new(), &detail);
        }
        GateVerdict::made(
            VerdictCode::AdmittedForAuthorization,
            Vec::new(),
            &packet.claim_id,
        )
    }

    /// Read and evaluate; a packet that cannot be read is a rejection.
    pub fn evaluate_value(&self, payload: &Value) -> GateVerdict {
        match ProvenancePacket::from_value(payload) {
            Ok(packet) => self.evaluate(&packet),
            Err(e) => GateVerdict::made(VerdictCode::Rejected, vec![e.reason], &e.detail),
        }
    }
}
