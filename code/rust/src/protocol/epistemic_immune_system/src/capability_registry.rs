//! One capability registry for checkers, judges, verifiers, host actions and
//! external tools or MCP servers (ticket ENV-02, plan
//! `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/capability_registry.md`; C20, C21, C22, N11, N12, N16, N26).
//!
//! The registry is configuration. Admitting a capability never authorizes
//! its result, and nothing here raises a tier, a scope or an integrity label.
//! It is signed as an `omega-capability-registry/v1` DSSE envelope (ENV-01)
//! by a held Ed25519 key named in the operator trust policy (decision DX1).
//! The signing key lives outside every seat, model and step process (C20):
//! this crate holds verifiers only, plus the `test-only/` signer of ENV-03.
//! AuthorityEffect: None.

use crate::authenticated::{public_key, Purpose, TrustPolicy, TrustedKey};
use crate::Refusal;
use ed25519_dalek::{Signature, Verifier};
use engine_kernel::receipt_envelope::{
    self, DigestSet, DsseSigner, DsseVerifier, Envelope, EnvelopeRefusal, Predicate,
    ResourceDescriptor, Statement, VerifiedReceipt, CANON_DIGEST_NAME, RAW_SHA256,
};
use engine_types::execution_record::CapabilityRef;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};

/// The predicate type of a signed registry.
pub const REGISTRY_PREDICATE: &str = "omega-capability-registry/v1";
/// The schema named inside the registry predicate.
pub const REGISTRY_SCHEMA: &str = "omega.capability_registry.v1";
/// Refusal code when a tool's listing no longer matches its approved digest
/// (N16). Spelled as the ticket spells it.
pub const DIGEST_MISMATCH: &str = "capability_digest_mismatch";

/// What kind of capability an entry names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum CapabilityKind {
    Checker,
    Judge,
    Verifier,
    HostAction,
    Tool,
}

/// Reversibility tier (C27), shared with the execution record (EXE-01).
/// The tier comes only from this registry (N12).
pub use engine_types::execution_record::Tier;

/// The four chained roles of the layout policy (C22).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Role {
    Evidence,
    Evaluation,
    Authorization,
    Application,
}

const ROLE_ORDER: [Role; 4] = [
    Role::Evidence,
    Role::Evaluation,
    Role::Authorization,
    Role::Application,
];

/// A tool as a server lists it (`tools/list`). These five members, and only
/// these, enter the capability digest (N16).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolListing {
    pub name: String,
    pub description: String,
    pub input_schema: Value,
    pub output_schema: Option<Value>,
    pub annotations: Option<Value>,
}

/// One registry entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapabilityEntry {
    /// `server_id/tool` for a tool; the checker, judge or verifier id otherwise.
    pub capability_id: String,
    pub kind: CapabilityKind,
    pub source_revision: String,
    /// `omegaCanonJcsUtf16v1_sha256:<hex>` over the approved description.
    pub capability_digest: String,
    pub tier: Tier,
    pub scopes: Vec<String>,
    /// predicateTypes this capability may sign (C21); empty if it signs nothing.
    pub predicate_types: Vec<String>,
    /// The signing key id and Ed25519 public key, when it signs envelopes.
    pub signer_key_id: Option<String>,
    pub public_key_hex: Option<String>,
    /// Per-run call cap (N11); the integer ledger enforces it (WH-13).
    pub max_calls_per_run: u64,
    pub not_before: u64,
    pub not_after: u64,
    pub revoked: bool,
}

impl CapabilityEntry {
    /// What an intent row copies from this entry (N43, EXE-01).
    pub fn capability_ref(&self) -> CapabilityRef {
        CapabilityRef {
            capability_id: self.capability_id.clone(),
            capability_digest: self.capability_digest.clone(),
            tier: self.tier,
        }
    }
}

/// Which predicateType each role carries and which capability must sign it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LayoutRule {
    pub role: Role,
    pub predicate_type: String,
    pub signer_capability_id: String,
}

/// The registry: versioned, entries sorted by id, unique.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Registry {
    pub schema: String,
    pub version: u64,
    pub entries: Vec<CapabilityEntry>,
    pub layout: Vec<LayoutRule>,
}

fn refuse(code: &str, detail: impl Into<String>) -> Refusal {
    Refusal::new(code, detail)
}

fn envelope_refusal(r: EnvelopeRefusal) -> Refusal {
    Refusal::new(r.code, r.detail)
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// Canonical `omega.canon.jcs-utf16.v1` bytes of a JSON value.
fn canonical(value: &Value) -> Result<Vec<u8>, Refusal> {
    let bytes =
        serde_json::to_vec(value).map_err(|e| refuse("CAPABILITY_ENCODING", e.to_string()))?;
    Predicate::from_json_bytes(&bytes)
        .and_then(|p| p.canonical_bytes())
        .map_err(envelope_refusal)
}

/// The N16 digest over `{name, description, inputSchema, outputSchema,
/// annotations}`; an absent optional member is left out, never nulled.
pub fn capability_digest(listing: &ToolListing) -> Result<String, Refusal> {
    let mut object = Map::new();
    object.insert("name".into(), Value::from(listing.name.clone()));
    object.insert(
        "description".into(),
        Value::from(listing.description.clone()),
    );
    object.insert("inputSchema".into(), listing.input_schema.clone());
    if let Some(schema) = &listing.output_schema {
        object.insert("outputSchema".into(), schema.clone());
    }
    if let Some(annotations) = &listing.annotations {
        object.insert("annotations".into(), annotations.clone());
    }
    let bytes = canonical(&Value::Object(object))?;
    Ok(format!("{CANON_DIGEST_NAME}:{}", sha256_hex(&bytes)))
}

fn hint(listing: &ToolListing, name: &str) -> Option<bool> {
    listing.annotations.as_ref()?.get(name)?.as_bool()
}

/// The tier a tool registers at (N12). Annotations can only make it stricter:
/// `destructiveHint: true` raises it to IRREVERSIBLE, `readOnlyHint` is never
/// read. With no declared tier an open-world tool (`openWorldHint` true or
/// absent, the MCP default) is IRREVERSIBLE; a closed-world tool with no
/// declared tier is refused (C27: an undeclared tier is refused).
pub fn tool_tier(listing: &ToolListing, declared: Option<Tier>) -> Result<Tier, Refusal> {
    let open_world = hint(listing, "openWorldHint").unwrap_or(true);
    let mut tier = match declared {
        Some(tier) => tier,
        None if open_world => Tier::Irreversible,
        None => return Err(refuse("CAPABILITY_TIER_UNDECLARED", listing.name.clone())),
    };
    if hint(listing, "destructiveHint") == Some(true) {
        tier = tier.max(Tier::Irreversible);
    }
    Ok(tier)
}

fn is_identifier(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'/' | b':'))
}

/// The `server_id/tool` namespace of a tool capability.
pub fn tool_id(server_id: &str, tool: &str) -> Result<String, Refusal> {
    if !is_identifier(server_id)
        || server_id.contains('/')
        || !is_identifier(tool)
        || tool.contains('/')
    {
        return Err(refuse(
            "CAPABILITY_ID",
            "server_id and tool must be slash-free identifiers",
        ));
    }
    Ok(format!("{server_id}/{tool}"))
}

impl Registry {
    pub fn new(
        version: u64,
        entries: Vec<CapabilityEntry>,
        layout: Vec<LayoutRule>,
    ) -> Result<Self, Refusal> {
        let registry = Self {
            schema: REGISTRY_SCHEMA.into(),
            version,
            entries,
            layout,
        };
        registry.validate()?;
        Ok(registry)
    }

    /// Shape checks: sorted unique ids, digest names, key pairs, windows, and
    /// a layout whose signers exist and may sign the role's predicate type.
    pub fn validate(&self) -> Result<(), Refusal> {
        if self.schema != REGISTRY_SCHEMA {
            return Err(refuse("CAPABILITY_REGISTRY_SCHEMA", self.schema.clone()));
        }
        for pair in self.entries.windows(2) {
            if pair[0].capability_id >= pair[1].capability_id {
                return Err(refuse(
                    "CAPABILITY_REGISTRY_ORDER",
                    "entries must be sorted by unique capability_id",
                ));
            }
        }
        for entry in &self.entries {
            let id = &entry.capability_id;
            if !is_identifier(id) || entry.source_revision.is_empty() {
                return Err(refuse("CAPABILITY_ID", id.clone()));
            }
            if entry.kind == CapabilityKind::Tool && id.matches('/').count() != 1 {
                return Err(refuse(
                    "CAPABILITY_ID",
                    format!("{id}: a tool id is server_id/tool"),
                ));
            }
            let digest_ok = entry
                .capability_digest
                .strip_prefix(CANON_DIGEST_NAME)
                .and_then(|rest| rest.strip_prefix(':'))
                .is_some_and(|hex| {
                    hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                });
            if !digest_ok {
                return Err(refuse("CAPABILITY_DIGEST_NAME", id.clone()));
            }
            if entry.not_before >= entry.not_after {
                return Err(refuse("CAPABILITY_WINDOW", id.clone()));
            }
            if entry.signer_key_id.is_some() != entry.public_key_hex.is_some() {
                return Err(refuse(
                    "CAPABILITY_SIGNER",
                    format!("{id}: key id and public key go together"),
                ));
            }
            if entry.signer_key_id.is_none() && !entry.predicate_types.is_empty() {
                return Err(refuse(
                    "CAPABILITY_SIGNER",
                    format!("{id}: predicate types need a signer"),
                ));
            }
        }
        let mut roles = std::collections::BTreeSet::new();
        for rule in &self.layout {
            if !roles.insert(rule.role) {
                return Err(refuse(
                    "CAPABILITY_LAYOUT",
                    format!("{:?} appears twice", rule.role),
                ));
            }
            let signer = self.entry(&rule.signer_capability_id).ok_or_else(|| {
                refuse(
                    "CAPABILITY_LAYOUT",
                    format!("{} is not registered", rule.signer_capability_id),
                )
            })?;
            if !signer.predicate_types.contains(&rule.predicate_type) {
                return Err(refuse(
                    "CAPABILITY_LAYOUT",
                    format!(
                        "{} may not sign {}",
                        rule.signer_capability_id, rule.predicate_type
                    ),
                ));
            }
        }
        Ok(())
    }

    pub fn entry(&self, id: &str) -> Option<&CapabilityEntry> {
        self.entries
            .binary_search_by(|e| e.capability_id.as_str().cmp(id))
            .ok()
            .map(|i| &self.entries[i])
    }

    /// Canonical bytes of the whole registry.
    pub fn canonical_bytes(&self) -> Result<Vec<u8>, Refusal> {
        let value =
            serde_json::to_value(self).map_err(|e| refuse("CAPABILITY_ENCODING", e.to_string()))?;
        canonical(&value)
    }

    /// The set digest pinned in every receipt that relies on this registry.
    pub fn set_digest(&self) -> Result<String, Refusal> {
        Ok(format!(
            "{CANON_DIGEST_NAME}:{}",
            sha256_hex(&self.canonical_bytes()?)
        ))
    }

    /// Admit `id` as a `kind` capability at host time `now` (seconds).
    pub fn admit(
        &self,
        id: &str,
        kind: CapabilityKind,
        now: u64,
    ) -> Result<&CapabilityEntry, Refusal> {
        let entry = self
            .entry(id)
            .ok_or_else(|| refuse("CAPABILITY_UNKNOWN", id.to_owned()))?;
        if entry.revoked {
            return Err(refuse("CAPABILITY_REVOKED", id.to_owned()));
        }
        if now < entry.not_before || now >= entry.not_after {
            return Err(refuse("CAPABILITY_EXPIRED", id.to_owned()));
        }
        if entry.kind != kind {
            return Err(refuse(
                "CAPABILITY_KIND",
                format!("{id} is {:?}, not {kind:?}", entry.kind),
            ));
        }
        Ok(entry)
    }

    /// Check a fresh `tools/list` entry, as on every listing and every
    /// `ttlMs` expiry (N16). A changed description, schema or annotation is
    /// `capability_digest_mismatch` and needs re-approval.
    pub fn check_listing(
        &self,
        server_id: &str,
        listing: &ToolListing,
        now: u64,
    ) -> Result<&CapabilityEntry, Refusal> {
        let id = tool_id(server_id, &listing.name)?;
        let entry = self.admit(&id, CapabilityKind::Tool, now)?;
        let observed = capability_digest(listing)?;
        if observed != entry.capability_digest {
            return Err(refuse(
                DIGEST_MISMATCH,
                format!(
                    "{id}: approved {}, listed {observed}",
                    entry.capability_digest
                ),
            ));
        }
        Ok(entry)
    }

    /// Revocation is a registry operation (N26): a new version with the entry
    /// revoked. Every run that loads the new version refuses the id.
    pub fn revoke(&self, id: &str) -> Result<Self, Refusal> {
        let mut next = self.clone();
        let index = next
            .entries
            .iter()
            .position(|e| e.capability_id == id)
            .ok_or_else(|| refuse("CAPABILITY_UNKNOWN", id.to_owned()))?;
        next.entries[index].revoked = true;
        next.version = self
            .version
            .checked_add(1)
            .ok_or_else(|| refuse("CAPABILITY_REGISTRY_VERSION", "version overflow"))?;
        next.validate()?;
        Ok(next)
    }

    /// The layout rule for `role`.
    pub fn layout_rule(&self, role: Role) -> Option<&LayoutRule> {
        self.layout.iter().find(|r| r.role == role)
    }
}

/// When a cached `tools/list` must be checked again (N16).
pub fn listing_due(last_checked_ms: u64, now_ms: u64, ttl_ms: u64) -> bool {
    now_ms < last_checked_ms || now_ms - last_checked_ms >= ttl_ms
}

/// Seal a registry with `signer`. The subject is the registry's canonical
/// bytes; the predicate is the registry itself.
pub fn seal_registry(registry: &Registry, signer: &dyn DsseSigner) -> Result<Envelope, Refusal> {
    registry.validate()?;
    let bytes = registry.canonical_bytes()?;
    let subject = ResourceDescriptor::new(
        format!("capability-registry/v{}", registry.version),
        DigestSet::of(CANON_DIGEST_NAME, &bytes).map_err(envelope_refusal)?,
    );
    let predicate = Predicate::from_json_bytes(&bytes).map_err(envelope_refusal)?;
    let statement =
        Statement::new(vec![subject], REGISTRY_PREDICATE, predicate).map_err(envelope_refusal)?;
    receipt_envelope::seal(&statement, signer).map_err(envelope_refusal)
}

/// A registry that verified under the operator trust policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedRegistry {
    pub registry: Registry,
    pub set_digest: String,
    pub receipt: VerifiedReceipt,
}

struct TrustPolicyVerifier<'a> {
    policy: &'a TrustPolicy,
    now: u64,
}

fn inner(code: &'static str, detail: &str) -> EnvelopeRefusal {
    EnvelopeRefusal {
        code,
        detail: detail.into(),
    }
}

fn parse_key(public_hex: &str) -> Result<ed25519_dalek::VerifyingKey, EnvelopeRefusal> {
    let raw: [u8; 32] = hex::decode(public_hex)
        .ok()
        .and_then(|b| b.try_into().ok())
        .ok_or_else(|| inner("CAPABILITY_BAD_KEY", "public key is not 32 bytes of hex"))?;
    ed25519_dalek::VerifyingKey::from_bytes(&raw)
        .map_err(|_| inner("CAPABILITY_BAD_KEY", "public key is not a curve point"))
}

fn verify_ed25519(
    key: &ed25519_dalek::VerifyingKey,
    pae: &[u8],
    signature: &[u8],
) -> Result<(), EnvelopeRefusal> {
    let signature = Signature::from_slice(signature)
        .map_err(|_| inner("CAPABILITY_BAD_SIGNATURE", "signature is not 64 bytes"))?;
    key.verify(pae, &signature)
        .map_err(|_| inner("CAPABILITY_BAD_SIGNATURE", "signature does not verify"))
}

impl TrustPolicyVerifier<'_> {
    fn key(&self, keyid: &str) -> Result<&TrustedKey, EnvelopeRefusal> {
        let mut matches = self.policy.keys.iter().filter(|k| k.key_id == keyid);
        let key = matches.next().ok_or_else(|| {
            inner(
                "CAPABILITY_REGISTRY_UNKNOWN_KEY",
                "key id is not in the trust policy",
            )
        })?;
        if matches.next().is_some() {
            return Err(inner(
                "CAPABILITY_REGISTRY_AMBIGUOUS_KEY",
                "key id names more than one policy key",
            ));
        }
        if key.revoked {
            return Err(inner("CAPABILITY_REGISTRY_KEY_REVOKED", "key is revoked"));
        }
        if self.now < key.not_before || self.now >= key.not_after {
            return Err(inner(
                "CAPABILITY_REGISTRY_KEY_EXPIRED",
                "key is outside its validity window",
            ));
        }
        if !key.purposes.contains(&Purpose::Admission)
            || !key.scopes.iter().any(|s| s == REGISTRY_PREDICATE)
        {
            return Err(inner(
                "CAPABILITY_REGISTRY_SCOPE",
                "key is not admitted for omega-capability-registry/v1",
            ));
        }
        Ok(key)
    }
}

impl DsseVerifier for TrustPolicyVerifier<'_> {
    fn verify(&self, keyid: &str, pae: &[u8], signature: &[u8]) -> Result<(), EnvelopeRefusal> {
        let key = self.key(keyid)?;
        let public = public_key(key).map_err(|r| inner("CAPABILITY_BAD_KEY", &r.message))?;
        verify_ed25519(&public, pae, signature)
    }
}

/// Verify registry envelope bytes under `policy` at host time `now`.
pub fn verify_registry(
    envelope_bytes: &[u8],
    policy: &TrustPolicy,
    now: u64,
) -> Result<VerifiedRegistry, Refusal> {
    policy.validate()?;
    let receipt = receipt_envelope::verify(envelope_bytes, &TrustPolicyVerifier { policy, now })
        .map_err(envelope_refusal)?;
    if receipt.statement.predicate_type() != REGISTRY_PREDICATE {
        return Err(refuse(
            "CAPABILITY_REGISTRY_PREDICATE",
            "not an omega-capability-registry/v1 statement",
        ));
    }
    let bytes = receipt
        .statement
        .predicate()
        .canonical_bytes()
        .map_err(envelope_refusal)?;
    let registry: Registry = serde_json::from_slice(&bytes)
        .map_err(|e| refuse("CAPABILITY_REGISTRY_SHAPE", e.to_string()))?;
    registry.validate()?;
    let subject_ok = receipt
        .statement
        .subjects()
        .iter()
        .any(|s| s.digest.get(CANON_DIGEST_NAME) == Some(sha256_hex(&bytes).as_str()));
    if !subject_ok {
        return Err(refuse(
            "CAPABILITY_REGISTRY_SUBJECT",
            "subject digest does not name the registry bytes",
        ));
    }
    let set_digest = registry.set_digest()?;
    Ok(VerifiedRegistry {
        registry,
        set_digest,
        receipt,
    })
}

/// Verifies envelopes against the signer named by the layout rule for one
/// role, and no other key.
struct LayoutVerifier<'a> {
    signer: &'a CapabilityEntry,
}

impl DsseVerifier for LayoutVerifier<'_> {
    fn verify(&self, keyid: &str, pae: &[u8], signature: &[u8]) -> Result<(), EnvelopeRefusal> {
        let (Some(expected), Some(public)) =
            (&self.signer.signer_key_id, &self.signer.public_key_hex)
        else {
            return Err(inner(
                "CAPABILITY_LAYOUT_SIGNER",
                "the role's signer holds no key",
            ));
        };
        if keyid != expected {
            return Err(inner(
                "CAPABILITY_LAYOUT_SIGNER",
                "envelope is not signed by the role's signer",
            ));
        }
        verify_ed25519(&parse_key(public)?, pae, signature)
    }
}

impl VerifiedRegistry {
    /// Verify one envelope in the layout (C22): its predicateType is the
    /// role's, its only signer is the role's capability, and that capability
    /// is admitted at `now`.
    pub fn verify_role(
        &self,
        role: Role,
        envelope_bytes: &[u8],
        now: u64,
    ) -> Result<VerifiedReceipt, Refusal> {
        let rule = self
            .registry
            .layout_rule(role)
            .ok_or_else(|| refuse("CAPABILITY_LAYOUT", format!("no layout rule for {role:?}")))?;
        let signer = self
            .registry
            .entry(&rule.signer_capability_id)
            .ok_or_else(|| {
                refuse(
                    "CAPABILITY_LAYOUT",
                    format!("{} is not registered", rule.signer_capability_id),
                )
            })?;
        self.registry
            .admit(&signer.capability_id, signer.kind, now)?;
        let receipt = receipt_envelope::verify(envelope_bytes, &LayoutVerifier { signer })
            .map_err(envelope_refusal)?;
        if receipt.statement.predicate_type() != rule.predicate_type {
            return Err(refuse(
                "CAPABILITY_LAYOUT_PREDICATE",
                format!(
                    "{role:?} expects {}, got {}",
                    rule.predicate_type,
                    receipt.statement.predicate_type()
                ),
            ));
        }
        Ok(receipt)
    }

    /// Verify a chain in role order. Each envelope after the first must name
    /// the previous envelope's custody digest (`sha256` of its bytes) among
    /// its subjects.
    pub fn verify_chain(
        &self,
        chain: &[(Role, &[u8])],
        now: u64,
    ) -> Result<Vec<VerifiedReceipt>, Refusal> {
        let mut out: Vec<VerifiedReceipt> = Vec::new();
        for (index, (role, bytes)) in chain.iter().enumerate() {
            if ROLE_ORDER.get(index) != Some(role) {
                return Err(refuse(
                    "CAPABILITY_LAYOUT_ORDER",
                    format!("position {index} is {role:?}"),
                ));
            }
            let receipt = self.verify_role(*role, bytes, now)?;
            if let Some(previous) = out.last() {
                let link = previous
                    .link(receipt_envelope::IdentityKind::Custody)
                    .digest;
                let want = link
                    .strip_prefix(&format!("{RAW_SHA256}:"))
                    .unwrap_or_default()
                    .to_owned();
                let named = receipt
                    .statement
                    .subjects()
                    .iter()
                    .any(|s| s.digest.get(RAW_SHA256) == Some(want.as_str()));
                if !named {
                    return Err(refuse(
                        "CAPABILITY_LAYOUT_CHAIN",
                        format!("{role:?} does not name the previous envelope's digest"),
                    ));
                }
            }
            out.push(receipt);
        }
        Ok(out)
    }
}
