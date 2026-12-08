//! Receipt envelope: an in-toto Statement v1 carried in DSSE over the
//! canonical bytes (ticket ENV-01, plan `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/receipt_envelope.md`).
//!
//! The envelope says who signed which bytes. It says nothing about order or
//! completeness (that stays with `omega_replay` and the head pin outside the
//! bundle) and nothing about whether the answer is right.
//! Omega claims no in-toto, SLSA or RFC 8785 conformance. The envelope borrows
//! the statement shape. Its canonical profile is Omega's own `omega.canon.jcs-utf16.v1`, whose digest is
//! named [`CANON_DIGEST_NAME`] (decision DX14).
//!
//! Verification order (C11): the DSSE PAE signature, then `payloadType`, then
//! the strict byte admission of the payload (duplicate keys, BOM, decimals and
//! the rest refused), then re-encoding with byte equality (C10), and only then
//! field reads. AuthorityEffect: None.

use crate::jcs::{admit, Jcs, Limits};
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::fmt;

/// in-toto Statement v1 type URI.
pub const STATEMENT_TYPE: &str = "https://in-toto.io/Statement/v1";
/// DSSE payload type for an in-toto Statement.
pub const PAYLOAD_TYPE: &str = "application/vnd.in-toto+json";
/// DigestSet name for SHA-256 over `omega.canon.jcs-utf16.v1` bytes (DX14).
pub const CANON_DIGEST_NAME: &str = "omegaCanonJcsUtf16v1_sha256";
/// DigestSet name for SHA-256 over `omega.canon.py-sortkeys.v1` bytes (DX14).
pub const PY_SORTKEYS_DIGEST_NAME: &str = "omegaCanonPySortkeys1_sha256";
/// Plain SHA-256 over raw bytes, for subjects that are not canonical JSON.
pub const RAW_SHA256: &str = "sha256";
/// Omega-owned predicate types begin with this prefix.
pub const OMEGA_PREDICATE_PREFIX: &str = "omega-";

const DIGEST_NAMES: [&str; 3] = [CANON_DIGEST_NAME, PY_SORTKEYS_DIGEST_NAME, RAW_SHA256];
/// A digest whose hex text repeats with a period of at most this many
/// characters is a placeholder (`000…`, `aaa…`, `deadbeef…`). A real SHA-256
/// output has such a period with probability below 2^-220.
const PLACEHOLDER_PERIOD: usize = 8;

const LIMITS: Limits = Limits {
    max_bytes: 1 << 20,
    max_depth: 32,
    max_nodes: 65_536,
};

// A 1 MiB admitted payload expands to about 4/3 MiB in base64. The outer
// envelope has its own bounded allowance for signatures and wrapper fields.
const ENVELOPE_LIMITS: Limits = Limits {
    max_bytes: 2 << 20,
    ..LIMITS
};

/// A typed refusal. `code` is stable; `detail` is for people.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnvelopeRefusal {
    pub code: &'static str,
    pub detail: String,
}

impl EnvelopeRefusal {
    fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for EnvelopeRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for EnvelopeRefusal {}

type Result<T> = std::result::Result<T, EnvelopeRefusal>;

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn check_digest_value(name: &str, value: &str) -> Result<()> {
    if !DIGEST_NAMES.contains(&name) {
        return Err(EnvelopeRefusal::new(
            "UNKNOWN_DIGEST_ALGORITHM",
            format!("digest name {name:?} is not one of {DIGEST_NAMES:?}"),
        ));
    }
    if value.len() != 64
        || !value
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(EnvelopeRefusal::new(
            "MALFORMED_DIGEST",
            format!("{name} must be 64 lowercase hex digits"),
        ));
    }
    if value.bytes().all(|b| b == b'0') {
        return Err(EnvelopeRefusal::new(
            "ZERO_DIGEST",
            format!("{name} is all zeros"),
        ));
    }
    let bytes = value.as_bytes();
    if (1..=PLACEHOLDER_PERIOD).any(|p| bytes.iter().enumerate().all(|(i, b)| *b == bytes[i % p])) {
        return Err(EnvelopeRefusal::new(
            "PLACEHOLDER_DIGEST",
            format!("{name} repeats with a period of at most {PLACEHOLDER_PERIOD}"),
        ));
    }
    Ok(())
}

/// in-toto DigestSet: algorithm name to lowercase hex. Never empty.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DigestSet(BTreeMap<String, String>);

impl DigestSet {
    /// Every entry is checked: known name, 64 lowercase hex, not all zeros,
    /// not a placeholder. An empty set is refused.
    pub fn new(entries: impl IntoIterator<Item = (String, String)>) -> Result<Self> {
        let mut map = BTreeMap::new();
        for (name, value) in entries {
            check_digest_value(&name, &value)?;
            if map.insert(name.clone(), value).is_some() {
                return Err(EnvelopeRefusal::new("DUPLICATE_DIGEST_NAME", name));
            }
        }
        if map.is_empty() {
            return Err(EnvelopeRefusal::new(
                "MISSING_DIGEST",
                "a digest set needs an entry",
            ));
        }
        Ok(Self(map))
    }

    /// One entry: `name` over `bytes`.
    pub fn of(name: &str, bytes: &[u8]) -> Result<Self> {
        Self::new([(name.to_owned(), sha256_hex(bytes))])
    }

    pub fn get(&self, name: &str) -> Option<&str> {
        self.0.get(name).map(String::as_str)
    }

    fn to_jcs(&self) -> Jcs {
        Jcs::Object(
            self.0
                .iter()
                .map(|(k, v)| (k.clone(), Jcs::string(v)))
                .collect(),
        )
    }

    fn from_jcs(value: &Jcs) -> Result<Self> {
        let Jcs::Object(pairs) = value else {
            return Err(EnvelopeRefusal::new(
                "MISSING_DIGEST",
                "digest must be an object",
            ));
        };
        let mut entries = Vec::new();
        for (name, value) in pairs {
            let Jcs::String(text) = value else {
                return Err(EnvelopeRefusal::new(
                    "MALFORMED_DIGEST",
                    format!("{name} is not a string"),
                ));
            };
            entries.push((name.clone(), text.clone()));
        }
        Self::new(entries)
    }
}

/// in-toto ResourceDescriptor (C15): `name`, `digest`, optional `uri`,
/// `mediaType` and string `annotations`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResourceDescriptor {
    pub name: String,
    pub digest: DigestSet,
    pub uri: Option<String>,
    pub media_type: Option<String>,
    pub annotations: BTreeMap<String, String>,
}

impl ResourceDescriptor {
    pub fn new(name: impl Into<String>, digest: DigestSet) -> Self {
        Self {
            name: name.into(),
            digest,
            uri: None,
            media_type: None,
            annotations: BTreeMap::new(),
        }
    }

    fn to_jcs(&self) -> Jcs {
        let mut pairs = vec![
            ("name".to_owned(), Jcs::string(&self.name)),
            ("digest".to_owned(), self.digest.to_jcs()),
        ];
        if let Some(uri) = &self.uri {
            pairs.push(("uri".to_owned(), Jcs::string(uri)));
        }
        if let Some(media_type) = &self.media_type {
            pairs.push(("mediaType".to_owned(), Jcs::string(media_type)));
        }
        if !self.annotations.is_empty() {
            pairs.push((
                "annotations".to_owned(),
                Jcs::Object(
                    self.annotations
                        .iter()
                        .map(|(k, v)| (k.clone(), Jcs::string(v)))
                        .collect(),
                ),
            ));
        }
        Jcs::Object(pairs)
    }

    fn from_jcs(value: &Jcs) -> Result<Self> {
        let fields = object_fields(
            value,
            "resource descriptor",
            &["name", "digest"],
            &["uri", "mediaType", "annotations"],
        )?;
        let name = string_field(&fields, "name")?;
        if name.is_empty() {
            return Err(EnvelopeRefusal::new(
                "STATEMENT_SHAPE",
                "descriptor name is empty",
            ));
        }
        let digest = DigestSet::from_jcs(fields["digest"])?;
        let uri = fields
            .get("uri")
            .map(|_| string_field(&fields, "uri"))
            .transpose()?;
        let media_type = fields
            .get("mediaType")
            .map(|_| string_field(&fields, "mediaType"))
            .transpose()?;
        let mut annotations = BTreeMap::new();
        if let Some(value) = fields.get("annotations") {
            let Jcs::Object(pairs) = value else {
                return Err(EnvelopeRefusal::new(
                    "STATEMENT_SHAPE",
                    "annotations must be an object",
                ));
            };
            for (k, v) in pairs {
                let Jcs::String(text) = v else {
                    return Err(EnvelopeRefusal::new(
                        "STATEMENT_SHAPE",
                        "annotations hold strings",
                    ));
                };
                annotations.insert(k.clone(), text.clone());
            }
        }
        Ok(Self {
            name,
            digest,
            uri,
            media_type,
            annotations,
        })
    }
}

fn object_fields<'a>(
    value: &'a Jcs,
    what: &str,
    required: &[&str],
    optional: &[&str],
) -> Result<BTreeMap<&'a str, &'a Jcs>> {
    let Jcs::Object(pairs) = value else {
        return Err(EnvelopeRefusal::new(
            "STATEMENT_SHAPE",
            format!("{what} must be an object"),
        ));
    };
    let fields: BTreeMap<&str, &Jcs> = pairs.iter().map(|(k, v)| (k.as_str(), v)).collect();
    for key in fields.keys() {
        if !required.contains(key) && !optional.contains(key) {
            return Err(EnvelopeRefusal::new(
                "STATEMENT_SHAPE",
                format!("{what} has unknown field {key:?}"),
            ));
        }
    }
    for key in required {
        if !fields.contains_key(key) {
            return Err(EnvelopeRefusal::new(
                "STATEMENT_SHAPE",
                format!("{what} needs {key:?}"),
            ));
        }
    }
    Ok(fields)
}

fn string_field(fields: &BTreeMap<&str, &Jcs>, key: &str) -> Result<String> {
    match fields.get(key) {
        Some(Jcs::String(text)) => Ok(text.clone()),
        _ => Err(EnvelopeRefusal::new(
            "STATEMENT_SHAPE",
            format!("{key} must be a string"),
        )),
    }
}

/// A predicate: a JSON object admitted by the strict screen. It can only be
/// built from bytes, so it can carry no float and no duplicate key.
/// Two predicates are equal when their canonical bytes are equal; member
/// order in the source text is presentation, not content.
#[derive(Debug, Clone)]
pub struct Predicate(Jcs);

impl PartialEq for Predicate {
    fn eq(&self, other: &Self) -> bool {
        matches!((self.0.canonical_bytes(), other.0.canonical_bytes()), (Ok(a), Ok(b)) if a == b)
    }
}

impl Eq for Predicate {}

impl Predicate {
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self> {
        let tree = admit(bytes, LIMITS)
            .map_err(|f| EnvelopeRefusal::new(f.code, format!("predicate: {}", f.detail)))?;
        Self::from_tree(tree)
    }

    fn from_tree(tree: Jcs) -> Result<Self> {
        if !matches!(tree, Jcs::Object(_)) {
            return Err(EnvelopeRefusal::new(
                "STATEMENT_SHAPE",
                "predicate must be an object",
            ));
        }
        Ok(Self(tree))
    }

    /// The predicate's canonical bytes.
    pub fn canonical_bytes(&self) -> Result<Vec<u8>> {
        self.0
            .canonical_bytes()
            .map_err(|e| EnvelopeRefusal::new("NOT_CANONICAL", e))
    }

    /// Preserve the admitted JSON kinds without another serde parse. In
    /// particular, arbitrary_precision's private Number key is an ordinary
    /// object member here, never a request to reinterpret an object.
    pub fn to_json_value(&self) -> serde_json::Value {
        fn convert(tree: &Jcs) -> serde_json::Value {
            use serde_json::Value;
            match tree {
                Jcs::Null => Value::Null,
                Jcs::Bool(value) => Value::Bool(*value),
                Jcs::Integer(value) => Value::Number((*value).into()),
                Jcs::String(value) => Value::String(value.clone()),
                Jcs::Array(items) => Value::Array(items.iter().map(convert).collect()),
                Jcs::Object(fields) => Value::Object(
                    fields
                        .iter()
                        .map(|(key, value)| (key.clone(), convert(value)))
                        .collect(),
                ),
            }
        }
        convert(&self.0)
    }
}

/// in-toto Statement v1 with an Omega-owned predicate type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Statement {
    subjects: Vec<ResourceDescriptor>,
    predicate_type: String,
    predicate: Predicate,
}

fn check_predicate_type(predicate_type: &str) -> Result<()> {
    let owned = predicate_type
        .strip_prefix(OMEGA_PREDICATE_PREFIX)
        .is_some_and(|rest| {
            !rest.is_empty()
                && rest.bytes().all(|b| {
                    b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'/' | b'.')
                })
        });
    if owned {
        Ok(())
    } else {
        Err(EnvelopeRefusal::new(
            "PREDICATE_TYPE_REFUSED",
            format!("{predicate_type:?} is not an Omega-owned predicate type"),
        ))
    }
}

impl Statement {
    /// Refuses an empty subject list and a foreign predicate type. Digests
    /// were already checked when each [`DigestSet`] was built.
    pub fn new(
        subjects: Vec<ResourceDescriptor>,
        predicate_type: impl Into<String>,
        predicate: Predicate,
    ) -> Result<Self> {
        let predicate_type = predicate_type.into();
        if subjects.is_empty() {
            return Err(EnvelopeRefusal::new(
                "EMPTY_SUBJECTS",
                "a statement needs a subject",
            ));
        }
        check_predicate_type(&predicate_type)?;
        Ok(Self {
            subjects,
            predicate_type,
            predicate,
        })
    }

    pub fn subjects(&self) -> &[ResourceDescriptor] {
        &self.subjects
    }

    pub fn predicate_type(&self) -> &str {
        &self.predicate_type
    }

    pub fn predicate(&self) -> &Predicate {
        &self.predicate
    }

    fn to_jcs(&self) -> Jcs {
        Jcs::Object(vec![
            ("_type".to_owned(), Jcs::string(STATEMENT_TYPE)),
            (
                "subject".to_owned(),
                Jcs::Array(
                    self.subjects
                        .iter()
                        .map(ResourceDescriptor::to_jcs)
                        .collect(),
                ),
            ),
            (
                "predicateType".to_owned(),
                Jcs::string(&self.predicate_type),
            ),
            ("predicate".to_owned(), self.predicate.0.clone()),
        ])
    }

    /// The DSSE payload: `omega.canon.jcs-utf16.v1` bytes of the Statement.
    pub fn canonical_bytes(&self) -> Result<Vec<u8>> {
        let bytes = self
            .to_jcs()
            .canonical_bytes()
            .map_err(|e| EnvelopeRefusal::new("NOT_CANONICAL", e))?;
        admit(&bytes, LIMITS).map_err(|f| {
            EnvelopeRefusal::new("PAYLOAD_NOT_ADMITTED", format!("{}: {}", f.code, f.detail))
        })?;
        Ok(bytes)
    }

    /// The semantic id: [`CANON_DIGEST_NAME`] over the canonical payload.
    pub fn semantic_id(&self) -> Result<DigestSet> {
        DigestSet::of(CANON_DIGEST_NAME, &self.canonical_bytes()?)
    }

    fn from_jcs(tree: Jcs) -> Result<Self> {
        let fields = object_fields(
            &tree,
            "statement",
            &["_type", "subject", "predicateType", "predicate"],
            &[],
        )?;
        if string_field(&fields, "_type")? != STATEMENT_TYPE {
            return Err(EnvelopeRefusal::new(
                "STATEMENT_SHAPE",
                "_type is not in-toto Statement v1",
            ));
        }
        let Jcs::Array(items) = fields["subject"] else {
            return Err(EnvelopeRefusal::new(
                "STATEMENT_SHAPE",
                "subject must be an array",
            ));
        };
        let subjects = items
            .iter()
            .map(ResourceDescriptor::from_jcs)
            .collect::<Result<Vec<_>>>()?;
        let predicate_type = string_field(&fields, "predicateType")?;
        let predicate = Predicate::from_tree(fields["predicate"].clone())?;
        Self::new(subjects, predicate_type, predicate)
    }
}

/// DSSE pre-authentication encoding:
/// `"DSSEv1" SP LEN(type) SP type SP LEN(body) SP body`.
pub fn pae(payload_type: &str, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(payload.len() + payload_type.len() + 32);
    out.extend_from_slice(b"DSSEv1 ");
    out.extend_from_slice(payload_type.len().to_string().as_bytes());
    out.push(b' ');
    out.extend_from_slice(payload_type.as_bytes());
    out.push(b' ');
    out.extend_from_slice(payload.len().to_string().as_bytes());
    out.push(b' ');
    out.extend_from_slice(payload);
    out
}

/// Produces a signature over PAE bytes. Holding a signer is not authority.
pub trait DsseSigner {
    fn keyid(&self) -> &str;
    fn sign(&self, pae: &[u8]) -> Vec<u8>;
}

/// Checks a signature over PAE bytes under the verifier's own trust policy.
pub trait DsseVerifier {
    fn verify(&self, keyid: &str, pae: &[u8], signature: &[u8]) -> Result<()>;
}

/// One DSSE signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnvelopeSignature {
    pub keyid: String,
    pub sig: Vec<u8>,
}

/// A DSSE envelope as data. Build one with [`seal`]; read one with
/// [`Envelope::from_bytes`]; trust one only through [`verify`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Envelope {
    pub payload_type: String,
    pub payload: Vec<u8>,
    pub signatures: Vec<EnvelopeSignature>,
}

impl Envelope {
    /// Canonical wire bytes of the envelope (base64 payload and signatures).
    pub fn to_bytes(&self) -> Result<Vec<u8>> {
        let bytes = Jcs::Object(vec![
            ("payloadType".to_owned(), Jcs::string(&self.payload_type)),
            (
                "payload".to_owned(),
                Jcs::String(base64_encode(&self.payload)),
            ),
            (
                "signatures".to_owned(),
                Jcs::Array(
                    self.signatures
                        .iter()
                        .map(|s| {
                            Jcs::Object(vec![
                                ("keyid".to_owned(), Jcs::string(&s.keyid)),
                                ("sig".to_owned(), Jcs::String(base64_encode(&s.sig))),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
        .canonical_bytes()
        .map_err(|e| EnvelopeRefusal::new("NOT_CANONICAL", e))?;
        admit(&bytes, ENVELOPE_LIMITS).map_err(|f| {
            EnvelopeRefusal::new("ENVELOPE_NOT_ADMITTED", format!("{}: {}", f.code, f.detail))
        })?;
        Ok(bytes)
    }

    /// Strict read of the wrapper. The payload is not parsed here.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let tree = admit(bytes, ENVELOPE_LIMITS).map_err(|f| {
            EnvelopeRefusal::new("ENVELOPE_NOT_ADMITTED", format!("{}: {}", f.code, f.detail))
        })?;
        let fields = object_fields(
            &tree,
            "envelope",
            &["payloadType", "payload", "signatures"],
            &[],
        )
        .map_err(|r| EnvelopeRefusal::new("ENVELOPE_NOT_ADMITTED", r.detail))?;
        let text = |key: &str| {
            string_field(&fields, key)
                .map_err(|r| EnvelopeRefusal::new("ENVELOPE_NOT_ADMITTED", r.detail))
        };
        let payload_type = text("payloadType")?;
        let payload = base64_decode(&text("payload")?)?;
        let Jcs::Array(items) = fields["signatures"] else {
            return Err(EnvelopeRefusal::new(
                "ENVELOPE_NOT_ADMITTED",
                "signatures must be an array",
            ));
        };
        let mut signatures = Vec::new();
        for item in items {
            let sig_fields = object_fields(item, "signature", &["keyid", "sig"], &[])
                .map_err(|r| EnvelopeRefusal::new("ENVELOPE_NOT_ADMITTED", r.detail))?;
            let keyid = string_field(&sig_fields, "keyid")
                .map_err(|r| EnvelopeRefusal::new("ENVELOPE_NOT_ADMITTED", r.detail))?;
            let sig = string_field(&sig_fields, "sig")
                .map_err(|r| EnvelopeRefusal::new("ENVELOPE_NOT_ADMITTED", r.detail))?;
            signatures.push(EnvelopeSignature {
                keyid,
                sig: base64_decode(&sig)?,
            });
        }
        Ok(Self {
            payload_type,
            payload,
            signatures,
        })
    }
}

/// Which identity a link, log entry or subject uses (C23).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum IdentityKind {
    /// SHA-256 of the envelope wire bytes: this copy, these signatures.
    Custody,
    /// [`CANON_DIGEST_NAME`] of the payload: the Statement, however wrapped.
    Semantic,
}

impl IdentityKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Custody => "custody",
            Self::Semantic => "semantic",
        }
    }
}

/// A reference to a receipt that says which identity it uses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptLink {
    pub kind: IdentityKind,
    /// `sha256:<hex>` for custody, `omegaCanonJcsUtf16v1_sha256:<hex>` for semantic.
    pub digest: String,
}

/// A receipt that passed [`verify`], with both of its identities.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedReceipt {
    pub statement: Statement,
    pub keyids: Vec<String>,
    custody_hex: String,
    semantic_hex: String,
}

impl VerifiedReceipt {
    pub fn link(&self, kind: IdentityKind) -> ReceiptLink {
        let digest = match kind {
            IdentityKind::Custody => format!("{RAW_SHA256}:{}", self.custody_hex),
            IdentityKind::Semantic => format!("{CANON_DIGEST_NAME}:{}", self.semantic_hex),
        };
        ReceiptLink { kind, digest }
    }
}

/// Sign the Statement's canonical bytes.
pub fn seal(statement: &Statement, signer: &dyn DsseSigner) -> Result<Envelope> {
    let payload = statement.canonical_bytes()?;
    let sig = signer.sign(&pae(PAYLOAD_TYPE, &payload));
    Ok(Envelope {
        payload_type: PAYLOAD_TYPE.to_owned(),
        payload,
        signatures: vec![EnvelopeSignature {
            keyid: signer.keyid().to_owned(),
            sig,
        }],
    })
}

/// Verify envelope wire bytes. Every listed signature must verify under
/// `verifier`; an extra signature the verifier cannot check refuses the whole
/// envelope rather than being ignored.
pub fn verify(envelope_bytes: &[u8], verifier: &dyn DsseVerifier) -> Result<VerifiedReceipt> {
    let envelope = Envelope::from_bytes(envelope_bytes)?;
    if envelope.signatures.is_empty() {
        return Err(EnvelopeRefusal::new(
            "NO_SIGNATURES",
            "a receipt envelope must be signed",
        ));
    }
    let encoded = pae(&envelope.payload_type, &envelope.payload);
    for signature in &envelope.signatures {
        verifier
            .verify(&signature.keyid, &encoded, &signature.sig)
            .map_err(|r| {
                EnvelopeRefusal::new("SIGNATURE_REFUSED", format!("{}: {}", signature.keyid, r))
            })?;
    }
    if envelope.payload_type != PAYLOAD_TYPE {
        return Err(EnvelopeRefusal::new(
            "PAYLOAD_TYPE_REFUSED",
            format!(
                "payloadType {:?} is not {PAYLOAD_TYPE:?}",
                envelope.payload_type
            ),
        ));
    }
    let tree = admit(&envelope.payload, LIMITS).map_err(|f| {
        EnvelopeRefusal::new("PAYLOAD_NOT_ADMITTED", format!("{}: {}", f.code, f.detail))
    })?;
    let reencoded = tree
        .canonical_bytes()
        .map_err(|e| EnvelopeRefusal::new("NON_CANONICAL_PAYLOAD", e))?;
    if reencoded != envelope.payload {
        return Err(EnvelopeRefusal::new(
            "NON_CANONICAL_PAYLOAD",
            "payload bytes differ from their canonical re-encoding",
        ));
    }
    let statement = Statement::from_jcs(tree)?;
    Ok(VerifiedReceipt {
        statement,
        keyids: envelope
            .signatures
            .iter()
            .map(|s| s.keyid.clone())
            .collect(),
        custody_hex: sha256_hex(envelope_bytes),
        semantic_hex: sha256_hex(&envelope.payload),
    })
}

const B64: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Standard base64 with padding.
pub fn base64_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b = [
            chunk[0],
            *chunk.get(1).unwrap_or(&0),
            *chunk.get(2).unwrap_or(&0),
        ];
        let n = (u32::from(b[0]) << 16) | (u32::from(b[1]) << 8) | u32::from(b[2]);
        for (i, shift) in [18, 12, 6, 0].into_iter().enumerate() {
            if i <= chunk.len() {
                out.push(char::from(B64[((n >> shift) & 63) as usize]));
            } else {
                out.push('=');
            }
        }
    }
    out
}

/// Strict standard base64: padding required, no whitespace, zero unused bits.
/// A second spelling of the same bytes is refused, so the wire stays canonical.
pub fn base64_decode(text: &str) -> Result<Vec<u8>> {
    let bad = || {
        EnvelopeRefusal::new(
            "ENVELOPE_NOT_ADMITTED",
            "base64 is not canonical standard base64",
        )
    };
    let bytes = text.as_bytes();
    if !bytes.len().is_multiple_of(4) {
        return Err(bad());
    }
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for (index, chunk) in bytes.chunks(4).enumerate() {
        let last = index + 1 == bytes.len() / 4;
        let pad = chunk.iter().rev().take_while(|b| **b == b'=').count();
        if pad > 2 || (pad > 0 && !last) {
            return Err(bad());
        }
        let mut n: u32 = 0;
        for &c in &chunk[..4 - pad] {
            let v = B64.iter().position(|x| *x == c).ok_or_else(bad)?;
            n = (n << 6) | v as u32;
        }
        n <<= 6 * pad as u32;
        let decoded = [(n >> 16) as u8, (n >> 8) as u8, n as u8];
        let keep = 3 - pad;
        if decoded[keep..].iter().any(|b| *b != 0) {
            return Err(bad());
        }
        out.extend_from_slice(&decoded[..keep]);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base64_round_trips_and_refuses_second_spellings() {
        for len in 0..10 {
            let data: Vec<u8> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
            assert_eq!(base64_decode(&base64_encode(&data)), Ok(data));
        }
        assert_eq!(base64_encode(b"foobar"), "Zm9vYmFy");
        assert_eq!(base64_encode(b"fo"), "Zm8=");
        assert!(base64_decode("Zm9=").is_err(), "nonzero unused bits");
        assert!(base64_decode("Zm8").is_err(), "missing padding");
        assert!(base64_decode("Zm8=Zm8=").is_err(), "padding before the end");
    }

    #[test]
    fn pae_matches_the_dsse_spec_example() {
        assert_eq!(
            pae("http://example.com/HelloWorld", b"hello world"),
            b"DSSEv1 29 http://example.com/HelloWorld 11 hello world".to_vec()
        );
    }

    #[test]
    fn placeholder_and_zero_digests_are_named() {
        let code = |v: &str| check_digest_value(RAW_SHA256, v).err().map(|r| r.code);
        assert_eq!(code(&"0".repeat(64)), Some("ZERO_DIGEST"));
        assert_eq!(code(&"a".repeat(64)), Some("PLACEHOLDER_DIGEST"));
        assert_eq!(code(&"deadbeef".repeat(8)), Some("PLACEHOLDER_DIGEST"));
        assert_eq!(code(&sha256_hex(b"x")), None);
        assert_eq!(
            check_digest_value("md5", &sha256_hex(b"x"))
                .err()
                .map(|r| r.code),
            Some("UNKNOWN_DIGEST_ALGORITHM")
        );
    }
}
