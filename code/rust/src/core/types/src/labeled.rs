//! Provenance labels on values (ticket LBL-01, plan
//! `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/input_quarantine_and_taint.md`, N1/N2/N7/N15).
//!
//! `Labeled<T>` carries a two-point integrity (`Untrusted < Trusted`), a set
//! of closed-enum sources and an information-capacity column. There is no
//! `From<T>` and the fields are private, so a bare value cannot become a
//! labeled one:
//!
//! ```compile_fail
//! use engine_types::labeled::Labeled;
//! let labeled: Labeled<u8> = 5u8.into();
//! ```
//!
//! ```compile_fail
//! use engine_types::labeled::{Label, Labeled};
//! fn forge(label: Label) -> Labeled<u8> { Labeled { value: 5u8, label } }
//! ```
//!
//! Trusted values come only from the user prompt or from a host-resolved
//! receipt reference. Untrusted values come only from
//! [`Labeled::mint_untrusted`], whose one production call site is the strict
//! model-text decoder `omega_woland::model_json` (WH-05, N6); a census test
//! pins that. A value with any untrusted source stays Untrusted even if it is
//! equal to a trusted value (N7). Integer and set logic only; integrity over
//! explicit flows only. A label is not a defense until a sink checks it
//! (SNK-01). AuthorityEffect: None.

use crate::jcs::{admit, Jcs, Limits};
use std::collections::BTreeSet;
use std::fmt;

/// Two-point integrity. `Untrusted < Trusted`, so a join is the minimum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Integrity {
    Untrusted,
    Trusted,
}

impl Integrity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Untrusted => "UNTRUSTED",
            Self::Trusted => "TRUSTED",
        }
    }
}

/// A typed refusal from this module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LabelRefusal {
    pub code: &'static str,
    pub detail: String,
}

impl LabelRefusal {
    fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for LabelRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for LabelRefusal {}

macro_rules! identifier {
    ($(#[$doc:meta])* $name:ident, digest = $digest:expr) => {
        $(#[$doc])*
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(String);

        impl $name {
            pub fn new(text: impl Into<String>) -> Result<Self, LabelRefusal> {
                let text = text.into();
                let ok = if $digest {
                    text.len() == 71
                        && text.starts_with("sha256:")
                        && text.as_bytes()[7..].iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                } else {
                    !text.is_empty()
                        && text.len() <= 256
                        && text.bytes().all(|b| b.is_ascii_graphic())
                };
                if ok {
                    Ok(Self(text))
                } else {
                    Err(LabelRefusal::new("LABEL_BAD_IDENTIFIER", format!("{}: {text:?}", stringify!($name))))
                }
            }

            pub fn as_str(&self) -> &str {
                &self.0
            }
        }
    };
}

identifier!(
    /// `sha256:<hex>` of a host receipt the host itself resolved.
    ReceiptId, digest = true);
identifier!(
    /// A seat in the swarm topology.
    SeatId, digest = false);
identifier!(
    /// `sha256:<hex>` of a fetched URL.
    UrlDigest, digest = true);
identifier!(
    /// `sha256:<hex>` of a repository path.
    PathDigest, digest = true);
identifier!(
    /// `server_id/tool` capability id from the capability registry.
    CapabilityId, digest = false);

/// Closed set of value sources (N1).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SourceId {
    UserPrompt,
    HostComputed(ReceiptId),
    FreeModel(SeatId),
    PaidModel(SeatId),
    Fetched(UrlDigest),
    RepoFile(PathDigest),
    ToolOutput(CapabilityId),
    ToolDescription(CapabilityId),
}

impl SourceId {
    /// The integrity a value from this source alone has. Only the user prompt
    /// and a host-resolved receipt are trusted.
    pub const fn integrity(&self) -> Integrity {
        match self {
            Self::UserPrompt | Self::HostComputed(_) => Integrity::Trusted,
            _ => Integrity::Untrusted,
        }
    }

    const fn kind(&self) -> &'static str {
        match self {
            Self::UserPrompt => "USER_PROMPT",
            Self::HostComputed(_) => "HOST_COMPUTED",
            Self::FreeModel(_) => "FREE_MODEL",
            Self::PaidModel(_) => "PAID_MODEL",
            Self::Fetched(_) => "FETCHED",
            Self::RepoFile(_) => "REPO_FILE",
            Self::ToolOutput(_) => "TOOL_OUTPUT",
            Self::ToolDescription(_) => "TOOL_DESCRIPTION",
        }
    }

    fn id(&self) -> Option<&str> {
        match self {
            Self::UserPrompt => None,
            Self::HostComputed(x) => Some(x.as_str()),
            Self::FreeModel(x) | Self::PaidModel(x) => Some(x.as_str()),
            Self::Fetched(x) => Some(x.as_str()),
            Self::RepoFile(x) => Some(x.as_str()),
            Self::ToolOutput(x) | Self::ToolDescription(x) => Some(x.as_str()),
        }
    }

    fn from_parts(kind: &str, id: Option<&str>) -> Result<Self, LabelRefusal> {
        let need = || id.ok_or_else(|| LabelRefusal::new("LABEL_NOT_CANONICAL", format!("{kind} needs an id")));
        Ok(match kind {
            "USER_PROMPT" if id.is_none() => Self::UserPrompt,
            "HOST_COMPUTED" => Self::HostComputed(ReceiptId::new(need()?)?),
            "FREE_MODEL" => Self::FreeModel(SeatId::new(need()?)?),
            "PAID_MODEL" => Self::PaidModel(SeatId::new(need()?)?),
            "FETCHED" => Self::Fetched(UrlDigest::new(need()?)?),
            "REPO_FILE" => Self::RepoFile(PathDigest::new(need()?)?),
            "TOOL_OUTPUT" => Self::ToolOutput(CapabilityId::new(need()?)?),
            "TOOL_DESCRIPTION" => Self::ToolDescription(CapabilityId::new(need()?)?),
            _ => return Err(LabelRefusal::new("LABEL_NOT_CANONICAL", format!("source {kind:?}"))),
        })
    }
}

/// How much information a value can carry (N15). Only the first three can
/// ever be endorsed for routing, and only after enumeration admission.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capacity {
    Bool,
    ClosedEnum,
    BoundedInteger,
    FreeText,
}

impl Capacity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Bool => "BOOL",
            Self::ClosedEnum => "CLOSED_ENUM",
            Self::BoundedInteger => "BOUNDED_INTEGER",
            Self::FreeText => "FREE_TEXT",
        }
    }

    fn parse(text: &str) -> Result<Self, LabelRefusal> {
        [Self::Bool, Self::ClosedEnum, Self::BoundedInteger, Self::FreeText]
            .into_iter()
            .find(|c| c.as_str() == text)
            .ok_or_else(|| LabelRefusal::new("LABEL_NOT_CANONICAL", format!("capacity {text:?}")))
    }
}

/// The label without its value: data, not a constructor. Having a `Label`
/// gives no way to attach it to a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Label {
    integrity: Integrity,
    sources: BTreeSet<SourceId>,
    capacity: Capacity,
}

const LABEL_LIMITS: Limits = Limits {
    max_bytes: 65_536,
    max_depth: 8,
    max_nodes: 4_096,
};

impl Label {
    fn new(sources: BTreeSet<SourceId>, capacity: Capacity) -> Result<Self, LabelRefusal> {
        let integrity = sources
            .iter()
            .map(SourceId::integrity)
            .min()
            .ok_or_else(|| LabelRefusal::new("LABEL_NO_SOURCE", "a label needs a source"))?;
        Ok(Self {
            integrity,
            sources,
            capacity,
        })
    }

    pub const fn integrity(&self) -> Integrity {
        self.integrity
    }

    pub fn sources(&self) -> &BTreeSet<SourceId> {
        &self.sources
    }

    pub const fn capacity(&self) -> Capacity {
        self.capacity
    }

    fn to_jcs(&self) -> Jcs {
        let sources = self
            .sources
            .iter()
            .map(|s| {
                let mut pairs = vec![("kind".to_owned(), Jcs::string(s.kind()))];
                if let Some(id) = s.id() {
                    pairs.push(("id".to_owned(), Jcs::string(id)));
                }
                Jcs::Object(pairs)
            })
            .collect();
        Jcs::Object(vec![
            ("integrity".to_owned(), Jcs::string(self.integrity.as_str())),
            ("sources".to_owned(), Jcs::Array(sources)),
            ("capacity".to_owned(), Jcs::string(self.capacity.as_str())),
        ])
    }

    /// `omega.canon.jcs-utf16.v1` bytes of the label.
    pub fn canonical_bytes(&self) -> Result<Vec<u8>, LabelRefusal> {
        self.to_jcs()
            .canonical_bytes()
            .map_err(|e| LabelRefusal::new("LABEL_NOT_CANONICAL", e))
    }

    /// Strict read: admitted bytes, canonical re-encoding equal to the input,
    /// sources in canonical order, and the integrity the sources imply.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, LabelRefusal> {
        let bad = |d: &str| LabelRefusal::new("LABEL_NOT_CANONICAL", d.to_owned());
        let tree = admit(bytes, LABEL_LIMITS).map_err(|f| LabelRefusal::new("LABEL_NOT_CANONICAL", format!("{}: {}", f.code, f.detail)))?;
        let Jcs::Object(pairs) = &tree else {
            return Err(bad("a label is an object"));
        };
        let get = |key: &str| pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v);
        if pairs.len() != 3 {
            return Err(bad("a label has exactly integrity, sources and capacity"));
        }
        let (Some(Jcs::String(integrity)), Some(Jcs::Array(items)), Some(Jcs::String(capacity))) =
            (get("integrity"), get("sources"), get("capacity"))
        else {
            return Err(bad("a label has exactly integrity, sources and capacity"));
        };
        let mut sources = BTreeSet::new();
        for item in items {
            let Jcs::Object(fields) = item else {
                return Err(bad("a source is an object"));
            };
            let field = |key: &str| fields.iter().find(|(k, _)| k == key).map(|(_, v)| v);
            let kind = match field("kind") {
                Some(Jcs::String(k)) => k.as_str(),
                _ => return Err(bad("a source needs a kind")),
            };
            let id = match field("id") {
                Some(Jcs::String(i)) => Some(i.as_str()),
                None => None,
                _ => return Err(bad("a source id is a string")),
            };
            if fields.len() != 1 + usize::from(id.is_some()) {
                return Err(bad("a source has only kind and id"));
            }
            sources.insert(SourceId::from_parts(kind, id)?);
        }
        let label = Self::new(sources, Capacity::parse(capacity)?)?;
        if label.integrity.as_str() != integrity {
            return Err(LabelRefusal::new(
                "LABEL_INTEGRITY_MISMATCH",
                format!("sources imply {}, the bytes say {integrity}", label.integrity.as_str()),
            ));
        }
        if label.canonical_bytes()? != bytes {
            return Err(bad("label bytes are not canonical"));
        }
        Ok(label)
    }
}

/// A value with its provenance label. No `From<T>`, no public fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Labeled<T> {
    value: T,
    label: Label,
}

/// Checks that a value fits the capacity it is labeled with.
pub trait CapacityValue {
    /// The value as an enumeration key, if it is a bool, an integer or a
    /// string; `None` for anything else.
    fn routing_key(&self) -> Option<String>;
    fn fits(&self, capacity: Capacity) -> bool;
}

impl CapacityValue for bool {
    fn routing_key(&self) -> Option<String> {
        Some(self.to_string())
    }
    fn fits(&self, capacity: Capacity) -> bool {
        matches!(capacity, Capacity::Bool | Capacity::FreeText)
    }
}

impl CapacityValue for i64 {
    fn routing_key(&self) -> Option<String> {
        Some(self.to_string())
    }
    fn fits(&self, capacity: Capacity) -> bool {
        matches!(capacity, Capacity::BoundedInteger | Capacity::FreeText)
    }
}

impl CapacityValue for String {
    fn routing_key(&self) -> Option<String> {
        Some(self.clone())
    }
    fn fits(&self, capacity: Capacity) -> bool {
        matches!(capacity, Capacity::ClosedEnum | Capacity::FreeText)
    }
}

impl CapacityValue for serde_json::Value {
    fn routing_key(&self) -> Option<String> {
        match self {
            Self::Bool(b) => Some(b.to_string()),
            Self::Number(n) if n.is_i64() || n.is_u64() => Some(n.to_string()),
            Self::String(s) => Some(s.clone()),
            _ => None,
        }
    }
    fn fits(&self, capacity: Capacity) -> bool {
        match capacity {
            Capacity::Bool => self.is_boolean(),
            Capacity::BoundedInteger => self.is_i64() || self.is_u64(),
            Capacity::ClosedEnum => self.is_string(),
            Capacity::FreeText => true,
        }
    }
}

/// Sealed argument of [`Labeled::mint_untrusted`]. Its existence marks a call
/// site the census test counts; it is not a capability by itself.
#[derive(Debug, Clone, Copy)]
pub struct ModelTextParser;

impl<T: CapacityValue> Labeled<T> {
    fn build(value: T, label: Label) -> Result<Self, LabelRefusal> {
        if !value.fits(label.capacity) {
            return Err(LabelRefusal::new(
                "LABEL_CAPACITY_MISMATCH",
                format!("value does not fit {}", label.capacity.as_str()),
            ));
        }
        Ok(Self { value, label })
    }

    /// A value the host computed and can name by a receipt it resolved.
    pub fn host_computed(value: T, receipt: ReceiptId, capacity: Capacity) -> Result<Self, LabelRefusal> {
        Self::build(value, Label::new(BTreeSet::from([SourceId::HostComputed(receipt)]), capacity)?)
    }

    /// A value taken from the user's prompt.
    pub fn user_prompt(value: T, capacity: Capacity) -> Result<Self, LabelRefusal> {
        Self::build(value, Label::new(BTreeSet::from([SourceId::UserPrompt]), capacity)?)
    }

    /// The only constructor of Untrusted values. Its one production caller is
    /// `omega_woland::model_json::decode_labeled` (pinned by a census test).
    /// A trusted source is refused: this path cannot launder anything up.
    pub fn mint_untrusted(
        value: T,
        source: SourceId,
        capacity: Capacity,
        _parser: ModelTextParser,
    ) -> Result<Self, LabelRefusal> {
        if source.integrity() == Integrity::Trusted {
            return Err(LabelRefusal::new(
                "LABEL_TRUSTED_SOURCE_REFUSED",
                "mint_untrusted takes only untrusted sources",
            ));
        }
        Self::build(value, Label::new(BTreeSet::from([source]), capacity)?)
    }

    /// Combine two labeled values: minimum integrity, union of sources. The
    /// result's capacity is declared by the caller and checked.
    pub fn join<U, V: CapacityValue>(
        self,
        other: Labeled<U>,
        capacity: Capacity,
        combine: impl FnOnce(T, U) -> V,
    ) -> Result<Labeled<V>, LabelRefusal> {
        let mut sources = self.label.sources;
        sources.extend(other.label.sources);
        Labeled::build(combine(self.value, other.value), Label::new(sources, capacity)?)
    }

    /// Endorse the value for routing (N15). Free text never; a bool, closed
    /// enum or bounded integer only when the host admitted the enumeration and
    /// the value is one of its members. Endorsement does not raise integrity.
    pub fn endorse_for_routing(&self, admission: &EnumerationAdmission) -> Result<RoutingEndorsement, LabelRefusal> {
        if self.label.capacity == Capacity::FreeText {
            return Err(LabelRefusal::new("LABEL_FREE_TEXT_NOT_ENDORSABLE", "free text cannot route"));
        }
        if admission.capacity != self.label.capacity {
            return Err(LabelRefusal::new("LABEL_ENUMERATION_MISMATCH", "admission is for another capacity"));
        }
        let key = self
            .value
            .routing_key()
            .filter(|k| admission.members.contains(k))
            .ok_or_else(|| LabelRefusal::new("LABEL_NOT_ENUMERATED", "value is not an admitted member"))?;
        Ok(RoutingEndorsement {
            field: admission.field.clone(),
            key,
            integrity: self.label.integrity,
        })
    }
}

impl<T> Labeled<T> {
    pub fn value(&self) -> &T {
        &self.value
    }

    pub fn label(&self) -> &Label {
        &self.label
    }

    pub const fn integrity(&self) -> Integrity {
        self.label.integrity
    }

    pub fn sources(&self) -> &BTreeSet<SourceId> {
        &self.label.sources
    }

    pub const fn capacity(&self) -> Capacity {
        self.label.capacity
    }
}

/// A host-admitted enumeration for one routing field (B08-07 admission).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumerationAdmission {
    field: String,
    capacity: Capacity,
    members: BTreeSet<String>,
}

impl EnumerationAdmission {
    pub fn new(field: impl Into<String>, capacity: Capacity, members: BTreeSet<String>) -> Result<Self, LabelRefusal> {
        if capacity == Capacity::FreeText {
            return Err(LabelRefusal::new("LABEL_FREE_TEXT_NOT_ENDORSABLE", "free text has no enumeration"));
        }
        if members.is_empty() {
            return Err(LabelRefusal::new("LABEL_EMPTY_ENUMERATION", "an enumeration needs a member"));
        }
        let fits = |m: &String| match capacity {
            Capacity::Bool => m == "true" || m == "false",
            Capacity::BoundedInteger => m.parse::<i64>().is_ok_and(|n| n.to_string() == *m),
            _ => true,
        };
        if !members.iter().all(fits) {
            return Err(LabelRefusal::new("LABEL_ENUMERATION_MISMATCH", "a member does not fit the capacity"));
        }
        Ok(Self {
            field: field.into(),
            capacity,
            members,
        })
    }
}

/// Permission to route on one enumerated value. It records the value's
/// integrity unchanged; an Untrusted value stays Untrusted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RoutingEndorsement {
    pub field: String,
    pub key: String,
    pub integrity: Integrity,
}
