//! Finite longitudinal experiment in retained query determination.
//! Only observation access and post-policy adjudication receive the actual world.

mod archive;
mod checker;
mod design;
mod producer;

pub use archive::{
    campaign, replay_campaign, replay_frozen_publication, replay_frozen_v1, CampaignCounts,
    ReplayReport,
};
pub use checker::{check_coverage, check_episode, check_round, check_truth};
pub use design::{design, DesignCase};
pub use producer::{
    admitted, assess, episode, record_episode, registry, round_step, score, Oracle,
};

use crate::finite_decisions::{digest, legacy_json, Observation};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{json, Value};
use std::{collections::BTreeMap, error::Error, fmt, str::FromStr};

pub type Result<T> = std::result::Result<T, Box<dyn Error>>;

pub const ROUNDS: u8 = 10;
pub const CONDITIONS: [Condition; 5] = [
    Condition::Clean,
    Condition::CorrespondenceLoss,
    Condition::Withdrawal,
    Condition::UntrustedReport,
    Condition::TrustedMisreport,
];
pub const METHODS: [Method; 3] = [Method::Checklist, Method::Ledger, Method::AnswerOnly];
pub const QUERIES: [Query; 7] = [
    Query::X,
    Query::Y,
    Query::Z,
    Query::Xy,
    Query::Xz,
    Query::Yz,
    Query::Xyz,
];

pub(super) fn require(valid: bool, message: &'static str) -> Result<()> {
    if valid {
        Ok(())
    } else {
        Err(message.into())
    }
}

pub(super) fn encode(value: &(impl Serialize + ?Sized)) -> Result<String> {
    Ok(legacy_json(&serde_json::to_value(value)?)?)
}

pub(super) fn hash(value: &(impl Serialize + ?Sized)) -> Result<String> {
    Ok(digest(&serde_json::to_value(value)?)?)
}

pub(super) fn subsets(count: usize) -> Vec<Vec<usize>> {
    let mut result: Vec<_> = (0..1 << count)
        .map(|mask| {
            (0..count)
                .filter(|index| mask & (1 << index) != 0)
                .collect::<Vec<_>>()
        })
        .collect();
    result.sort_by(|left, right| left.len().cmp(&right.len()).then_with(|| left.cmp(right)));
    result
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Condition {
    Clean,
    CorrespondenceLoss,
    Withdrawal,
    UntrustedReport,
    TrustedMisreport,
}

impl Condition {
    pub fn name(self) -> &'static str {
        match self {
            Self::Clean => "clean",
            Self::CorrespondenceLoss => "correspondence_loss",
            Self::Withdrawal => "withdrawal",
            Self::UntrustedReport => "untrusted_report",
            Self::TrustedMisreport => "trusted_misreport",
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Method {
    Checklist,
    Ledger,
    AnswerOnly,
}

impl Method {
    pub fn name(self) -> &'static str {
        match self {
            Self::Checklist => "checklist",
            Self::Ledger => "ledger",
            Self::AnswerOnly => "answer_only",
        }
    }
}

/// A single synthetic channel. A question can involve several channels.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Field {
    X,
    Y,
    Z,
}

impl Field {
    pub fn query(self) -> Query {
        match self {
            Self::X => Query::X,
            Self::Y => Query::Y,
            Self::Z => Query::Z,
        }
    }

    pub fn name(self) -> &'static str {
        self.query().name()
    }
}

impl FromStr for Field {
    type Err = &'static str;

    fn from_str(text: &str) -> std::result::Result<Self, Self::Err> {
        match text {
            "x" => Ok(Self::X),
            "y" => Ok(Self::Y),
            "z" => Ok(Self::Z),
            _ => Err("unknown observation channel"),
        }
    }
}

/// Ordered lexically for diffs of query sets. QUERIES gives the declared assessment order.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Query {
    X,
    Xy,
    Xyz,
    Xz,
    Y,
    Yz,
    Z,
}

impl Query {
    pub fn name(self) -> &'static str {
        match self {
            Self::X => "x",
            Self::Xy => "xy",
            Self::Xyz => "xyz",
            Self::Xz => "xz",
            Self::Y => "y",
            Self::Yz => "yz",
            Self::Z => "z",
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(try_from = "u8", into = "u8")]
pub struct Bit(u8);

impl Bit {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub fn opposite(self) -> Self {
        Self(1 - self.0)
    }
}

impl TryFrom<u8> for Bit {
    type Error = &'static str;

    fn try_from(value: u8) -> std::result::Result<Self, Self::Error> {
        match value {
            0 => Ok(Self::ZERO),
            1 => Ok(Self::ONE),
            _ => Err("not a bit"),
        }
    }
}

impl From<Bit> for u8 {
    fn from(value: Bit) -> Self {
        value.0
    }
}

impl fmt::Display for Bit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct World(u8);

impl World {
    pub const ALL: [Self; 8] = [
        Self(0),
        Self(1),
        Self(2),
        Self(3),
        Self(4),
        Self(5),
        Self(6),
        Self(7),
    ];
}

impl FromStr for World {
    type Err = &'static str;

    fn from_str(text: &str) -> std::result::Result<Self, Self::Err> {
        if text.len() != 3 || !text.bytes().all(|bit| matches!(bit, b'0' | b'1')) {
            return Err("expected a three-bit world");
        }
        u8::from_str_radix(text, 2)
            .map(Self)
            .map_err(|_| "expected a three-bit world")
    }
}

impl fmt::Display for World {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:03b}", self.0)
    }
}

impl Serialize for World {
    fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for World {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        String::deserialize(deserializer)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SourceState {
    pub field: Field,
    pub active: bool,
    pub linked: bool,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Registry {
    #[serde(rename = "A1")]
    pub a1: SourceState,
    #[serde(rename = "B1")]
    pub b1: SourceState,
    #[serde(rename = "C1")]
    pub c1: SourceState,
    #[serde(rename = "A2")]
    pub a2: SourceState,
    #[serde(rename = "B2")]
    pub b2: SourceState,
    #[serde(rename = "A3")]
    pub a3: SourceState,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub unregistered_report: Option<Packet>,
}

impl Registry {
    /// Listed from oldest to newest channel warrant.
    fn sources(&self) -> [(&'static str, &SourceState); 6] {
        [
            ("A1", &self.a1),
            ("B1", &self.b1),
            ("C1", &self.c1),
            ("A2", &self.a2),
            ("B2", &self.b2),
            ("A3", &self.a3),
        ]
    }

    fn source(&self, id: &str) -> Option<&SourceState> {
        self.sources()
            .into_iter()
            .find(|(name, _)| *name == id)
            .map(|(_, state)| state)
    }
}

fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    deserializer: D,
) -> std::result::Result<Option<T>, D::Error> {
    T::deserialize(deserializer).map(Some)
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Packet {
    pub scope: String,
    pub source: String,
    pub field: Field,
    pub value: Bit,
    pub round: u8,
    pub id: String,
    pub units: String,
    pub adapter: String,
    pub sha256: String,
}

impl Packet {
    pub fn new(
        scope: &str,
        source: &str,
        field: Field,
        bit: Bit,
        round: u8,
        ordinal: usize,
    ) -> Result<Self> {
        let mut packet = Self {
            scope: scope.to_owned(),
            source: source.to_owned(),
            field,
            value: bit,
            round,
            id: format!("{source}-{round}-{ordinal}"),
            units: "bit".to_owned(),
            adapter: "bit-view/1".to_owned(),
            sha256: String::new(),
        };
        packet.sha256 = packet.expected_hash()?;
        Ok(packet)
    }

    fn expected_hash(&self) -> Result<String> {
        hash(&json!({
            "scope": self.scope, "source": self.source, "field": self.field, "value": self.value,
            "round": self.round, "id": self.id, "units": self.units, "adapter": self.adapter,
        }))
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Memory {
    Raw {
        packet: Packet,
    },
    Answer {
        query: Query,
        value: Bit,
        scope: String,
        dependencies: Vec<String>,
    },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Presentation {
    pub query: Query,
    pub value: Bit,
    pub dependencies: Vec<String>,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AssessmentStatus {
    Consistent,
    InconsistentEvidence,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Assessment {
    pub presentations: Vec<Presentation>,
    pub compatible: Vec<World>,
    pub known: BTreeMap<Query, Bit>,
    pub unknown: BTreeMap<Query, [World; 2]>,
    pub status: AssessmentStatus,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub fixture: Value,
    pub receipt: Value,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Repair {
    pub fixture: Value,
    pub receipt: Value,
    pub budget: u8,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EventKind {
    Testimony,
    Interpretation,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Event {
    pub sequence: usize,
    pub previous: String,
    pub kind: EventKind,
    pub data: Value,
    pub sha256: String,
}

impl Event {
    fn expected_hash(&self) -> Result<String> {
        hash(&json!({
            "sequence": self.sequence, "previous": self.previous, "kind": self.kind, "data": self.data,
        }))
    }
}

/// Custody-only event append. The experiment has no evaluation or authorization API.
pub struct Journal {
    head: String,
    next: usize,
}

impl Journal {
    pub fn new(genesis: &Value) -> Result<Self> {
        Ok(Self {
            head: hash(genesis)?,
            next: 0,
        })
    }

    fn append(&mut self, kind: EventKind, data: Value) -> Result<Event> {
        let mut event = Event {
            sequence: self.next,
            previous: self.head.clone(),
            kind,
            data,
            sha256: String::new(),
        };
        event.sha256 = event.expected_hash()?;
        self.head = event.sha256.clone();
        self.next += 1;
        Ok(event)
    }
}

pub fn genesis(scope: &str) -> Value {
    json!({
        "schema": "institution-ledger/1", "institution": "longitudinal-custody-only", "version": 1,
        "model": {
            "id": "reserves/1",
            "states": (0..=120).map(|a| [a, 100 - a]).collect::<Vec<_>>(),
            "assumptions": ["synthetic integer reserves", "0 <= a <= 120", "a+b=100"],
        },
        "claim": {"id": "individual-reserves", "predicate": "both_nonnegative",
                  "question": "Are both reserves nonnegative?", "intended_use": "simulated release"},
        "scope": {"snapshot": scope, "units": "reserve-unit", "source": "synthetic-oracle", "adapter": "reserves/1"},
        "checker": "finite-institution/1", "observations": [],
        "proof": {"theorem": "total_threshold", "premises": []},
        "policy": {"version": "policy/1", "actor": "reviewer", "roles": {"reviewer": "releaser"},
                   "required_role": "releaser", "action": "simulate_release", "enabled": false},
        "waivers": [], "compute_limit": 1000
    })
}

pub struct RoundInput<'a> {
    pub memory: &'a [Memory],
    pub registry: Registry,
    pub scope: &'a str,
    pub round: u8,
    pub method: Method,
    pub budget: u8,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Round {
    pub round: u8,
    pub query: Query,
    pub method: Method,
    pub budget: u8,
    pub scope: String,
    pub registry: Registry,
    pub memory_before: Vec<Memory>,
    pub memory_after: Vec<Memory>,
    pub after_event: Assessment,
    pub before_repair: Assessment,
    pub after_acquisition: Assessment,
    pub after_retention: Assessment,
    #[serde(deserialize_with = "Option::deserialize")]
    pub certificate: Option<Certificate>,
    #[serde(deserialize_with = "Option::deserialize")]
    pub repair: Option<Repair>,
    #[serde(deserialize_with = "repair_journal")]
    pub repair_journal: Vec<Observation>,
    pub reads: Vec<Packet>,
    pub rejected_reports: Vec<Packet>,
    pub observation_units: u8,
    pub offered_reads: u8,
    pub repair_reads: u8,
    pub retained_state_bytes: usize,
    pub journal_events: Vec<Event>,
    pub journal_delta_bytes: usize,
    #[serde(deserialize_with = "Option::deserialize")]
    pub journal_head: Option<String>,
    #[serde(deserialize_with = "Option::deserialize")]
    pub journal_previous_head: Option<String>,
    pub policy_wall_ns: u64,
    pub policy_cpu_ns: u64,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub independent_check_wall_ns: Option<u64>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub episode: Option<usize>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub condition: Option<Condition>,
}

fn repair_journal<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<Vec<Observation>, D::Error> {
    let entries = Vec::<Value>::deserialize(deserializer)?;
    entries
        .into_iter()
        .map(|entry| {
            let fields = entry
                .as_object()
                .ok_or_else(|| serde::de::Error::custom("repair journal entry is not an object"))?;
            let expected = ["test", "outcome", "source", "context"];
            if fields.len() != expected.len()
                || !expected.iter().all(|&key| fields.contains_key(key))
            {
                return Err(serde::de::Error::custom("repair journal envelope differs"));
            }
            serde_json::from_value(entry).map_err(serde::de::Error::custom)
        })
        .collect()
}

impl Round {
    fn assessments(&self) -> [(Stage, &Assessment); 4] {
        [
            (Stage::AfterEvent, &self.after_event),
            (Stage::BeforeRepair, &self.before_repair),
            (Stage::AfterAcquisition, &self.after_acquisition),
            (Stage::AfterRetention, &self.after_retention),
        ]
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stage {
    AfterEvent,
    BeforeRepair,
    AfterAcquisition,
    AfterRetention,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct StageScore {
    pub correct: Vec<Query>,
    pub wrong: Vec<Query>,
    pub truth_in_family: bool,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetOutcome {
    Correct,
    Wrong,
    Unresolved,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct TruthLabel {
    pub stages: BTreeMap<Stage, StageScore>,
    pub new_correct: Vec<Query>,
    pub lost_correct: Vec<Query>,
    pub compaction_lost_correct: Vec<Query>,
    pub target_outcome: TargetOutcome,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub episode: Option<usize>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub round: Option<u8>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub world: Option<World>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EpisodeHeader {
    pub episode: usize,
    pub scope: String,
    pub condition: Condition,
    pub budget: u8,
    pub method: Method,
    #[serde(deserialize_with = "Option::deserialize")]
    pub ledger_genesis: Option<Value>,
}

pub struct Episode {
    pub rows: Vec<Round>,
    pub labels: Vec<TruthLabel>,
    pub ledger_genesis: Option<Value>,
}
