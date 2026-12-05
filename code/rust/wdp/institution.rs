//! Finite institution kernel: carrier, presentations, joint presentation, knowledge,
//! separation redundancy, and the ten forces of `institution-forces/v1`.
//!
//! The definitions mirror the 19L57G1 Lean sources read-only: `SigEq` and `pQ`
//! (`Derivation/Compression.lean`), `Knows`, `knows_iff_determined`, `knows_mono`
//! and `information` (`two_theorems` `Institution.lean`), `Exceeds`, `exceeds_iff`,
//! `correspondence_matters`, `aggregate_hides_exceeding`, `consensus_after_loss`
//! (`actor_institution` `Institution.lean`) and `determination_not_truth` (`Chain.lean`).
//!
//! Scope. Every object is a finite table. A presentation is a table of `u64` values
//! aligned to a sorted carrier; there are no closures or function types in the public
//! data. The Lean statements range over `Nat -> Nat`; here only the table on the
//! carrier exists, which is the part the Lean statements read. Off-carrier points are
//! refused, where the Lean `pQ` returns `0` for an off-carrier point with no match.
//!
//! Multiset semantics. An institution is an ordered list of presentations and
//! duplicates are allowed. `signature`, `sig_eq`, `pq`, `knows`, `exceeds` and
//! `class_count` depend only on the set of member tables, as in Lean. `redundancy`
//! and `robustness` count member positions, so a duplicated table counts twice. That
//! is the correct count for replacement of members (each position can be replaced
//! separately). It is not a count of independent sources.
//!
//! Exactness. No floating point. All sizes are bounded and refused above the bound.
//! All cost arithmetic is checked. Costs are declared by the caller, never invented.
//!
//! AuthorityEffect: None. Nothing here grants permission to act. `authorizes` reports
//! a rule's verdict on a table; it is a certificate-relative verdict, not correctness.
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use thiserror::Error;

/// Schema id of the base witness contract this module extends additively.
pub const WITNESS_SCHEMA: &str = "institution-witness-decision/v2";
/// Sibling schema id of the force request and response.
pub const FORCES_SCHEMA: &str = "institution-forces/v1";
/// Largest carrier. It is `2^12`, the number of states of twelve binary facts, which
/// is the largest case space the v2 witness slice admits (`n <= 12`).
pub const MAX_CARRIER_POINTS: usize = 4096;
/// Largest member list. The intelligence-community fixture has 23 agencies; 256 leaves
/// room for several instruments per agency while keeping every scan bounded.
pub const MAX_MEMBERS: usize = 256;
/// Bound on `pairs * max(members, 1)` for any all-pairs scan (`robustness`,
/// `knows_after_removal`). At the largest carrier this admits 31 members; at 1024
/// points it admits 512.
pub const MAX_PAIR_WORK: u64 = 1 << 28;
/// Largest declared cost of one force, the same bound as a v2 instrument cost.
pub const MAX_FORCE_COST: u64 = 1_000_000_000;
/// Largest number of steps in one request.
pub const MAX_STEPS: usize = 1024;
/// Largest number of named tables (targets, decisions) in one state.
pub const MAX_NAMED: usize = 64;
/// Largest byte length of a name.
pub const MAX_NAME_BYTES: usize = 128;

fn to_u64(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

/// Typed refusal. Every failure of this module is one of these, never a panic and
/// never a silent fallback.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, Error)]
#[serde(tag = "code", rename_all = "snake_case")]
pub enum Refusal {
    #[error("unsupported_schema: {found}")]
    UnsupportedSchema { found: String },
    #[error("carrier_too_large: {len} points, bound {bound}")]
    CarrierTooLarge { len: u64, bound: u64 },
    #[error("carrier_not_strictly_increasing at index {index}")]
    CarrierNotStrictlyIncreasing { index: u64 },
    #[error("too_many_members: {len}, bound {bound}")]
    TooManyMembers { len: u64, bound: u64 },
    #[error("too_many_steps: {len}, bound {bound}")]
    TooManySteps { len: u64, bound: u64 },
    #[error("too_many_named_tables: {len}, bound {bound}")]
    TooManyNamed { len: u64, bound: u64 },
    #[error("table_misaligned: {what} has {found} entries, carrier has {expected}")]
    TableMisaligned {
        what: String,
        expected: u64,
        found: u64,
    },
    #[error("point_not_on_carrier: {point}")]
    PointNotOnCarrier { point: u64 },
    #[error("point_already_on_carrier: {point}")]
    PointAlreadyOnCarrier { point: u64 },
    #[error("position_out_of_range: {position} of {len}")]
    PositionOutOfRange { position: u64, len: u64 },
    #[error("duplicate_position: {position}")]
    DuplicatePosition { position: u64 },
    #[error("empty_selection")]
    EmptySelection,
    #[error("work_bound_exceeded: required {required:?}, bound {bound}")]
    WorkBoundExceeded { required: Option<u64>, bound: u64 },
    #[error("cost_not_positive")]
    CostNotPositive,
    #[error("cost_above_bound: {cost}, bound {bound}")]
    CostAboveBound { cost: u64, bound: u64 },
    #[error("cost_overflow: spent {spent}, cost {cost}")]
    CostOverflow { spent: u64, cost: u64 },
    #[error("ledger_limit_exceeded: spent {spent}, cost {cost}, limit {limit}")]
    LedgerLimitExceeded { spent: u64, cost: u64, limit: u64 },
    #[error("name_invalid: {name:?}")]
    NameInvalid { name: String },
    #[error("duplicate_name: {name:?}")]
    DuplicateName { name: String },
    #[error("unknown_target: {name:?}")]
    UnknownTarget { name: String },
    #[error("no_retained_answer")]
    NoRetainedAnswer,
    #[error("aggregate_not_determined_by_members: points {x} and {y}")]
    AggregateNotDetermined { x: u64, y: u64 },
    #[error("not_a_budget_cut: current {current}, requested {requested}")]
    NotABudgetCut { current: u64, requested: u64 },
    #[error("ballot_map_invalid: member {member}")]
    BallotMapInvalid { member: u64 },
    #[error("ballot_map_not_total: member {member}, value {value}")]
    BallotMapNotTotal { member: u64, value: u64 },
    #[error("serialization_failed")]
    SerializationFailed,
    #[error("step_refused: step {index}: {cause}")]
    StepRefused { index: u64, cause: Box<Refusal> },
}

impl Refusal {
    /// Stable machine code of the refusal, the same string the JSON `code` field carries.
    pub fn code(&self) -> &'static str {
        match self {
            Refusal::UnsupportedSchema { .. } => "unsupported_schema",
            Refusal::CarrierTooLarge { .. } => "carrier_too_large",
            Refusal::CarrierNotStrictlyIncreasing { .. } => "carrier_not_strictly_increasing",
            Refusal::TooManyMembers { .. } => "too_many_members",
            Refusal::TooManySteps { .. } => "too_many_steps",
            Refusal::TooManyNamed { .. } => "too_many_named",
            Refusal::TableMisaligned { .. } => "table_misaligned",
            Refusal::PointNotOnCarrier { .. } => "point_not_on_carrier",
            Refusal::PointAlreadyOnCarrier { .. } => "point_already_on_carrier",
            Refusal::PositionOutOfRange { .. } => "position_out_of_range",
            Refusal::DuplicatePosition { .. } => "duplicate_position",
            Refusal::EmptySelection => "empty_selection",
            Refusal::WorkBoundExceeded { .. } => "work_bound_exceeded",
            Refusal::CostNotPositive => "cost_not_positive",
            Refusal::CostAboveBound { .. } => "cost_above_bound",
            Refusal::CostOverflow { .. } => "cost_overflow",
            Refusal::LedgerLimitExceeded { .. } => "ledger_limit_exceeded",
            Refusal::NameInvalid { .. } => "name_invalid",
            Refusal::DuplicateName { .. } => "duplicate_name",
            Refusal::UnknownTarget { .. } => "unknown_target",
            Refusal::NoRetainedAnswer => "no_retained_answer",
            Refusal::AggregateNotDetermined { .. } => "aggregate_not_determined",
            Refusal::NotABudgetCut { .. } => "not_a_budget_cut",
            Refusal::BallotMapInvalid { .. } => "ballot_map_invalid",
            Refusal::BallotMapNotTotal { .. } => "ballot_map_not_total",
            Refusal::SerializationFailed => "serialization_failed",
            Refusal::StepRefused { .. } => "step_refused",
        }
    }
}

// ---------------------------------------------------------------------------------
// Carrier, presentation, institution
// ---------------------------------------------------------------------------------

/// A finite carrier: strictly increasing `u64` points, at most [`MAX_CARRIER_POINTS`].
/// The Lean carrier is a list `D`; sorting and uniqueness make "the first element of
/// `D` with a given signature" the least such point.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Vec<u64>", into = "Vec<u64>")]
pub struct Carrier(Vec<u64>);

impl Carrier {
    pub fn new(points: Vec<u64>) -> Result<Self, Refusal> {
        if points.len() > MAX_CARRIER_POINTS {
            return Err(Refusal::CarrierTooLarge {
                len: to_u64(points.len()),
                bound: to_u64(MAX_CARRIER_POINTS),
            });
        }
        for (i, w) in points.windows(2).enumerate() {
            if w[0] >= w[1] {
                return Err(Refusal::CarrierNotStrictlyIncreasing {
                    index: to_u64(i + 1),
                });
            }
        }
        Ok(Carrier(points))
    }
    pub fn points(&self) -> &[u64] {
        &self.0
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// Index of `point`, if it is on the carrier.
    pub fn index_of(&self, point: u64) -> Option<usize> {
        self.0.binary_search(&point).ok()
    }
    fn require(&self, point: u64) -> Result<usize, Refusal> {
        self.index_of(point)
            .ok_or(Refusal::PointNotOnCarrier { point })
    }
}

impl TryFrom<Vec<u64>> for Carrier {
    type Error = Refusal;
    fn try_from(points: Vec<u64>) -> Result<Self, Refusal> {
        Carrier::new(points)
    }
}
impl From<Carrier> for Vec<u64> {
    fn from(c: Carrier) -> Vec<u64> {
        c.0
    }
}

/// A presentation: a finite table `carrier[i] -> values[i]`, aligned to a carrier.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Presentation {
    pub values: Vec<u64>,
}

impl Presentation {
    pub fn new(values: Vec<u64>) -> Self {
        Presentation { values }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct InstitutionData {
    carrier: Vec<u64>,
    members: Vec<Presentation>,
}

/// An institution: a carrier and an ordered list of presentations aligned to it.
/// Construction validates alignment and bounds, deserialization included.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "InstitutionData", into = "InstitutionData")]
pub struct Institution {
    carrier: Carrier,
    members: Vec<Presentation>,
}

impl TryFrom<InstitutionData> for Institution {
    type Error = Refusal;
    fn try_from(d: InstitutionData) -> Result<Self, Refusal> {
        Institution::new(Carrier::new(d.carrier)?, d.members)
    }
}
impl From<Institution> for InstitutionData {
    fn from(i: Institution) -> InstitutionData {
        InstitutionData {
            carrier: i.carrier.0,
            members: i.members,
        }
    }
}

fn check_len(what: &str, expected: usize, found: usize) -> Result<(), Refusal> {
    if expected == found {
        Ok(())
    } else {
        Err(Refusal::TableMisaligned {
            what: what.to_string(),
            expected: to_u64(expected),
            found: to_u64(found),
        })
    }
}

fn cmp_cols(cols: &[&[u64]], a: usize, b: usize) -> Ordering {
    for c in cols {
        match c[a].cmp(&c[b]) {
            Ordering::Equal => {}
            other => return other,
        }
    }
    Ordering::Equal
}

/// Indices `0..n` stably sorted by the column tuple. Equal tuples keep index order.
fn sorted_by_cols(cols: &[&[u64]], n: usize) -> Vec<usize> {
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&a, &b| cmp_cols(cols, a, b));
    idx
}

/// First pair (in sorted-run order) with equal column tuples and different `q`.
fn first_unresolved(cols: &[&[u64]], q: &[u64]) -> Option<(usize, usize)> {
    let idx = sorted_by_cols(cols, q.len());
    idx.windows(2)
        .find(|w| cmp_cols(cols, w[0], w[1]) == Ordering::Equal && q[w[0]] != q[w[1]])
        .map(|w| (w[0].min(w[1]), w[0].max(w[1])))
}

fn class_count_cols(cols: &[&[u64]], n: usize) -> usize {
    let idx = sorted_by_cols(cols, n);
    if idx.is_empty() {
        return 0;
    }
    1 + idx
        .windows(2)
        .filter(|w| cmp_cols(cols, w[0], w[1]) != Ordering::Equal)
        .count()
}

/// How `robustness` reports. `k` is the largest number of replaced members for which
/// the L1 condition holds.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Robustness {
    /// `q` is constant on the carrier: there is no `q`-relevant pair, so L1 holds for
    /// every `k`. This is a statement about the empty set of pairs, not a large number.
    Unbounded,
    /// Some `q`-distinct pair has redundancy 0, so `q` is not known and L1 fails
    /// already at `k = 0`. `pair` is the first such pair in carrier order.
    NotKnown { pair: (u64, u64) },
    /// The minimum redundancy over `q`-distinct pairs is `min_redundancy >= 1`, and
    /// `k = min_redundancy - 1`. `pair` is the first pair attaining the minimum.
    Bounded {
        k: u64,
        min_redundancy: u64,
        pair: (u64, u64),
    },
}

impl Robustness {
    /// Whether the L1 condition holds for `k` replaced members.
    pub fn holds_for(&self, k: u64) -> bool {
        match self {
            Robustness::Unbounded => true,
            Robustness::NotKnown { .. } => false,
            Robustness::Bounded { k: max, .. } => k <= *max,
        }
    }
}

/// Result of the L2(c) carrier-extension check.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtensionCheck {
    pub knows_before: bool,
    /// `q` takes one value on the signature class of the new point.
    pub class_constant: bool,
    /// `knows_before && class_constant`.
    pub knows_after: bool,
    /// An old point in the new point's class whose `q` value differs from the new one.
    pub conflicting_point: Option<u64>,
}

/// One new carrier point with its value in every member, in member order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstitutionExtension {
    pub point: u64,
    pub member_values: Vec<u64>,
}

/// A ballot value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Ballot {
    Aye,
    Nay,
    Abstain,
}

impl Ballot {
    /// Value code used in a compressed table: abstain 0, aye 1, nay 2.
    pub fn code(self) -> u64 {
        match self {
            Ballot::Abstain => 0,
            Ballot::Aye => 1,
            Ballot::Nay => 2,
        }
    }
}

/// A finite ballot map `f_m`: member value to ballot. Entries are strictly increasing
/// in `value` and must cover every value the member takes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BallotMap {
    pub entries: Vec<(u64, Ballot)>,
}

impl Institution {
    pub fn new(carrier: Carrier, members: Vec<Presentation>) -> Result<Self, Refusal> {
        if members.len() > MAX_MEMBERS {
            return Err(Refusal::TooManyMembers {
                len: to_u64(members.len()),
                bound: to_u64(MAX_MEMBERS),
            });
        }
        for (i, m) in members.iter().enumerate() {
            check_len(&format!("member {i}"), carrier.len(), m.values.len())?;
        }
        Ok(Institution { carrier, members })
    }

    pub fn carrier(&self) -> &Carrier {
        &self.carrier
    }
    pub fn members(&self) -> &[Presentation] {
        &self.members
    }

    fn cols(&self) -> Vec<&[u64]> {
        self.members.iter().map(|m| m.values.as_slice()).collect()
    }

    fn check_question(&self, q: &Presentation) -> Result<(), Refusal> {
        check_len("question", self.carrier.len(), q.values.len())
    }

    fn check_position(&self, position: usize) -> Result<(), Refusal> {
        if position < self.members.len() {
            Ok(())
        } else {
            Err(Refusal::PositionOutOfRange {
                position: to_u64(position),
                len: to_u64(self.members.len()),
            })
        }
    }

    fn check_positions(&self, positions: &[usize]) -> Result<(), Refusal> {
        let mut seen = BTreeSet::new();
        for &p in positions {
            self.check_position(p)?;
            if !seen.insert(p) {
                return Err(Refusal::DuplicatePosition {
                    position: to_u64(p),
                });
            }
        }
        Ok(())
    }

    /// Number of unordered carrier pairs times `max(members, 1)`, refused above
    /// [`MAX_PAIR_WORK`].
    fn pair_work(&self) -> Result<(), Refusal> {
        let n = to_u64(self.carrier.len());
        let pairs = n.saturating_mul(n.saturating_sub(1)) / 2;
        let m = to_u64(self.members.len()).max(1);
        match pairs.checked_mul(m) {
            Some(w) if w <= MAX_PAIR_WORK => Ok(()),
            other => Err(Refusal::WorkBoundExceeded {
                required: other,
                bound: MAX_PAIR_WORK,
            }),
        }
    }

    /// The signature of the carrier point at `index`: the answers in member order
    /// (`sigList` in Lean).
    pub fn signature_at(&self, index: usize) -> Result<Vec<u64>, Refusal> {
        if index >= self.carrier.len() {
            return Err(Refusal::PositionOutOfRange {
                position: to_u64(index),
                len: to_u64(self.carrier.len()),
            });
        }
        Ok(self.members.iter().map(|m| m.values[index]).collect())
    }

    /// The signature of `point`.
    pub fn signature(&self, point: u64) -> Result<Vec<u64>, Refusal> {
        self.signature_at(self.carrier.require(point)?)
    }

    /// `SigEq`: the two points agree on every member.
    pub fn sig_eq(&self, x: u64, y: u64) -> Result<bool, Refusal> {
        let (i, j) = (self.carrier.require(x)?, self.carrier.require(y)?);
        Ok(self.members.iter().all(|m| m.values[i] == m.values[j]))
    }

    /// Carrier index of `pQ D Q x`: the first carrier point with the same signature.
    pub fn pq_index(&self, point: u64) -> Result<usize, Refusal> {
        let i = self.carrier.require(point)?;
        Ok(self.representatives()[i])
    }

    /// `pQ D Q x`: the least carrier point whose signature equals that of `x`.
    pub fn pq(&self, point: u64) -> Result<u64, Refusal> {
        Ok(self.carrier.0[self.pq_index(point)?])
    }

    /// The whole joint presentation as a table aligned to the carrier.
    pub fn pq_table(&self) -> Presentation {
        Presentation::new(
            self.representatives()
                .into_iter()
                .map(|r| self.carrier.0[r])
                .collect(),
        )
    }

    fn representatives(&self) -> Vec<usize> {
        let cols = self.cols();
        let n = self.carrier.len();
        let idx = sorted_by_cols(&cols, n);
        let mut rep = vec![0usize; n];
        let mut current = 0usize;
        for (k, &i) in idx.iter().enumerate() {
            if k == 0 || cmp_cols(&cols, idx[k - 1], i) != Ordering::Equal {
                current = i;
            }
            rep[i] = current;
        }
        rep
    }

    /// `classCount`: the number of distinct signatures over the carrier.
    pub fn class_count(&self) -> u64 {
        to_u64(class_count_cols(&self.cols(), self.carrier.len()))
    }

    /// `Knows`: `q` factors through the joint presentation. By `knows_iff_determined`
    /// this is: points with equal signature have equal `q`.
    pub fn knows(&self, q: &Presentation) -> Result<bool, Refusal> {
        self.check_question(q)?;
        Ok(first_unresolved(&self.cols(), &q.values).is_none())
    }

    /// A pair of carrier points with equal signature and different `q`, if any.
    pub fn unresolved_pair(&self, q: &Presentation) -> Result<Option<(u64, u64)>, Refusal> {
        self.check_question(q)?;
        Ok(first_unresolved(&self.cols(), &q.values)
            .map(|(a, b)| (self.carrier.0[a], self.carrier.0[b])))
    }

    /// Whether the single member at `position` knows `q`.
    pub fn member_knows(&self, position: usize, q: &Presentation) -> Result<bool, Refusal> {
        self.check_question(q)?;
        self.check_position(position)?;
        let cols = [self.members[position].values.as_slice()];
        Ok(first_unresolved(&cols, &q.values).is_none())
    }

    /// `Exceeds`: the institution knows `q` and no single member does. The empty
    /// institution exceeds exactly on constant `q` (Lean `exceeds_nil_iff`).
    pub fn exceeds(&self, q: &Presentation) -> Result<bool, Refusal> {
        if !self.knows(q)? {
            return Ok(false);
        }
        for p in 0..self.members.len() {
            if self.member_knows(p, q)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Separation redundancy `r_Q(x, y)`: the number of member positions that tell the
    /// two points apart.
    pub fn redundancy(&self, x: u64, y: u64) -> Result<u64, Refusal> {
        let (i, j) = (self.carrier.require(x)?, self.carrier.require(y)?);
        Ok(self.redundancy_at(i, j))
    }

    fn redundancy_at(&self, i: usize, j: usize) -> u64 {
        to_u64(
            self.members
                .iter()
                .filter(|m| m.values[i] != m.values[j])
                .count(),
        )
    }

    /// L1 robustness of `q`: the largest `k` such that every replacement of at most
    /// `k` members leaves `q` known, which is `min redundancy - 1` over `q`-distinct
    /// pairs. See [`Robustness`] for the empty-pair and not-known cases.
    pub fn robustness(&self, q: &Presentation) -> Result<Robustness, Refusal> {
        self.check_question(q)?;
        self.pair_work()?;
        let n = self.carrier.len();
        let mut best: Option<(u64, usize, usize)> = None;
        for i in 0..n {
            for j in (i + 1)..n {
                if q.values[i] == q.values[j] {
                    continue;
                }
                let r = self.redundancy_at(i, j);
                if r == 0 {
                    return Ok(Robustness::NotKnown {
                        pair: (self.carrier.0[i], self.carrier.0[j]),
                    });
                }
                if best.is_none_or(|(b, _, _)| r < b) {
                    best = Some((r, i, j));
                }
            }
        }
        Ok(match best {
            None => Robustness::Unbounded,
            Some((r, i, j)) => Robustness::Bounded {
                k: r - 1,
                min_redundancy: r,
                pair: (self.carrier.0[i], self.carrier.0[j]),
            },
        })
    }

    /// L2(b), F1 side. Whether `q` is known after the members at `affected` are
    /// removed, computed pairwise: every `q`-distinct pair keeps a separator outside
    /// `affected`. This is the L1 condition for the affected members.
    pub fn knows_after_removal(
        &self,
        q: &Presentation,
        affected: &[usize],
    ) -> Result<bool, Refusal> {
        self.check_question(q)?;
        self.check_positions(affected)?;
        self.pair_work()?;
        let removed: BTreeSet<usize> = affected.iter().copied().collect();
        let n = self.carrier.len();
        for i in 0..n {
            for j in (i + 1)..n {
                if q.values[i] == q.values[j] {
                    continue;
                }
                let kept = self
                    .members
                    .iter()
                    .enumerate()
                    .any(|(p, m)| !removed.contains(&p) && m.values[i] != m.values[j]);
                if !kept {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Sub-institution of the members at `positions`, in the order given.
    pub fn select_members(&self, positions: &[usize]) -> Result<Institution, Refusal> {
        self.check_positions(positions)?;
        let members = positions.iter().map(|&p| self.members[p].clone()).collect();
        Institution::new(self.carrier.clone(), members)
    }

    /// F2 operator: append a member.
    pub fn with_appended(&self, member: Presentation) -> Result<Institution, Refusal> {
        let mut members = self.members.clone();
        members.push(member);
        Institution::new(self.carrier.clone(), members)
    }

    /// F1 operator: remove the members at `positions`.
    pub fn without_members(&self, positions: &[usize]) -> Result<Institution, Refusal> {
        self.check_positions(positions)?;
        let drop: BTreeSet<usize> = positions.iter().copied().collect();
        let members = self
            .members
            .iter()
            .enumerate()
            .filter(|(p, _)| !drop.contains(p))
            .map(|(_, m)| m.clone())
            .collect();
        Institution::new(self.carrier.clone(), members)
    }

    /// F10 operator: replace the member at `position`.
    pub fn with_replaced(
        &self,
        position: usize,
        member: Presentation,
    ) -> Result<Institution, Refusal> {
        self.check_position(position)?;
        let mut members = self.members.clone();
        members[position] = member;
        Institution::new(self.carrier.clone(), members)
    }

    /// F3 operator: the member at `position` reads its data through `sigma`, a table
    /// aligned to the carrier whose entries are carrier points. The new value at
    /// carrier index `i` is the old value at `sigma[i]` (Lean `fun x => p (sigma x)`).
    pub fn with_relabelled(&self, position: usize, sigma: &[u64]) -> Result<Institution, Refusal> {
        self.check_position(position)?;
        check_len("sigma", self.carrier.len(), sigma.len())?;
        let old = &self.members[position].values;
        let mut values = Vec::with_capacity(sigma.len());
        for &s in sigma {
            values.push(old[self.carrier.require(s)?]);
        }
        self.with_replaced(position, Presentation::new(values))
    }

    /// F7 operator: add one carrier point with its member values.
    pub fn with_extended_carrier(
        &self,
        ext: &InstitutionExtension,
    ) -> Result<Institution, Refusal> {
        check_len("member_values", self.members.len(), ext.member_values.len())?;
        let at = self.insert_index(ext.point)?;
        let mut points = self.carrier.0.clone();
        points.insert(at, ext.point);
        let members = self
            .members
            .iter()
            .zip(&ext.member_values)
            .map(|(m, &v)| {
                let mut values = m.values.clone();
                values.insert(at, v);
                Presentation::new(values)
            })
            .collect();
        Institution::new(Carrier::new(points)?, members)
    }

    fn insert_index(&self, point: u64) -> Result<usize, Refusal> {
        match self.carrier.0.binary_search(&point) {
            Ok(_) => Err(Refusal::PointAlreadyOnCarrier { point }),
            Err(at) => Ok(at),
        }
    }

    /// L2(c) as a finite check. After adding `ext.point` with `q` value `q_value`, `q`
    /// is known iff it was known and `q` is constant on the new point's signature class.
    pub fn knows_after_carrier_extension(
        &self,
        q: &Presentation,
        ext: &InstitutionExtension,
        q_value: u64,
    ) -> Result<ExtensionCheck, Refusal> {
        self.check_question(q)?;
        check_len("member_values", self.members.len(), ext.member_values.len())?;
        self.insert_index(ext.point)?;
        let knows_before = self.knows(q)?;
        let conflicting_point = (0..self.carrier.len())
            .find(|&i| {
                self.members
                    .iter()
                    .zip(&ext.member_values)
                    .all(|(m, &v)| m.values[i] == v)
                    && q.values[i] != q_value
            })
            .map(|i| self.carrier.0[i]);
        let class_constant = conflicting_point.is_none();
        Ok(ExtensionCheck {
            knows_before,
            class_constant,
            knows_after: knows_before && class_constant,
            conflicting_point,
        })
    }

    /// L3: the institution of ballots `f_m o m`, one ballot map per member in member
    /// order. Ballot values are coded by [`Ballot::code`].
    pub fn ballot_compress(&self, maps: &[BallotMap]) -> Result<Institution, Refusal> {
        check_len("ballot maps", self.members.len(), maps.len())?;
        let mut members = Vec::with_capacity(maps.len());
        for (p, (m, map)) in self.members.iter().zip(maps).enumerate() {
            let member = to_u64(p);
            if map.entries.windows(2).any(|w| w[0].0 >= w[1].0) {
                return Err(Refusal::BallotMapInvalid { member });
            }
            let mut values = Vec::with_capacity(m.values.len());
            for &v in &m.values {
                let at = map
                    .entries
                    .binary_search_by(|e| e.0.cmp(&v))
                    .map_err(|_| Refusal::BallotMapNotTotal { member, value: v })?;
                values.push(map.entries[at].1.code());
            }
            members.push(Presentation::new(values));
        }
        Institution::new(self.carrier.clone(), members)
    }
}

/// `Corr`: `q` agrees with `t` at every carrier point.
pub fn corr(q: &Presentation, t: &Presentation) -> Result<bool, Refusal> {
    check_len("target", q.values.len(), t.values.len())?;
    Ok(q.values == t.values)
}

/// Bridge from the base contract: read the instruments of an
/// `institution-witness-decision/v2` request as the members of an institution.
///
/// The carrier points are the state positions `0..n` in request order. Members follow
/// instrument name order, and each instrument's outcome labels are coded by their rank
/// among that instrument's distinct labels in sorted order (only the partition of the
/// states matters to every function in this module). The declared instrument costs are
/// returned beside the institution, in the same order; nothing here prices them.
/// Admission limits of the base contract (at most 12 states and 10 instruments) are
/// applied by the base `solve`, not here; this bridge applies only this module's bounds.
pub fn institution_from_witness_request(
    request: &crate::action_observation::Request,
) -> Result<(Institution, Vec<(String, u64)>), Refusal> {
    if request.schema != WITNESS_SCHEMA {
        return Err(Refusal::UnsupportedSchema {
            found: request.schema.clone(),
        });
    }
    let carrier = Carrier::new((0..to_u64(request.states.len())).collect())?;
    let mut members = Vec::with_capacity(request.instruments.len());
    let mut costs = Vec::with_capacity(request.instruments.len());
    for (name, instrument) in &request.instruments {
        let mut labels = Vec::with_capacity(request.states.len());
        for state in &request.states {
            labels.push(instrument.outcomes.get(state).ok_or_else(|| {
                Refusal::TableMisaligned {
                    what: format!("instrument {name} outcome for state {state}"),
                    expected: 1,
                    found: 0,
                }
            })?);
        }
        let distinct: BTreeSet<&String> = labels.iter().copied().collect();
        let ranked: Vec<&String> = distinct.into_iter().collect();
        let values = labels
            .iter()
            .map(|l| to_u64(ranked.iter().position(|r| r == l).unwrap_or(0)))
            .collect();
        members.push(Presentation::new(values));
        costs.push((name.clone(), instrument.cost));
    }
    Ok((Institution::new(carrier, members)?, costs))
}

// ---------------------------------------------------------------------------------
// Forces F1-F10
// ---------------------------------------------------------------------------------

/// A named table: a target, a decision question, or a retained answer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NamedTable {
    pub name: String,
    pub table: Presentation,
}

/// Retention: the answer kept and the evidence tables kept beside it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Retention {
    pub answer: Option<NamedTable>,
    pub evidence: Vec<Presentation>,
}

/// What a rule authorizes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RuleScope {
    /// Authorizes exactly the known claims (the Lean `ScopedSound` knowledge test).
    KnowledgeTest,
    /// Authorizes every claim. Stated so that F8 has a rule to change to.
    Unscoped,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub id: String,
    pub scope: RuleScope,
}

/// Spend ledger. `spent` is the checked sum of declared costs; `steps` counts forces.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ledger {
    pub spent: u64,
    pub limit: u64,
    pub steps: u64,
}

impl Ledger {
    fn charge(&self, cost: u64) -> Result<Ledger, Refusal> {
        if cost == 0 {
            return Err(Refusal::CostNotPositive);
        }
        if cost > MAX_FORCE_COST {
            return Err(Refusal::CostAboveBound {
                cost,
                bound: MAX_FORCE_COST,
            });
        }
        let spent = self.spent.checked_add(cost).ok_or(Refusal::CostOverflow {
            spent: self.spent,
            cost,
        })?;
        if spent > self.limit {
            return Err(Refusal::LedgerLimitExceeded {
                spent: self.spent,
                cost,
                limit: self.limit,
            });
        }
        let steps = self.steps.checked_add(1).ok_or(Refusal::CostOverflow {
            spent: self.steps,
            cost: 1,
        })?;
        Ok(Ledger {
            spent,
            limit: self.limit,
            steps,
        })
    }
}

/// The state the forces act on: `(D, Q)` in `institution`, the admitted truth targets,
/// the decision questions, the retention, the rule, and the probe budget. A target is
/// an explicitly admitted table; it is never an oracle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForceState {
    pub institution: Institution,
    pub targets: Vec<NamedTable>,
    pub decisions: Vec<NamedTable>,
    pub retention: Retention,
    pub rule: Rule,
    pub probe_budget: u64,
    pub ledger: Ledger,
}

fn check_name(name: &str) -> Result<(), Refusal> {
    if name.is_empty() || name.len() > MAX_NAME_BYTES || name.chars().any(char::is_control) {
        Err(Refusal::NameInvalid {
            name: name.to_string(),
        })
    } else {
        Ok(())
    }
}

fn check_named(what: &str, list: &[NamedTable], n: usize) -> Result<(), Refusal> {
    if list.len() > MAX_NAMED {
        return Err(Refusal::TooManyNamed {
            len: to_u64(list.len()),
            bound: to_u64(MAX_NAMED),
        });
    }
    let mut seen = BTreeSet::new();
    for t in list {
        check_name(&t.name)?;
        if !seen.insert(t.name.as_str()) {
            return Err(Refusal::DuplicateName {
                name: t.name.clone(),
            });
        }
        check_len(&format!("{what} {}", t.name), n, t.table.values.len())?;
    }
    Ok(())
}

impl ForceState {
    /// A state with no targets, decisions or retained evidence.
    pub fn new(institution: Institution, rule: Rule, probe_budget: u64, ledger_limit: u64) -> Self {
        ForceState {
            institution,
            targets: Vec::new(),
            decisions: Vec::new(),
            retention: Retention::default(),
            rule,
            probe_budget,
            ledger: Ledger {
                spent: 0,
                limit: ledger_limit,
                steps: 0,
            },
        }
    }

    /// Retain every current member as evidence and `answer` as the kept answer.
    pub fn retain_all(mut self, answer: NamedTable) -> Self {
        self.retention = Retention {
            answer: Some(answer),
            evidence: self.institution.members().to_vec(),
        };
        self
    }

    /// Check alignment, names and bounds of every part of the state.
    pub fn validate(&self) -> Result<(), Refusal> {
        let n = self.institution.carrier().len();
        check_named("target", &self.targets, n)?;
        check_named("decision", &self.decisions, n)?;
        check_name(&self.rule.id)?;
        if self.retention.evidence.len() > MAX_MEMBERS {
            return Err(Refusal::TooManyMembers {
                len: to_u64(self.retention.evidence.len()),
                bound: to_u64(MAX_MEMBERS),
            });
        }
        for (i, e) in self.retention.evidence.iter().enumerate() {
            check_len(&format!("evidence {i}"), n, e.values.len())?;
        }
        if let Some(a) = &self.retention.answer {
            check_name(&a.name)?;
            check_len("retained answer", n, a.table.values.len())?;
        }
        Ok(())
    }

    /// The rule's verdict on `q`. Authorization is relative to the certificate, not to a
    /// target (Lean `authorization_not_correctness`).
    pub fn authorizes(&self, q: &Presentation) -> Result<bool, Refusal> {
        match self.rule.scope {
            RuleScope::KnowledgeTest => self.institution.knows(q),
            RuleScope::Unscoped => {
                check_len("question", self.institution.carrier().len(), q.values.len())?;
                Ok(true)
            }
        }
    }

    fn retained_institution(&self) -> Result<Institution, Refusal> {
        let mut members = self.retention.evidence.clone();
        if let Some(a) = &self.retention.answer {
            members.push(a.table.clone());
        }
        Institution::new(self.institution.carrier().clone(), members)
    }

    /// Number of classes the retained answer and evidence cut the carrier into.
    pub fn retained_class_count(&self) -> Result<u64, Refusal> {
        Ok(self.retained_institution()?.class_count())
    }

    /// Whether the retained answer and evidence still determine `q`.
    pub fn retained_knows(&self, q: &Presentation) -> Result<bool, Refusal> {
        self.retained_institution()?.knows(q)
    }

    fn target(&self, name: &str) -> Result<&NamedTable, Refusal> {
        self.targets
            .iter()
            .find(|t| t.name == name)
            .ok_or_else(|| Refusal::UnknownTarget {
                name: name.to_string(),
            })
    }

    /// Whether `q` agrees with the admitted target `name` on the carrier.
    pub fn corr_target(&self, q: &Presentation, name: &str) -> Result<bool, Refusal> {
        corr(q, &self.target(name)?.table)
    }
}

/// The force a receipt records.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ForceId {
    F1,
    F2,
    F3,
    F4,
    F5,
    F6,
    F7,
    F8,
    F9,
    F10,
    /// Target admission, the operation behind L2(d). It is not one of F1-F10.
    TargetAdmission,
}

/// What a force can do to `Knows` of a decision on the live institution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KnowsEffect {
    /// The live institution is untouched.
    Unchanged,
    /// Knowledge can be gained and never lost (`knows_mono`).
    NeverLoses,
    /// Knowledge can be lost; the decision needs re-review.
    MayLose,
}

impl ForceId {
    pub fn knows_effect(self) -> KnowsEffect {
        match self {
            ForceId::F5 | ForceId::F8 | ForceId::F9 => KnowsEffect::Unchanged,
            ForceId::F2 | ForceId::F6 | ForceId::TargetAdmission => KnowsEffect::NeverLoses,
            ForceId::F1 | ForceId::F3 | ForceId::F4 | ForceId::F7 | ForceId::F10 => {
                KnowsEffect::MayLose
            }
        }
    }
}

/// Exact facts about one force application.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ForceDetail {
    Withdraw {
        position: u64,
        class_count_before: u64,
        class_count_after: u64,
    },
    Recruit {
        class_count_before: u64,
        class_count_after: u64,
    },
    CorrespondenceLoss {
        position: u64,
        points_changed: Vec<u64>,
        class_count_before: u64,
        class_count_after: u64,
    },
    Aggregate {
        positions: Vec<u64>,
        class_count_before: u64,
        class_count_after: u64,
    },
    RetentionTruncation {
        evidence_dropped: u64,
        retained_class_count_before: u64,
        retained_class_count_after: u64,
    },
    TrustedFalseSource {
        target: String,
        disagreement_points: Vec<u64>,
        class_count_before: u64,
        class_count_after: u64,
    },
    CarrierChange {
        point: u64,
        class_count_before: u64,
        class_count_after: u64,
    },
    RuleChange {
        previous_rule_id: String,
        rule_id: String,
        previous_scope: RuleScope,
        scope: RuleScope,
    },
    BudgetCut {
        pairs_total: u64,
        budget_before: u64,
        budget_after: u64,
        below_pair_bound_before: bool,
        below_pair_bound_after: bool,
    },
    Manipulation {
        position: u64,
        points_changed: Vec<u64>,
        class_count_before: u64,
        class_count_after: u64,
    },
    TargetAdmission {
        name: String,
        as_member: bool,
        class_count_before: u64,
        class_count_after: u64,
    },
}

/// Receipt of one force: declared cost, ledger after, and digests binding the states.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForceReceipt {
    pub schema: String,
    pub force: ForceId,
    pub step: u64,
    pub cost: u64,
    pub spent_after: u64,
    pub before_sha256: String,
    pub after_sha256: String,
    pub detail: ForceDetail,
    pub authority_effect: String,
}

/// Digest of a state: SHA-256 of its JSON serialization (struct field order).
pub fn state_digest(state: &ForceState) -> Result<String, Refusal> {
    let bytes = serde_json::to_vec(state).map_err(|_| Refusal::SerializationFailed)?;
    Ok(format!("{:x}", Sha256::digest(bytes)))
}

fn finish(
    before: &ForceState,
    mut after: ForceState,
    force: ForceId,
    cost: u64,
    detail: ForceDetail,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    after.ledger = before.ledger.charge(cost)?;
    after.validate()?;
    let receipt = ForceReceipt {
        schema: FORCES_SCHEMA.to_string(),
        force,
        step: after.ledger.steps,
        cost,
        spent_after: after.ledger.spent,
        before_sha256: state_digest(before)?,
        after_sha256: state_digest(&after)?,
        detail,
        authority_effect: "None".to_string(),
    };
    Ok((after, receipt))
}

fn position_of(p: u64) -> Result<usize, Refusal> {
    usize::try_from(p).map_err(|_| Refusal::PositionOutOfRange {
        position: p,
        len: 0,
    })
}

fn changed_points(carrier: &Carrier, old: &[u64], new: &[u64]) -> Vec<u64> {
    carrier
        .points()
        .iter()
        .zip(old.iter().zip(new))
        .filter(|(_, (a, b))| a != b)
        .map(|(&x, _)| x)
        .collect()
}

/// F1, withdrawal or member loss: `Q -> Q \ {m}`. Can destroy `Knows`.
pub fn f1_withdraw_member(
    state: &ForceState,
    position: u64,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    let at = position_of(position)?;
    let institution = state.institution.without_members(&[at])?;
    let detail = ForceDetail::Withdraw {
        position,
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    let mut next = state.clone();
    next.institution = institution;
    finish(state, next, ForceId::F1, cost, detail)
}

/// F2, recruitment of a new source: `Q -> Q ++ [m]`. Never destroys `Knows`.
pub fn f2_recruit_member(
    state: &ForceState,
    member: Presentation,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    let institution = state.institution.with_appended(member)?;
    let detail = ForceDetail::Recruit {
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    let mut next = state.clone();
    next.institution = institution;
    finish(state, next, ForceId::F2, cost, detail)
}

/// F3, correspondence loss: the member at `position` is relabelled by `sigma`.
pub fn f3_correspondence_loss(
    state: &ForceState,
    position: u64,
    sigma: &[u64],
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    let at = position_of(position)?;
    let institution = state.institution.with_relabelled(at, sigma)?;
    let points_changed = changed_points(
        state.institution.carrier(),
        &state.institution.members()[at].values,
        &institution.members()[at].values,
    );
    let detail = ForceDetail::CorrespondenceLoss {
        position,
        points_changed,
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    let mut next = state.clone();
    next.institution = institution;
    finish(state, next, ForceId::F3, cost, detail)
}

/// F4, aggregation or compression: the members at `positions` are replaced by one
/// aggregate member, inserted at the least replaced position. The aggregate must be
/// determined by the replaced members (a function of their joint signature); otherwise
/// the force is refused, since an undetermined table is not an aggregate of them.
pub fn f4_aggregate_members(
    state: &ForceState,
    positions: &[u64],
    aggregate: Presentation,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    if positions.is_empty() {
        return Err(Refusal::EmptySelection);
    }
    let at: Vec<usize> = positions
        .iter()
        .map(|&p| position_of(p))
        .collect::<Result<_, _>>()?;
    let replaced = state.institution.select_members(&at)?;
    if let Some((x, y)) = replaced.unresolved_pair(&aggregate)? {
        return Err(Refusal::AggregateNotDetermined { x, y });
    }
    let first = at.iter().copied().min().unwrap_or(0);
    let mut members: Vec<Presentation> = Vec::new();
    for (p, m) in state.institution.members().iter().enumerate() {
        if p == first {
            members.push(aggregate.clone());
        }
        if !at.contains(&p) {
            members.push(m.clone());
        }
    }
    let institution = Institution::new(state.institution.carrier().clone(), members)?;
    let detail = ForceDetail::Aggregate {
        positions: positions.to_vec(),
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    let mut next = state.clone();
    next.institution = institution;
    finish(state, next, ForceId::F4, cost, detail)
}

/// F5, retention truncation: keep the answer, drop the evidence.
pub fn f5_retention_truncation(
    state: &ForceState,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    if state.retention.answer.is_none() {
        return Err(Refusal::NoRetainedAnswer);
    }
    let mut next = state.clone();
    let dropped = to_u64(next.retention.evidence.len());
    next.retention.evidence.clear();
    let detail = ForceDetail::RetentionTruncation {
        evidence_dropped: dropped,
        retained_class_count_before: state.retained_class_count()?,
        retained_class_count_after: next.retained_class_count()?,
    };
    finish(state, next, ForceId::F5, cost, detail)
}

/// F6, trusted false source: admit `source` as a member and measure it against the
/// admitted target `target`. Determination can only grow; agreement with the target is
/// reported, not assumed. The receipt lists the points where the source disagrees.
pub fn f6_trusted_false_source(
    state: &ForceState,
    source: Presentation,
    target: &str,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    let t = state.target(target)?.table.clone();
    check_len("source", t.values.len(), source.values.len())?;
    let disagreement_points =
        changed_points(state.institution.carrier(), &source.values, &t.values);
    let institution = state.institution.with_appended(source)?;
    let detail = ForceDetail::TrustedFalseSource {
        target: target.to_string(),
        disagreement_points,
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    let mut next = state.clone();
    next.institution = institution;
    finish(state, next, ForceId::F6, cost, detail)
}

/// A carrier extension of a whole state: the new point's value in every aligned table,
/// each list in the order of the state's own list.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForceExtension {
    pub point: u64,
    pub member_values: Vec<u64>,
    pub target_values: Vec<u64>,
    pub decision_values: Vec<u64>,
    pub evidence_values: Vec<u64>,
    pub answer_value: Option<u64>,
}

fn insert_value(p: &Presentation, at: usize, v: u64) -> Presentation {
    let mut values = p.values.clone();
    values.insert(at, v);
    Presentation::new(values)
}

/// F7, carrier change: `D -> D ++ [x]` (inserted in sorted position). Can destroy
/// `Knows` when the new point falls in an old signature class with another `q` value.
pub fn f7_carrier_change(
    state: &ForceState,
    ext: &ForceExtension,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    check_len(
        "target_values",
        state.targets.len(),
        ext.target_values.len(),
    )?;
    check_len(
        "decision_values",
        state.decisions.len(),
        ext.decision_values.len(),
    )?;
    check_len(
        "evidence_values",
        state.retention.evidence.len(),
        ext.evidence_values.len(),
    )?;
    if state.retention.answer.is_some() != ext.answer_value.is_some() {
        return Err(Refusal::TableMisaligned {
            what: "answer_value".to_string(),
            expected: u64::from(state.retention.answer.is_some()),
            found: u64::from(ext.answer_value.is_some()),
        });
    }
    let institution = state
        .institution
        .with_extended_carrier(&InstitutionExtension {
            point: ext.point,
            member_values: ext.member_values.clone(),
        })?;
    let at = institution
        .carrier()
        .index_of(ext.point)
        .ok_or(Refusal::PointNotOnCarrier { point: ext.point })?;
    let mut next = state.clone();
    for (t, &v) in next.targets.iter_mut().zip(&ext.target_values) {
        t.table = insert_value(&t.table, at, v);
    }
    for (d, &v) in next.decisions.iter_mut().zip(&ext.decision_values) {
        d.table = insert_value(&d.table, at, v);
    }
    for (e, &v) in next.retention.evidence.iter_mut().zip(&ext.evidence_values) {
        *e = insert_value(e, at, v);
    }
    if let (Some(a), Some(v)) = (next.retention.answer.as_mut(), ext.answer_value) {
        a.table = insert_value(&a.table, at, v);
    }
    let detail = ForceDetail::CarrierChange {
        point: ext.point,
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    next.institution = institution;
    finish(state, next, ForceId::F7, cost, detail)
}

/// F8, rule change: `Rule -> Rule'`. The live institution is untouched, so `Knows` is
/// unchanged and only the authorization verdict can move.
pub fn f8_rule_change(
    state: &ForceState,
    rule: Rule,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    check_name(&rule.id)?;
    let detail = ForceDetail::RuleChange {
        previous_rule_id: state.rule.id.clone(),
        rule_id: rule.id.clone(),
        previous_scope: state.rule.scope,
        scope: rule.scope,
    };
    let mut next = state.clone();
    next.rule = rule;
    finish(state, next, ForceId::F8, cost, detail)
}

/// Number of unordered carrier pairs, `|allPairs n|`.
pub fn pairs_total(n: usize) -> u64 {
    let n = to_u64(n);
    n.saturating_mul(n.saturating_sub(1)) / 2
}

/// F9, budget cut: fewer probes. The new budget must be strictly smaller. The receipt
/// states whether the budget is below `|allPairs n|`, the bound under which some actor
/// is not sharp (Lean `acquisition_cost_exact` direction).
pub fn f9_budget_cut(
    state: &ForceState,
    probe_budget: u64,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    if probe_budget >= state.probe_budget {
        return Err(Refusal::NotABudgetCut {
            current: state.probe_budget,
            requested: probe_budget,
        });
    }
    let total = pairs_total(state.institution.carrier().len());
    let detail = ForceDetail::BudgetCut {
        pairs_total: total,
        budget_before: state.probe_budget,
        budget_after: probe_budget,
        below_pair_bound_before: state.probe_budget < total,
        below_pair_bound_after: probe_budget < total,
    };
    let mut next = state.clone();
    next.probe_budget = probe_budget;
    finish(state, next, ForceId::F9, cost, detail)
}

/// F10, member manipulation: replace the member at `position` by `replacement`.
pub fn f10_manipulate_member(
    state: &ForceState,
    position: u64,
    replacement: Presentation,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    let at = position_of(position)?;
    let institution = state.institution.with_replaced(at, replacement)?;
    let points_changed = changed_points(
        state.institution.carrier(),
        &state.institution.members()[at].values,
        &institution.members()[at].values,
    );
    let detail = ForceDetail::Manipulation {
        position,
        points_changed,
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    let mut next = state.clone();
    next.institution = institution;
    finish(state, next, ForceId::F10, cost, detail)
}

/// Target admission (L2(d)). The target is recorded as an explicit table. With
/// `as_member` it is also appended to `Q`, which is the price of truth: then any claim
/// that agrees with it is known (Lean `truth_from_admitted_target`). Without it the
/// target changes no `Knows` and can only expose that a known claim disagrees with it.
pub fn admit_target(
    state: &ForceState,
    target: NamedTable,
    as_member: bool,
    cost: u64,
) -> Result<(ForceState, ForceReceipt), Refusal> {
    state.validate()?;
    check_name(&target.name)?;
    if state.targets.iter().any(|t| t.name == target.name) {
        return Err(Refusal::DuplicateName { name: target.name });
    }
    let mut next = state.clone();
    let institution = if as_member {
        state.institution.with_appended(target.table.clone())?
    } else {
        state.institution.clone()
    };
    let detail = ForceDetail::TargetAdmission {
        name: target.name.clone(),
        as_member,
        class_count_before: state.institution.class_count(),
        class_count_after: institution.class_count(),
    };
    next.targets.push(target);
    next.institution = institution;
    finish(state, next, ForceId::TargetAdmission, cost, detail)
}

// ---------------------------------------------------------------------------------
// Steps, replay, and the institution-forces/v1 request and response
// ---------------------------------------------------------------------------------

/// One force application as data, so a run replays from the initial state.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "force", deny_unknown_fields)]
pub enum ForceStep {
    #[serde(rename = "f1_withdraw")]
    F1Withdraw { position: u64, cost: u64 },
    #[serde(rename = "f2_recruit")]
    F2Recruit { member: Presentation, cost: u64 },
    #[serde(rename = "f3_correspondence_loss")]
    F3CorrespondenceLoss {
        position: u64,
        sigma: Vec<u64>,
        cost: u64,
    },
    #[serde(rename = "f4_aggregate")]
    F4Aggregate {
        positions: Vec<u64>,
        aggregate: Presentation,
        cost: u64,
    },
    #[serde(rename = "f5_retention_truncation")]
    F5RetentionTruncation { cost: u64 },
    #[serde(rename = "f6_trusted_false_source")]
    F6TrustedFalseSource {
        source: Presentation,
        target: String,
        cost: u64,
    },
    #[serde(rename = "f7_carrier_change")]
    F7CarrierChange {
        extension: ForceExtension,
        cost: u64,
    },
    #[serde(rename = "f8_rule_change")]
    F8RuleChange { rule: Rule, cost: u64 },
    #[serde(rename = "f9_budget_cut")]
    F9BudgetCut { probe_budget: u64, cost: u64 },
    #[serde(rename = "f10_manipulate")]
    F10Manipulate {
        position: u64,
        replacement: Presentation,
        cost: u64,
    },
    #[serde(rename = "admit_target")]
    AdmitTarget {
        target: NamedTable,
        as_member: bool,
        cost: u64,
    },
}

/// Apply one step.
pub fn apply(state: &ForceState, step: &ForceStep) -> Result<(ForceState, ForceReceipt), Refusal> {
    match step {
        ForceStep::F1Withdraw { position, cost } => f1_withdraw_member(state, *position, *cost),
        ForceStep::F2Recruit { member, cost } => f2_recruit_member(state, member.clone(), *cost),
        ForceStep::F3CorrespondenceLoss {
            position,
            sigma,
            cost,
        } => f3_correspondence_loss(state, *position, sigma, *cost),
        ForceStep::F4Aggregate {
            positions,
            aggregate,
            cost,
        } => f4_aggregate_members(state, positions, aggregate.clone(), *cost),
        ForceStep::F5RetentionTruncation { cost } => f5_retention_truncation(state, *cost),
        ForceStep::F6TrustedFalseSource {
            source,
            target,
            cost,
        } => f6_trusted_false_source(state, source.clone(), target, *cost),
        ForceStep::F7CarrierChange { extension, cost } => {
            f7_carrier_change(state, extension, *cost)
        }
        ForceStep::F8RuleChange { rule, cost } => f8_rule_change(state, rule.clone(), *cost),
        ForceStep::F9BudgetCut { probe_budget, cost } => f9_budget_cut(state, *probe_budget, *cost),
        ForceStep::F10Manipulate {
            position,
            replacement,
            cost,
        } => f10_manipulate_member(state, *position, replacement.clone(), *cost),
        ForceStep::AdmitTarget {
            target,
            as_member,
            cost,
        } => admit_target(state, target.clone(), *as_member, *cost),
    }
}

/// Agreement of a decision with one admitted target.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetAgreement {
    pub target: String,
    pub agrees: bool,
}

/// Robustness of a decision, or the typed refusal when the all-pairs scan exceeds
/// [`MAX_PAIR_WORK`]. A refused scan is reported as refused, never as a number.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "state", rename_all = "snake_case")]
pub enum RobustnessReport {
    Computed { robustness: Robustness },
    Refused { refusal: Refusal },
}

/// Status of one decision question in one state.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DecisionStatus {
    pub name: String,
    pub knows: bool,
    pub exceeds: bool,
    pub authorized: bool,
    pub retained_knows: bool,
    pub robustness: RobustnessReport,
    pub agreement: Vec<TargetAgreement>,
}

/// Status of every decision in `state`.
pub fn decision_statuses(state: &ForceState) -> Result<Vec<DecisionStatus>, Refusal> {
    state.validate()?;
    let mut out = Vec::with_capacity(state.decisions.len());
    for d in &state.decisions {
        let mut agreement = Vec::with_capacity(state.targets.len());
        for t in &state.targets {
            agreement.push(TargetAgreement {
                target: t.name.clone(),
                agrees: corr(&d.table, &t.table)?,
            });
        }
        out.push(DecisionStatus {
            name: d.name.clone(),
            knows: state.institution.knows(&d.table)?,
            exceeds: state.institution.exceeds(&d.table)?,
            authorized: state.authorizes(&d.table)?,
            retained_knows: state.retained_knows(&d.table)?,
            robustness: match state.institution.robustness(&d.table) {
                Ok(robustness) => RobustnessReport::Computed { robustness },
                Err(refusal @ Refusal::WorkBoundExceeded { .. }) => {
                    RobustnessReport::Refused { refusal }
                }
                Err(other) => return Err(other),
            },
            agreement,
        });
    }
    Ok(out)
}

/// One step with its receipt and the decision statuses around it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepOutcome {
    pub receipt: ForceReceipt,
    pub knows_effect: KnowsEffect,
    pub decisions_before: Vec<DecisionStatus>,
    pub decisions_after: Vec<DecisionStatus>,
    /// Decisions known before and not known after: these need re-review. It is empty
    /// for every force whose `knows_effect` is not `may_lose`.
    pub reopened: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForcesRequest {
    pub schema: String,
    pub initial: ForceState,
    pub steps: Vec<ForceStep>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForcesResponse {
    pub schema: String,
    pub initial_sha256: String,
    pub final_state: ForceState,
    pub outcomes: Vec<StepOutcome>,
    pub authority_effect: String,
}

/// Run a request from its initial state. The result is a function of the request alone,
/// so the same request returns the same bytes.
pub fn run(request: &ForcesRequest) -> Result<ForcesResponse, Refusal> {
    if request.schema != FORCES_SCHEMA {
        return Err(Refusal::UnsupportedSchema {
            found: request.schema.clone(),
        });
    }
    if request.steps.len() > MAX_STEPS {
        return Err(Refusal::TooManySteps {
            len: to_u64(request.steps.len()),
            bound: to_u64(MAX_STEPS),
        });
    }
    let mut state = request.initial.clone();
    state.validate()?;
    let initial_sha256 = state_digest(&state)?;
    let mut outcomes = Vec::with_capacity(request.steps.len());
    for (i, step) in request.steps.iter().enumerate() {
        let refuse = |cause: Refusal| Refusal::StepRefused {
            index: to_u64(i),
            cause: Box::new(cause),
        };
        let decisions_before = decision_statuses(&state).map_err(refuse)?;
        let (next, receipt) = apply(&state, step).map_err(refuse)?;
        let decisions_after = decision_statuses(&next).map_err(refuse)?;
        let reopened = decisions_before
            .iter()
            .zip(&decisions_after)
            .filter(|(b, a)| b.knows && !a.knows)
            .map(|(b, _)| b.name.clone())
            .collect();
        outcomes.push(StepOutcome {
            knows_effect: receipt.force.knows_effect(),
            receipt,
            decisions_before,
            decisions_after,
            reopened,
        });
        state = next;
    }
    Ok(ForcesResponse {
        schema: FORCES_SCHEMA.to_string(),
        initial_sha256,
        final_state: state,
        outcomes,
        authority_effect: "None".to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inst(points: &[u64], members: &[&[u64]]) -> Institution {
        Institution::new(
            Carrier::new(points.to_vec()).unwrap(),
            members
                .iter()
                .map(|m| Presentation::new(m.to_vec()))
                .collect(),
        )
        .unwrap()
    }

    #[test]
    fn pq_is_first_point_of_class() {
        let i = inst(&[0, 1, 2, 3], &[&[0, 1, 0, 1], &[0, 0, 1, 1]]);
        assert_eq!(i.pq_table().values, vec![0, 1, 2, 3]);
        let j = inst(&[0, 1, 2, 3], &[&[0, 1, 0, 1]]);
        assert_eq!(j.pq_table().values, vec![0, 1, 0, 1]);
        assert_eq!(j.class_count(), 2);
    }

    #[test]
    fn json_round_trip_validates() {
        let i = inst(&[5, 9], &[&[1, 2]]);
        let text = serde_json::to_string(&i).unwrap();
        assert_eq!(serde_json::from_str::<Institution>(&text).unwrap(), i);
        let bad = r#"{"carrier":[1,2],"members":[{"values":[1]}]}"#;
        assert!(serde_json::from_str::<Institution>(bad).is_err());
    }

    #[test]
    fn refusal_codes_match_json_tags() {
        let r = Refusal::CostNotPositive;
        let v = serde_json::to_value(&r).unwrap();
        assert_eq!(v["code"], r.code());
    }
}
