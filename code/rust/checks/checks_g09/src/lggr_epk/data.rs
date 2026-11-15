/// JSON-shaped metadata uses Python's numeric equality (including bool/int and int/float).
/// Generic metadata remains available for caller-defined object equality.
#[derive(Clone, Debug)]
pub struct PythonJsonMetadata(pub serde_json::Value);
impl Eq for PythonJsonMetadata {}
impl PartialEq for PythonJsonMetadata {
    fn eq(&self, other: &Self) -> bool {
        python_json_equal(&self.0, &other.0)
    }
}
fn python_json_equal(a: &serde_json::Value, b: &serde_json::Value) -> bool {
    use serde_json::Value;
    fn integer(v: &Value) -> Option<i128> {
        match v {
            Value::Bool(x) => Some(i128::from(*x)),
            Value::Number(n) => n
                .as_i64()
                .map(i128::from)
                .or_else(|| n.as_u64().map(i128::from)),
            _ => None,
        }
    }
    let numeric = |v: &Value| matches!(v, Value::Bool(_) | Value::Number(_));
    if numeric(a) && numeric(b) {
        let ai = integer(a);
        let bi = integer(b);
        return match (ai, bi) {
            (Some(x), Some(y)) => x == y,
            (Some(x), None) => {
                let f = b.as_f64().unwrap();
                f.is_finite()
                    && f.fract() == 0.
                    && f >= i128::MIN as f64
                    && f < i128::MAX as f64
                    && f as i128 == x
            }
            (None, Some(y)) => {
                let f = a.as_f64().unwrap();
                f.is_finite()
                    && f.fract() == 0.
                    && f >= i128::MIN as f64
                    && f < i128::MAX as f64
                    && f as i128 == y
            }
            (None, None) => a.as_f64() == b.as_f64(),
        };
    }
    match (a, b) {
        (Value::Array(x), Value::Array(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| python_json_equal(p, q))
        }
        (Value::Object(x), Value::Object(y)) => {
            x.len() == y.len()
                && x.iter()
                    .all(|(k, v)| y.get(k).is_some_and(|w| python_json_equal(v, w)))
        }
        _ => a == b,
    }
}
use super::{binary, EpkError, VerdictInput};
use std::collections::BTreeSet;
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct State {
    pub label: String,
}
impl State {
    pub fn new(label: impl Into<String>) -> Self {
        Self {
            label: label.into(),
        }
    }
    pub fn id(&self) -> &str {
        &self.label
    }
}
/// Generic metadata retains caller-owned equality, including distinctions between otherwise identical segments.
/// Private validated scalar fields replace Python's frozen dataclass; there is no unsafe mutation escape hatch.
#[derive(Clone, Debug, PartialEq)]
pub struct TrajectorySegment<M = PythonJsonMetadata> {
    start_state: State,
    end_state: State,
    actions: Vec<String>,
    cost: f64,
    risk: f64,
    proposal_prob: f64,
    raw_action: f64,
    metadata: M,
}
impl<M> TrajectorySegment<M> {
    pub fn new(
        start: State,
        end: State,
        actions: Vec<String>,
        cost: f64,
        risk: f64,
        proposal_prob: f64,
        raw_action: f64,
        metadata: M,
    ) -> Result<Self, EpkError> {
        for (name, x) in [("cost", cost), ("risk", risk), ("raw_action", raw_action)] {
            if !x.is_finite() || x < 0. {
                return Err(EpkError::Value(name));
            }
        }
        if !proposal_prob.is_finite() || proposal_prob <= 0. || proposal_prob > 1. {
            return Err(EpkError::Value("proposal_prob"));
        }
        Ok(Self {
            start_state: start,
            end_state: end,
            actions,
            cost,
            risk,
            proposal_prob,
            raw_action,
            metadata,
        })
    }
    pub fn start_state(&self) -> &State {
        &self.start_state
    }
    pub fn end_state(&self) -> &State {
        &self.end_state
    }
    pub fn source(&self) -> &State {
        self.start_state()
    }
    pub fn target(&self) -> &State {
        self.end_state()
    }
    pub fn actions(&self) -> &[String] {
        &self.actions
    }
    pub fn cost(&self) -> f64 {
        self.cost
    }
    pub fn risk(&self) -> f64 {
        self.risk
    }
    pub fn proposal_prob(&self) -> f64 {
        self.proposal_prob
    }
    pub fn raw_action(&self) -> f64 {
        self.raw_action
    }
    pub fn action(&self) -> f64 {
        self.raw_action
    }
    pub fn metadata(&self) -> &M {
        &self.metadata
    }
}
impl TrajectorySegment<PythonJsonMetadata> {
    pub fn with_defaults(start: State, end: State, actions: Vec<String>) -> Self {
        Self::new(
            start,
            end,
            actions,
            0.,
            0.,
            1.,
            0.,
            PythonJsonMetadata(serde_json::json!({})),
        )
        .unwrap()
    }
}
pub type PathSegment<M = PythonJsonMetadata> = TrajectorySegment<M>;
#[derive(Clone, Debug, PartialEq)]
pub struct ComposedTrajectory<M = PythonJsonMetadata> {
    segment_1: TrajectorySegment<M>,
    segment_2: TrajectorySegment<M>,
}
impl<M> ComposedTrajectory<M> {
    pub fn new(
        segment_1: TrajectorySegment<M>,
        segment_2: TrajectorySegment<M>,
    ) -> Result<Self, EpkError> {
        if segment_1.end_state() != segment_2.start_state() {
            return Err(EpkError::BoundaryMismatch);
        }
        Ok(Self {
            segment_1,
            segment_2,
        })
    }
    pub fn segment_1(&self) -> &TrajectorySegment<M> {
        &self.segment_1
    }
    pub fn segment_2(&self) -> &TrajectorySegment<M> {
        &self.segment_2
    }
    pub fn start_state(&self) -> &State {
        self.segment_1.start_state()
    }
    pub fn intermediate_state(&self) -> &State {
        self.segment_1.end_state()
    }
    pub fn end_state(&self) -> &State {
        self.segment_2.end_state()
    }
    pub fn combined_actions(&self) -> Vec<String> {
        self.segment_1
            .actions()
            .iter()
            .chain(self.segment_2.actions())
            .cloned()
            .collect()
    }
    pub fn total_cost(&self) -> f64 {
        self.segment_1.cost() + self.segment_2.cost()
    }
    pub fn total_risk(&self) -> f64 {
        self.segment_1.risk() + self.segment_2.risk()
    }
    pub fn total_raw_action(&self) -> f64 {
        self.segment_1.raw_action() + self.segment_2.raw_action()
    }
    pub fn proposal_product(&self) -> f64 {
        self.segment_1.proposal_prob() * self.segment_2.proposal_prob()
    }
}
pub type ComposedPath<M = PythonJsonMetadata> = ComposedTrajectory<M>;
pub type Trajectory<M = PythonJsonMetadata> = ComposedTrajectory<M>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundarySlice {
    pub states: BTreeSet<State>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundaryViolation {
    OutsideSlice {
        trajectory: usize,
    },
    DuplicateLeft {
        declared: usize,
        unique: usize,
    },
    DuplicateRight {
        declared: usize,
        unique: usize,
    },
    DuplicateTrajectories {
        declared: usize,
        unique: usize,
    },
    MissingPair {
        left: usize,
        right: usize,
    },
    DuplicatePair {
        left: usize,
        right: usize,
    },
    UndeclaredLeft {
        trajectory: usize,
    },
    UndeclaredRight {
        trajectory: usize,
    },
    OutsideProduct {
        trajectory: usize,
    },
    IncompleteObserved {
        state: State,
        observed: usize,
        expected: usize,
    },
    DuplicateObserved {
        state: State,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecompositionReport {
    pub violations: Vec<BoundaryViolation>,
}
impl DecompositionReport {
    pub fn valid(&self) -> bool {
        self.violations.is_empty()
    }
}
fn unique<T: PartialEq>(v: &[T]) -> Vec<&T> {
    let mut out = Vec::new();
    for x in v {
        if !out.contains(&x) {
            out.push(x)
        }
    }
    out
}
impl BoundarySlice {
    pub fn new(states: impl IntoIterator<Item = State>) -> Self {
        Self {
            states: states.into_iter().collect(),
        }
    }
    pub fn contains(&self, state: &State) -> bool {
        self.states.contains(state)
    }
    pub fn validate_unique_decomposition<M: PartialEq>(
        &self,
        ts: &[ComposedTrajectory<M>],
        left: Option<&[TrajectorySegment<M>]>,
        right: Option<&[TrajectorySegment<M>]>,
    ) -> Result<DecompositionReport, EpkError> {
        if left.is_some() != right.is_some() {
            return Err(EpkError::Arguments);
        }
        let mut out = Vec::new();
        for (i, t) in ts.iter().enumerate() {
            if !self.contains(t.intermediate_state()) {
                out.push(BoundaryViolation::OutsideSlice { trajectory: i })
            }
        }
        if let (Some(ls), Some(rs)) = (left, right) {
            let ul = unique(ls).len();
            let ur = unique(rs).len();
            let ut = unique(ts).len();
            if ul != ls.len() {
                out.push(BoundaryViolation::DuplicateLeft {
                    declared: ls.len(),
                    unique: ul,
                })
            }
            if ur != rs.len() {
                out.push(BoundaryViolation::DuplicateRight {
                    declared: rs.len(),
                    unique: ur,
                })
            }
            if ut != ts.len() {
                out.push(BoundaryViolation::DuplicateTrajectories {
                    declared: ts.len(),
                    unique: ut,
                })
            }
            for (i, l) in ls.iter().enumerate() {
                if self.contains(l.end_state()) {
                    for (j, r) in rs.iter().enumerate() {
                        if l.end_state() == r.start_state() {
                            let count = ts
                                .iter()
                                .filter(|t| t.segment_1() == l && t.segment_2() == r)
                                .count();
                            if count == 0 {
                                out.push(BoundaryViolation::MissingPair { left: i, right: j })
                            } else if count > 1 {
                                out.push(BoundaryViolation::DuplicatePair { left: i, right: j })
                            }
                        }
                    }
                }
            }
            for (i, t) in ts.iter().enumerate() {
                let dl = ls.contains(t.segment_1());
                let dr = rs.contains(t.segment_2());
                if !dl {
                    out.push(BoundaryViolation::UndeclaredLeft { trajectory: i })
                }
                if !dr {
                    out.push(BoundaryViolation::UndeclaredRight { trajectory: i })
                }
                if !dl || !dr || !self.contains(t.intermediate_state()) {
                    out.push(BoundaryViolation::OutsideProduct { trajectory: i })
                }
            }
        } else {
            // Preserve first-seen boundary order as in Python's insertion-ordered dict.
            let mut mids = Vec::new();
            for t in ts {
                if !mids.contains(&t.intermediate_state()) {
                    mids.push(t.intermediate_state())
                }
            }
            for mid in mids {
                if !self.contains(mid) {
                    continue;
                }
                let group: Vec<_> = ts
                    .iter()
                    .filter(|t| t.intermediate_state() == mid)
                    .collect();
                let ls: Vec<_> = group.iter().map(|t| t.segment_1()).collect();
                let rs: Vec<_> = group.iter().map(|t| t.segment_2()).collect();
                let expected = unique(&ls).len() * unique(&rs).len();
                let observed = unique(&group).len();
                if observed < expected {
                    out.push(BoundaryViolation::IncompleteObserved {
                        state: mid.clone(),
                        observed,
                        expected,
                    })
                }
                if group.len() > observed {
                    out.push(BoundaryViolation::DuplicateObserved { state: mid.clone() })
                }
            }
        }
        Ok(DecompositionReport { violations: out })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i8)]
pub enum DefectKind {
    NGD = -1,
    ZDR = 0,
    PGD = 1,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvaluatorVerdictTriple {
    e1: bool,
    e2: bool,
    eg: bool,
}
impl EvaluatorVerdictTriple {
    pub fn new(e1: VerdictInput, e2: VerdictInput, eg: VerdictInput) -> Result<Self, EpkError> {
        Ok(Self {
            e1: binary(e1, "e1")?,
            e2: binary(e2, "e2")?,
            eg: binary(eg, "eg")?,
        })
    }
    pub fn from_bools(e1: bool, e2: bool, eg: bool) -> Self {
        Self { e1, e2, eg }
    }
    pub fn e1(&self) -> bool {
        self.e1
    }
    pub fn e2(&self) -> bool {
        self.e2
    }
    pub fn eg(&self) -> bool {
        self.eg
    }
    pub fn local_product(&self) -> bool {
        self.e1 && self.e2
    }
    pub fn delta_eval(&self) -> i8 {
        i8::from(self.eg) - i8::from(self.local_product())
    }
    pub fn defect_kind(&self) -> DefectKind {
        match self.delta_eval() {
            -1 => DefectKind::NGD,
            1 => DefectKind::PGD,
            _ => DefectKind::ZDR,
        }
    }
    pub fn is_ngd(&self) -> bool {
        self.local_product() && !self.eg
    }
    pub fn is_pgd(&self) -> bool {
        !self.local_product() && self.eg
    }
    pub fn is_zdr(&self) -> bool {
        self.local_product() == self.eg
    }
    pub fn is_lrgr(&self) -> bool {
        !self.local_product() && !self.eg
    }
    pub fn is_global_failure(&self) -> bool {
        !self.eg
    }
}
#[derive(Clone, Copy, Debug)]
pub struct MultiChannelDefect {
    pub delta_eval: i128,
    pub delta_cost: f64,
    pub delta_risk: f64,
    pub delta_prop: f64,
    pub delta_action: f64,
}
impl MultiChannelDefect {
    pub fn total_effective_defect(&self, lam: f64, mu: f64) -> f64 {
        self.delta_prop + lam * self.delta_cost + mu * self.delta_risk
    }
}
pub fn make_five_trace_phone_test() -> Vec<EvaluatorVerdictTriple> {
    [
        (true, true, true),
        (true, true, false),
        (true, true, false),
        (true, false, false),
        (false, true, false),
    ]
    .into_iter()
    .map(|(a, b, g)| EvaluatorVerdictTriple::from_bools(a, b, g))
    .collect()
}

// Python dataclass hashes omit metadata even though equality includes it.
// Hash outputs are host-specific; preserve the equality/hash contract, including signed zero.
impl<M: Eq> Eq for TrajectorySegment<M> {}
impl<M> std::hash::Hash for TrajectorySegment<M> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        use std::hash::Hash;
        self.start_state.hash(state);
        self.end_state.hash(state);
        self.actions.hash(state);
        for value in [self.cost, self.risk, self.proposal_prob, self.raw_action] {
            (if value == 0. { 0 } else { value.to_bits() }).hash(state);
        }
    }
}
impl<M: Eq> Eq for ComposedTrajectory<M> {}
impl<M> std::hash::Hash for ComposedTrajectory<M> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.segment_1.hash(state);
        self.segment_2.hash(state);
    }
}
