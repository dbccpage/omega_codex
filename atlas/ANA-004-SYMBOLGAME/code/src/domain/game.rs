//! The trusted host. A proposer submits a move; the host recomputes everything
//! it claims and either appends an event or records a typed refusal. A refused
//! move changes nothing but the refusal list.
//!
//! Recovered from `symbol_game_runtime/symbol_game_host.rs`. Deliberate changes
//! are listed in `code/contract_migration.json` under `symbol_game_host.rs`.

use super::exact::{common_denominator_fits, scaled, Rat};
use super::problem::{name_ok, Problem, MAX_COMMON_DENOMINATOR_BITS};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub const PROPOSAL_SCHEMA: &str = "sg.proposal/v1";
pub const MAX_RATIONALE_BYTES: usize = 2048;

/// Length-framed SHA-256 (framing recovered from `canonical.rs::framed_sha256`).
pub fn framed_sha256(domain: &str, payload: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update((domain.len() as u32).to_be_bytes());
    h.update(domain.as_bytes());
    h.update((payload.len() as u64).to_be_bytes());
    h.update(payload);
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// JSON arrays of strings are an unambiguous encoding of their parts.
fn digest_parts(domain: &str, parts: &[String]) -> String {
    framed_sha256(domain, serde_json::Value::from(parts.to_vec()).to_string().as_bytes())
}

pub fn problem_digest(p: &Problem) -> String {
    let mut parts = vec![p.id().to_owned(), p.vertices().len().to_string()];
    parts.extend(p.vertices().iter().cloned());
    for (edge, claim) in p.edges().iter().zip(p.claims()) {
        parts.extend([edge.u.clone(), edge.v.clone(), edge.weight.to_string(), claim.to_string()]);
    }
    digest_parts("sg.problem/v1", &parts)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Move {
    /// Replace the vertex values. The defect must not increase.
    Cut { section: Vec<Rat> },
    /// Check that the current defect is exactly zero.
    VerifyZero {},
    /// Check a dual circulation proving the current defect is the minimum.
    VerifyDual { dual: Vec<Rat> },
    /// Restore the section that preceded an event. History is kept.
    Retract { target_event_id: String },
    /// Change a claim. Always refused: the problem is immutable.
    Assert { edge_index: u32, claim: Rat },
}

impl Move {
    pub fn name(&self) -> &'static str {
        match self {
            Move::Cut { .. } => "cut",
            Move::VerifyZero {} => "verify_zero",
            Move::VerifyDual { .. } => "verify_dual",
            Move::Retract { .. } => "retract",
            Move::Assert { .. } => "assert",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Proposal {
    pub schema: String,
    pub proposer_id: String,
    pub problem_digest: String,
    pub parent_state_digest: String,
    #[serde(rename = "move")]
    pub action: Move,
    /// The state digest the proposer expects. Required: it binds the proposal
    /// to one outcome.
    pub claimed_post_state_digest: String,
    /// Optional. When present it must equal the host's spelling of the value.
    /// A string, not a `Rat`: a computed defect can be longer than the input
    /// literal bound, and a preview must stay submittable.
    #[serde(default)]
    pub claimed_defect: Option<String>,
    #[serde(default)]
    pub rationale: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum RefusalCode {
    UnknownSchema,
    ProblemDigestMismatch,
    ParentStateMismatch,
    CarrierViolation,
    FormatViolation,
    DimensionMismatch,
    UnlicensedProblemMutation,
    StationaryCut,
    DefectIncrease,
    NonzeroObstruction,
    DualNotCirculation,
    DualExceedsWeight,
    DualityGap,
    EventNotFound,
    ClaimedDefectMismatch,
    PostStateDigestMismatch,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, JsonSchema)]
pub struct Refusal {
    pub code: RefusalCode,
    pub detail: String,
}

fn refusal<T>(code: RefusalCode, detail: impl Into<String>) -> Result<T, Refusal> {
    Err(Refusal { code, detail: detail.into() })
}

/// What a passed check established. Recorded with the event.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, JsonSchema)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Evidence {
    /// The new defect was recomputed and is not larger.
    Descent { before: Rat, after: Rat },
    /// Defect zero: every claim is matched.
    Solved {},
    /// `dual` is a capacity-bounded circulation whose value equals the defect,
    /// so no vertex values give a smaller defect.
    Minimal { dual: Vec<Rat>, lower_bound: Rat },
    /// The section before `target_event_id` was restored.
    Restored { target_event_id: String },
}

/// Built only by [`Game::submit`]. Serialize only, so a caller cannot supply one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, JsonSchema)]
pub struct Event {
    pub event_id: String,
    pub parent_event_digest: Option<String>,
    pub proposer_id: String,
    pub op: String,
    pub parent_state_digest: String,
    pub post_state_digest: String,
    pub section: Vec<Rat>,
    pub defect: Rat,
    pub evidence: Evidence,
    pub event_digest: String,
}

/// Solved and obstructed are established facts about the problem. Open means
/// the host has neither: it is not an obstruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, JsonSchema)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Status {
    Open,
    /// A certificate shows the minimum defect is positive, and the current
    /// section is not yet at it.
    Obstructed,
    /// The current section attains a certified positive minimum.
    ObstructedAtMinimum,
    Solved,
}

struct Next {
    section: Vec<Rat>,
    evidence: Evidence,
}

#[derive(Clone, Debug)]
pub struct Game {
    problem: Problem,
    problem_digest: String,
    section: Vec<Rat>,
    /// The defect of `section`, kept so a move does not recompute it.
    cost: Rat,
    state_digest: String,
    events: Vec<Event>,
    /// The problem's minimum defect, once a check has established it. It survives
    /// retraction.
    certified_minimum: Option<Rat>,
}

/// Residuals as integers over one denominator.
fn residuals_scaled(p: &Problem, section: &[Rat]) -> (Vec<BigInt>, BigInt) {
    let (x, dx) = scaled(section.iter().map(|v| &v.0));
    let (c, dc) = &p.claims_scaled;
    let r = p.ends().iter().zip(c).map(|(&(u, v), claim)| claim * &dx - (&x[v] - &x[u]) * dc).collect();
    (r, dx * dc)
}

fn residuals(p: &Problem, section: &[Rat]) -> Vec<Rat> {
    let (r, d) = residuals_scaled(p, section);
    r.into_iter().map(|n| Rat(BigRational::new(n, d.clone()))).collect()
}

/// Weighted L1 norm of the residual.
pub fn defect(p: &Problem, section: &[Rat]) -> Result<Rat, Refusal> {
    if section.len() != p.vertices().len() {
        return refusal(RefusalCode::DimensionMismatch, "section needs one value per vertex");
    }
    let (r, dr) = residuals_scaled(p, section);
    let (w, dw) = &p.weights_scaled;
    let total: BigInt = w.iter().zip(&r).map(|(w, r)| w * r.abs()).sum();
    Ok(Rat(BigRational::new(total, dr * dw)))
}

/// Check the three weak-duality hypotheses and zero gap at `section`.
pub fn check_dual(p: &Problem, section: &[Rat], dual: &[Rat]) -> Result<Rat, Refusal> {
    let cost = defect(p, section)?;
    if dual.len() != p.edges().len() {
        return refusal(RefusalCode::DimensionMismatch, "dual needs one value per edge");
    }
    let (z, dz) = scaled(dual.iter().map(|v| &v.0));
    let mut divergence = vec![BigInt::from(0); p.vertices().len()];
    for (&(u, v), z) in p.ends().iter().zip(&z) {
        divergence[v] += z;
        divergence[u] -= z;
    }
    if let Some(i) = divergence.iter().position(|d| !d.is_zero()) {
        let shown = Rat(BigRational::new(divergence[i].clone(), dz));
        return refusal(
            RefusalCode::DualNotCirculation,
            format!("divergence {shown} at vertex {}", p.vertices()[i]),
        );
    }
    for (i, (z, edge)) in dual.iter().zip(p.edges()).enumerate() {
        if z.0.abs() > edge.weight.0 {
            return refusal(
                RefusalCode::DualExceedsWeight,
                format!("|{z}| exceeds weight {} at edge {i}", edge.weight),
            );
        }
    }
    let (r, dr) = residuals_scaled(p, section);
    let sum: BigInt = z.iter().zip(&r).map(|(z, r)| z * r).sum();
    let pairing = Rat(BigRational::new(sum, dz * dr));
    if pairing != cost {
        return refusal(RefusalCode::DualityGap, format!("<z, r> = {pairing} but defect = {cost}"));
    }
    Ok(cost)
}

fn state_digest(problem: &str, parent: &str, step: usize, section: &[Rat], defect: &Rat) -> String {
    let mut parts = vec![problem.to_owned(), parent.to_owned(), step.to_string(), defect.to_string()];
    parts.extend(section.iter().map(Rat::to_string));
    digest_parts("sg.state/v1", &parts)
}

fn rationale_ok(text: &str) -> bool {
    text.len() <= MAX_RATIONALE_BYTES
        && text.chars().all(|c| {
            matches!(c as u32, 32..=126 | 0x0391..=0x03A9 | 0x03B1..=0x03C9 | 0x2192 | 0x22A2 | 0x22A5 | 0x2261)
        })
}

impl Game {
    pub fn new(problem: Problem) -> Self {
        let pd = problem_digest(&problem);
        let section = vec![Rat::zero(); problem.vertices().len()];
        let cost = defect(&problem, &section).expect("section built from the vertex list");
        let digest = state_digest(&pd, "", 0, &section, &cost);
        // Defect zero is the minimum whether or not a move has checked it.
        let certified_minimum = (cost == Rat::zero()).then(Rat::zero);
        Game { problem, problem_digest: pd, section, cost, state_digest: digest, events: Vec::new(), certified_minimum }
    }

    pub fn problem(&self) -> &Problem {
        &self.problem
    }
    pub fn problem_digest(&self) -> &str {
        &self.problem_digest
    }
    pub fn state_digest(&self) -> &str {
        &self.state_digest
    }
    pub fn section(&self) -> &[Rat] {
        &self.section
    }
    pub fn events(&self) -> &[Event] {
        &self.events
    }
    pub fn certified_minimum(&self) -> Option<&Rat> {
        self.certified_minimum.as_ref()
    }
    pub fn defect(&self) -> Rat {
        self.cost.clone()
    }
    pub fn residuals(&self) -> Vec<Rat> {
        residuals(&self.problem, &self.section)
    }

    pub fn status(&self) -> Status {
        let current = self.defect();
        if current == Rat::zero() {
            return Status::Solved;
        }
        match &self.certified_minimum {
            Some(low) if *low == current => Status::ObstructedAtMinimum,
            Some(low) if *low > Rat::zero() => Status::Obstructed,
            _ => Status::Open,
        }
    }

    /// Run the move's own check without touching the state.
    fn check(&self, action: &Move) -> Result<Next, Refusal> {
        let keep = |evidence| Ok(Next { section: self.section.clone(), evidence });
        if let Move::Cut { section: values } | Move::VerifyDual { dual: values } = action {
            if !common_denominator_fits(values, MAX_COMMON_DENOMINATOR_BITS) {
                return refusal(RefusalCode::FormatViolation, "values need too large a common denominator");
            }
        }
        match action {
            Move::Assert { .. } => refusal(RefusalCode::UnlicensedProblemMutation, "claims are immutable"),
            Move::Cut { section } => {
                let after = defect(&self.problem, section)?;
                if *section == self.section {
                    return refusal(RefusalCode::StationaryCut, "cut repeats the current section");
                }
                let before = self.defect();
                if after > before {
                    return refusal(RefusalCode::DefectIncrease, format!("defect {before} -> {after}"));
                }
                Ok(Next { section: section.clone(), evidence: Evidence::Descent { before, after } })
            }
            Move::VerifyZero {} => {
                let current = self.defect();
                if current != Rat::zero() {
                    return refusal(RefusalCode::NonzeroObstruction, format!("defect is {current}"));
                }
                keep(Evidence::Solved {})
            }
            Move::VerifyDual { dual } => {
                let lower_bound = check_dual(&self.problem, &self.section, dual)?;
                keep(Evidence::Minimal { dual: dual.clone(), lower_bound })
            }
            Move::Retract { target_event_id } => {
                let Some(i) = self.events.iter().position(|e| &e.event_id == target_event_id) else {
                    return refusal(RefusalCode::EventNotFound, format!("no event {target_event_id:?}"));
                };
                let section = match i.checked_sub(1) {
                    Some(prior) => self.events[prior].section.clone(),
                    None => vec![Rat::zero(); self.problem.vertices().len()],
                };
                Ok(Next { section, evidence: Evidence::Restored { target_event_id: target_event_id.clone() } })
            }
        }
    }

    fn next_digest(&self, next: &Next) -> Result<(String, Rat), Refusal> {
        let cost = defect(&self.problem, &next.section)?;
        let digest = state_digest(&self.problem_digest, &self.state_digest, self.events.len() + 1, &next.section, &cost);
        Ok((digest, cost))
    }

    /// The digest and defect a move would produce, if it passes its check.
    pub fn preview(&self, action: &Move) -> Result<(String, Rat), Refusal> {
        self.next_digest(&self.check(action)?)
    }

    /// The checks on the proposer's own text, shared by preview and submission.
    pub fn check_carrier(proposer_id: &str, rationale: &str) -> Result<(), Refusal> {
        if !name_ok(proposer_id) {
            return refusal(RefusalCode::FormatViolation, "proposer_id must be 1..=64 characters of [A-Za-z0-9_.-]");
        }
        if !rationale_ok(rationale) {
            return refusal(RefusalCode::CarrierViolation, "rationale is too long or uses other characters");
        }
        Ok(())
    }

    pub fn submit(&mut self, proposal: &Proposal) -> Result<&Event, Refusal> {
        if proposal.schema != PROPOSAL_SCHEMA {
            return refusal(RefusalCode::UnknownSchema, format!("schema {:?}", proposal.schema));
        }
        if proposal.problem_digest != self.problem_digest {
            return refusal(RefusalCode::ProblemDigestMismatch, "proposal is for another problem");
        }
        if proposal.parent_state_digest != self.state_digest {
            return refusal(RefusalCode::ParentStateMismatch, "proposal is stale");
        }
        Self::check_carrier(&proposal.proposer_id, &proposal.rationale)?;
        let next = self.check(&proposal.action)?;
        let (post, cost) = self.next_digest(&next)?;
        if let Some(claimed) = &proposal.claimed_defect {
            if *claimed != cost.to_string() {
                return refusal(RefusalCode::ClaimedDefectMismatch, format!("host computed {cost}, claimed {claimed}"));
            }
        }
        if proposal.claimed_post_state_digest != post {
            return refusal(RefusalCode::PostStateDigestMismatch, format!("host computed {post}"));
        }

        let step = self.events.len() + 1;
        let op = proposal.action.name().to_owned();
        let mut event = Event {
            event_id: format!("ev_{step:04}_{op}"),
            parent_event_digest: self.events.last().map(|e| e.event_digest.clone()),
            proposer_id: proposal.proposer_id.clone(),
            op,
            parent_state_digest: self.state_digest.clone(),
            post_state_digest: post,
            section: next.section,
            defect: cost,
            evidence: next.evidence,
            event_digest: String::new(),
        };
        let body = serde_json::to_vec(&event).expect("event fields are strings and lists");
        event.event_digest = framed_sha256("sg.event/v1", &body);

        // Both sources give the exact minimum of the problem, so they never disagree.
        if let Evidence::Minimal { lower_bound, .. } = &event.evidence {
            self.certified_minimum = Some(lower_bound.clone());
        }
        if event.defect == Rat::zero() {
            self.certified_minimum = Some(Rat::zero());
        }
        self.section = event.section.clone();
        self.cost = event.defect.clone();
        self.state_digest = event.post_state_digest.clone();
        self.events.push(event);
        Ok(self.events.last().expect("just pushed"))
    }
}
