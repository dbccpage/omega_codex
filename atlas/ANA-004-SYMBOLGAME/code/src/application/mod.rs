//! Use cases. The session is a problem plus the log of submitted proposals;
//! state is always rebuilt from that log, so there is no stored state to forge.

use crate::domain::exact::Rat;
use crate::domain::finder;
use crate::domain::game::{defect, framed_sha256, Event, Game, Move, Proposal, Refusal, Status, PROPOSAL_SCHEMA};
use crate::domain::problem::Problem;
use schemars::JsonSchema;
use serde::Serialize;

pub const MAX_LOG: usize = 500;
/// Bits of vertex values and duals in the events of one game, about 20 million
/// decimal digits. A finishing cut and dual need at most a sixth of it.
pub const MAX_RECORDED_BITS: u64 = 1 << 26;
pub const PROMPT_TEMPLATE_ID: &str = "sg.prompt.move/v1";

#[derive(Clone, Debug, Serialize, JsonSchema)]
pub struct Verdict {
    pub index: usize,
    pub accepted: bool,
    pub refusal: Option<Refusal>,
    pub event_id: Option<String>,
}

#[derive(Clone, Debug, Serialize, JsonSchema)]
pub struct StateView {
    pub problem_digest: String,
    pub state_digest: String,
    pub vertices: Vec<String>,
    pub section: Vec<Rat>,
    pub residuals: Vec<Rat>,
    pub defect: Rat,
    pub certified_minimum: Option<Rat>,
    pub status: Status,
}

#[derive(Clone, Debug, Serialize, JsonSchema)]
pub struct Replay {
    pub state: StateView,
    pub events: Vec<Event>,
    pub verdicts: Vec<Verdict>,
    /// Digest of the whole submitted log, refused proposals and rationales
    /// included. It identifies a record; it does not say who wrote it.
    pub log_digest: String,
    pub authority_effect: &'static str,
}

/// Submit one proposal, unless the game has no room for it.
fn play(game: &mut Game, index: usize, p: &Proposal) -> Result<Verdict, String> {
    if index >= MAX_LOG {
        return Err(format!("log exceeds {MAX_LOG} proposals"));
    }
    let verdict = match game.submit(p) {
        Ok(e) => Verdict { index, accepted: true, refusal: None, event_id: Some(e.event_id.clone()) },
        Err(r) => Verdict { index, accepted: false, refusal: Some(r), event_id: None },
    };
    if game.recorded_bits() > MAX_RECORDED_BITS {
        return Err(format!("the values recorded by proposal {} exceed {MAX_RECORDED_BITS} bits", index + 1));
    }
    Ok(verdict)
}

fn run(problem: Problem, log: &[Proposal]) -> Result<(Game, Vec<Verdict>), String> {
    let mut game = Game::new(problem);
    // The length is known at once, so an overlong log costs nothing.
    let room = log.get(MAX_LOG).map_or(Ok(()), |_| Err(format!("log exceeds {MAX_LOG} proposals")));
    let verdicts = room.and_then(|()| log.iter().enumerate().map(|(i, p)| play(&mut game, i, p)).collect())?;
    Ok((game, verdicts))
}

fn view(game: &Game) -> StateView {
    StateView {
        problem_digest: game.problem_digest().to_owned(),
        state_digest: game.state_digest().to_owned(),
        vertices: game.problem().vertices().to_vec(),
        section: game.section().to_vec(),
        residuals: game.residuals(),
        defect: game.defect(),
        certified_minimum: game.certified_minimum().cloned(),
        status: game.status(),
    }
}

pub fn replay(problem: Problem, log: &[Proposal]) -> Result<Replay, String> {
    let (game, verdicts) = run(problem, log)?;
    let body = serde_json::to_vec(&(game.problem_digest(), log)).map_err(|e| e.to_string())?;
    let log_digest = framed_sha256("sg.log/v1", &body);
    Ok(Replay { state: view(&game), events: game.events().to_vec(), verdicts, log_digest, authority_effect: "None" })
}

#[derive(Clone, Debug, Serialize, JsonSchema)]
pub struct Preview {
    /// A complete proposal that would be accepted now, or the reason none would.
    pub proposal: Option<Proposal>,
    pub refusal: Option<Refusal>,
}

fn propose(game: &Game, action: Move, proposer_id: &str, rationale: &str) -> Result<Proposal, Refusal> {
    Game::check_carrier(proposer_id, rationale)?;
    let (post, cost) = game.preview(&action)?;
    Ok(Proposal {
        schema: PROPOSAL_SCHEMA.into(),
        proposer_id: proposer_id.into(),
        problem_digest: game.problem_digest().into(),
        parent_state_digest: game.state_digest().into(),
        action,
        claimed_post_state_digest: post,
        claimed_defect: Some(cost.to_string()),
        rationale: rationale.into(),
    })
}

pub fn preview(
    problem: Problem,
    log: &[Proposal],
    action: Move,
    proposer_id: &str,
    rationale: &str,
) -> Result<Preview, String> {
    let (mut game, _) = run(problem, log)?;
    Ok(match propose(&game, action, proposer_id, rationale) {
        Ok(proposal) => {
            play(&mut game, log.len(), &proposal)?;
            Preview { proposal: Some(proposal), refusal: None }
        }
        Err(r) => Preview { proposal: None, refusal: Some(r) },
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, JsonSchema)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum SearchOutcome {
    /// The proposals end in a dual the host accepted on a copy of this game.
    Found,
    /// The step limit was reached. This is not a statement about the problem:
    /// every problem has a certificate.
    SearchExhausted,
}

pub const FINDER_ID: &str = "sg.finder";

/// Proposals that finish the game, or that improve it as far as the search got.
/// They are ordinary proposals: nothing has changed until they are submitted.
#[derive(Clone, Debug, Serialize, JsonSchema)]
pub struct Completion {
    pub outcome: SearchOutcome,
    pub proposals: Vec<Proposal>,
    pub steps: usize,
    pub max_steps: usize,
}

/// Search for a certificate and check it by playing it on a copy of the game.
pub fn complete(problem: Problem, log: &[Proposal], max_steps: usize) -> Result<Completion, String> {
    if max_steps > finder::MAX_SEARCH_STEPS {
        return Err(format!("max_steps must be at most {}", finder::MAX_SEARCH_STEPS));
    }
    let (mut game, _) = run(problem, log)?;
    let found = finder::search(game.problem(), max_steps);
    let target = defect(game.problem(), &found.section).map_err(|r| r.detail)?;
    // The dual certifies any values with this defect, so a cut is needed only to reach it.
    let cut = (target < game.defect()).then_some(Move::Cut { section: found.section });
    let outcome = if found.dual.is_some() { SearchOutcome::Found } else { SearchOutcome::SearchExhausted };
    let mut proposals = Vec::new();
    for action in cut.into_iter().chain(found.dual.map(|dual| Move::VerifyDual { dual })) {
        let refused = |r: Refusal| format!("the host refused a search result: {:?} {}", r.code, r.detail);
        let proposal = propose(&game, action, FINDER_ID, "").map_err(refused)?;
        play(&mut game, log.len() + proposals.len(), &proposal)?.refusal.map_or(Ok(()), |r| Err(refused(r)))?;
        proposals.push(proposal);
    }
    Ok(Completion { outcome, proposals, steps: found.steps, max_steps })
}

#[derive(Clone, Debug, Serialize, JsonSchema)]
pub struct Prompt {
    pub template_id: &'static str,
    pub state_digest: String,
    pub text: String,
    pub text_sha256: String,
}

/// Render the registered move prompt. A reply to it is only a proposal.
pub fn prompt(problem: Problem, log: &[Proposal]) -> Result<Prompt, String> {
    let (game, _) = run(problem, log)?;
    let p = game.problem();
    let mut text = String::from(
        "You are proposing one move in the Symbol Game. You cannot change the claims.\n\
         Find vertex values x so that x[v] - x[u] matches the claim on each edge u -> v.\n\
         List vertex values in the order shown below, and edge values in edge order.\n\
         The defect is the weighted sum of |claim - (x[v] - x[u])|.\n\nEdges:\n",
    );
    for (i, (e, c)) in p.edges().iter().zip(p.claims()).enumerate() {
        text.push_str(&format!("  [{i}] {} -> {}  weight {}  claim {c}\n", e.u, e.v, e.weight));
    }
    text.push_str("\nVertex values now:\n");
    for (name, x) in p.vertices().iter().zip(game.section()) {
        text.push_str(&format!("  {name} = {x}\n"));
    }
    text.push_str("\nResidual on each edge now (claim - (x[v] - x[u])):\n");
    for (i, r) in game.residuals().iter().enumerate() {
        text.push_str(&format!("  [{i}] {r}\n"));
    }
    text.push_str("\nEvents so far (a retract names one and restores the values before it):\n");
    for e in game.events() {
        text.push_str(&format!("  {}  defect {}\n", e.event_id, e.defect));
    }
    if game.events().is_empty() {
        text.push_str("  none\n");
    }
    text.push_str(&format!(
        "\nDefect: {}\nCertified minimum: {}\nAllowed moves (JSON, exact rationals as strings):\n\
         {{\"op\":\"cut\",\"section\":[...]}}        defect must not increase, values must change\n\
         {{\"op\":\"verify_zero\"}}                 only at defect 0\n\
         {{\"op\":\"verify_dual\",\"dual\":[...]}}     z balances at every vertex (inflow = outflow),\n\
         \u{20}                                       |z| <= weight, sum of z*residual = defect\n\
         {{\"op\":\"retract\",\"target_event_id\":\"...\"}}\n\
         Reply with one move object and nothing else.\n",
        game.defect(),
        game.certified_minimum().map_or("none".to_owned(), Rat::to_string)
    ));
    Ok(Prompt {
        template_id: PROMPT_TEMPLATE_ID,
        state_digest: game.state_digest().to_owned(),
        text_sha256: framed_sha256(PROMPT_TEMPLATE_ID, text.as_bytes()),
        text,
    })
}
