//! One JSON request in, one JSON response out. This is the whole boundary the
//! Python frontend uses.

pub mod strict_json;

use crate::application;
use crate::domain::finder;
use crate::domain::game::{Move, Proposal};
use crate::domain::problem::{Problem, ProblemSpec};
use crate::domain::rewrite::{self, Rule, Step};
use schemars::JsonSchema;
use serde::Deserialize;
use serde_json::{json, Value};

pub const MAX_REQUEST_BYTES: usize = 4 * 1024 * 1024;

#[derive(Debug, Deserialize, JsonSchema)]
#[serde(tag = "command", rename_all = "snake_case", deny_unknown_fields)]
pub enum Request {
    Capabilities {},
    Schema {},
    ValidateProblem {
        problem: ProblemSpec,
    },
    Replay {
        problem: ProblemSpec,
        log: Vec<Proposal>,
    },
    Preview {
        problem: ProblemSpec,
        log: Vec<Proposal>,
        #[serde(rename = "move")]
        action: Move,
        proposer_id: String,
        #[serde(default)]
        rationale: String,
    },
    Prompt {
        problem: ProblemSpec,
        log: Vec<Proposal>,
    },
    Complete {
        problem: ProblemSpec,
        log: Vec<Proposal>,
        #[serde(default = "default_search_steps")]
        max_steps: usize,
    },
    RewriteReplay {
        rules: Vec<Rule>,
        source: String,
        steps: Vec<Step>,
    },
    RewriteReach {
        rules: Vec<Rule>,
        source: String,
    },
}

fn default_search_steps() -> usize {
    finder::MAX_SEARCH_STEPS
}

fn to_value<T: serde::Serialize>(v: T) -> Result<Value, String> {
    serde_json::to_value(v).map_err(|e| e.to_string())
}

fn execute(request: Request) -> Result<Value, String> {
    match request {
        Request::Capabilities {} => Ok(json!({
            "moves": ["cut", "verify_zero", "verify_dual", "retract"],
            "always_refused_moves": ["assert"],
            "commands": ["capabilities", "schema", "validate_problem", "replay", "preview", "prompt", "complete",
                         "rewrite_replay", "rewrite_reach"],
            "prompt_templates": [application::PROMPT_TEMPLATE_ID],
            "authority_effect": "None",
        })),
        Request::Schema {} => Ok(json!({
            "problem": schemars::schema_for!(ProblemSpec),
            "proposal": schemars::schema_for!(Proposal),
            "request": schemars::schema_for!(Request),
            "replay": schemars::schema_for!(application::Replay),
            "completion": schemars::schema_for!(application::Completion),
        })),
        Request::ValidateProblem { problem } => {
            let problem = Problem::try_from(problem)?;
            let replay = application::replay(problem.clone(), &[])?;
            Ok(json!({ "problem": to_value(problem)?, "state": to_value(replay.state)? }))
        }
        Request::Replay { problem, log } => to_value(application::replay(problem.try_into()?, &log)?),
        Request::Preview { problem, log, action, proposer_id, rationale } => {
            to_value(application::preview(problem.try_into()?, &log, action, &proposer_id, &rationale)?)
        }
        Request::Prompt { problem, log } => to_value(application::prompt(problem.try_into()?, &log)?),
        Request::Complete { problem, log, max_steps } => {
            to_value(application::complete(problem.try_into()?, &log, max_steps)?)
        }
        Request::RewriteReplay { rules, source, steps } => {
            Ok(json!({ "trace": rewrite::replay(&rules, &source, &steps)? }))
        }
        Request::RewriteReach { rules, source } => to_value(rewrite::reachable(&rules, &source)?),
    }
}

/// `{"ok": true, "result": …}` or `{"ok": false, "error": …}`. A refused move is
/// a successful response whose verdict says so; an error means the request
/// itself was malformed or over a limit.
pub fn handle(raw: &[u8]) -> Value {
    let outcome = strict_json::parse_with_limit(raw, MAX_REQUEST_BYTES)
        .and_then(|v| serde_json::from_value::<Request>(v).map_err(|e| e.to_string()))
        .and_then(execute);
    match outcome {
        Ok(result) => json!({ "ok": true, "result": result }),
        Err(error) => json!({ "ok": false, "error": error }),
    }
}
