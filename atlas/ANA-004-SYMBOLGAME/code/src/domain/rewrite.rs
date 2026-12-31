//! Finite string rewriting over a declared presentation: replay a path, or
//! enumerate what a term can reach.
//!
//! Recovered from `symbol_game_runtime/rewriting/` (`apply`, `reachable`,
//! `replay_path`). A search that stops at a bound reports `closed = false` and
//! establishes nothing about terms it did not reach.

use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, VecDeque};

pub const MAX_RULES: usize = 64;
pub const MAX_TERM_CHARS: usize = 512;
pub const MAX_EXPANSIONS: u64 = 10_000;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub name: String,
    pub lhs: String,
    pub rhs: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub rule: String,
    /// Position counted in Unicode scalar values.
    pub position: usize,
}

/// Apply `rule` at a scalar position. `None` when the redex is not there.
pub fn apply(rule: &Rule, term: &str, position: usize) -> Option<String> {
    if rule.lhs.is_empty() {
        return None;
    }
    let start = term.char_indices().map(|(i, _)| i).chain([term.len()]).nth(position)?;
    let rest = term[start..].strip_prefix(&rule.lhs)?;
    Some(format!("{}{}{}", &term[..start], rule.rhs, rest))
}

fn bounds(rules: &[Rule], term: &str) -> Result<(), String> {
    if rules.len() > MAX_RULES || term.chars().count() > MAX_TERM_CHARS {
        return Err(format!("at most {MAX_RULES} rules and {MAX_TERM_CHARS} term characters"));
    }
    let mut names = BTreeSet::new();
    for r in rules {
        if r.lhs.is_empty() || r.lhs.chars().count() > MAX_TERM_CHARS || r.rhs.chars().count() > MAX_TERM_CHARS {
            return Err(format!("rule {:?} has an empty or oversized side", r.name));
        }
        if !names.insert(&r.name) {
            return Err(format!("duplicate rule name {:?}", r.name));
        }
    }
    Ok(())
}

/// Replay `steps` from `source`. Returns every intermediate term.
pub fn replay(rules: &[Rule], source: &str, steps: &[Step]) -> Result<Vec<String>, String> {
    bounds(rules, source)?;
    if steps.len() > MAX_EXPANSIONS as usize {
        return Err("too many steps".into());
    }
    let mut trace = vec![source.to_owned()];
    for (i, step) in steps.iter().enumerate() {
        let rule = rules
            .iter()
            .find(|r| r.name == step.rule)
            .ok_or_else(|| format!("step {}: rule {:?} is not declared", i + 1, step.rule))?;
        let next = apply(rule, &trace[i], step.position)
            .ok_or_else(|| format!("step {}: rule {:?} does not apply at {}", i + 1, step.rule, step.position))?;
        if next.chars().count() > MAX_TERM_CHARS {
            return Err(format!("step {}: term exceeds {MAX_TERM_CHARS} characters", i + 1));
        }
        trace.push(next);
    }
    Ok(trace)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, JsonSchema)]
pub struct Reach {
    pub terms: BTreeSet<String>,
    /// True when the set is complete.
    pub closed: bool,
}

pub fn reachable(rules: &[Rule], term: &str) -> Result<Reach, String> {
    bounds(rules, term)?;
    let mut terms = BTreeSet::from([term.to_owned()]);
    let mut frontier = VecDeque::from([term.to_owned()]);
    let mut expansions = 0u64;
    while let Some(current) = frontier.pop_front() {
        let width = current.chars().count();
        for rule in rules {
            let lhs = rule.lhs.chars().count();
            if lhs > width {
                continue;
            }
            for position in 0..=(width - lhs) {
                if expansions >= MAX_EXPANSIONS {
                    return Ok(Reach { terms, closed: false });
                }
                expansions += 1;
                if let Some(next) = apply(rule, &current, position) {
                    if next.chars().count() > MAX_TERM_CHARS {
                        return Ok(Reach { terms, closed: false });
                    }
                    if terms.insert(next.clone()) {
                        frontier.push_back(next);
                    }
                }
            }
        }
    }
    Ok(Reach { terms, closed: true })
}
