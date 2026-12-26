use super::canonical_json::same_metadata;
use super::{Cost, Decision, Fixture, Policy, Receipt, Target};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckError {
    ReceiptMismatch,
    InvalidCertificate,
    InvalidPolicy,
    NotCertified,
    UnexpectedObservation,
    UntrustedObservation,
    OutcomeOutsideFamily,
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ReceiptMismatch => "receipt fixture, version, budget, or target does not match",
            Self::InvalidCertificate => "invalid full-signature obstruction",
            Self::InvalidPolicy => "policy, reported cost, or budget status failed verification",
            Self::NotCertified => "only certified plans can be executed",
            Self::UnexpectedObservation => "observation does not match policy",
            Self::UntrustedObservation => "untrusted context or source",
            Self::OutcomeOutsideFamily => "outcome outside model family",
        })
    }
}

impl std::error::Error for CheckError {}

/// Replay the supplied policy or obstruction against the trusted fixture, budget,
/// and target. This checks conditional feasibility and cost independently of the
/// optimizing recurrence.
pub fn check(
    fixture: &Fixture,
    receipt: &Receipt,
    budget: &Cost,
    target: Target,
) -> Result<(), CheckError> {
    if receipt.version != 1
        || receipt.fixture_sha256 != fixture.sha256
        || !same_metadata(&receipt.assumptions, &fixture.assumptions)
        || &receipt.budget != budget
        || receipt.target != target
    {
        return Err(CheckError::ReceiptMismatch);
    }
    let (claimed, tree) = match &receipt.decision {
        Decision::Impossible { certificate } => {
            return valid_obstruction(fixture, certificate, target)
                .then_some(())
                .ok_or(CheckError::InvalidCertificate);
        }
        Decision::Certified { worst_cost, tree }
        | Decision::UnresolvedBudget { worst_cost, tree } => (worst_cost, tree),
    };
    let models: Vec<_> = fixture.models.iter().map(String::as_str).collect();
    let actual = walk(fixture, tree, &models, &mut BTreeSet::new(), target)
        .ok_or(CheckError::InvalidPolicy)?;
    let certified = matches!(receipt.decision, Decision::Certified { .. });
    if &actual != claimed || certified != (&actual <= budget) {
        return Err(CheckError::InvalidPolicy);
    }
    Ok(())
}

fn valid_obstruction(fixture: &Fixture, models: &[String], target: Target) -> bool {
    let Some(first) = models.first() else {
        return false;
    };
    if models.iter().collect::<BTreeSet<_>>().len() != models.len()
        || models
            .iter()
            .any(|model| !fixture.actions.contains_key(model))
    {
        return false;
    }
    let unresolved = match target {
        Target::Action => !fixture.actions[first].iter().any(|action| {
            models
                .iter()
                .all(|model| fixture.actions[model].contains(action))
        }),
        Target::Identity => models.len() > 1,
    };
    unresolved
        && fixture.tests.values().all(|test| {
            models
                .iter()
                .all(|model| test.outcomes[model] == test.outcomes[first])
        })
}

fn walk<'p>(
    fixture: &Fixture,
    tree: &'p Policy,
    models: &[&str],
    used: &mut BTreeSet<&'p str>,
    target: Target,
) -> Option<Cost> {
    match tree {
        Policy::Leaf {
            models: claimed_models,
            action,
        } => {
            if !claimed_models
                .iter()
                .map(String::as_str)
                .eq(models.iter().copied())
            {
                return None;
            }
            let valid = match target {
                Target::Action => action.as_ref().is_some_and(|action| {
                    models
                        .iter()
                        .all(|&model| fixture.actions[model].contains(action))
                }),
                Target::Identity => models.len() == 1 && action.is_none(),
            };
            valid.then(Cost::default)
        }
        Policy::Test { test, children } => {
            let table = fixture.tests.get(test)?;
            if !used.insert(test) {
                return None;
            }
            let mut cells = BTreeMap::<&str, Vec<&str>>::new();
            for &model in models {
                cells.entry(&table.outcomes[model]).or_default().push(model);
            }
            if cells.len() <= 1 || cells.len() != children.len() {
                return None;
            }
            let mut worst = Cost::default();
            for (outcome, residual) in cells {
                let cost = walk(fixture, children.get(outcome)?, &residual, used, target)?;
                worst = worst.max(cost);
            }
            used.remove(test.as_str());
            Some(table.cost.plus(&worst))
        }
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct Observation {
    pub test: String,
    pub outcome: String,
    pub source: String,
    pub context: Value,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Execution {
    PendingObservation {
        spent: Cost,
    },
    ActionAuthorized {
        action: String,
        residual_models: Vec<String>,
        spent: Cost,
    },
    NoActionMandate {
        action: Option<String>,
        residual_models: Vec<String>,
        spent: Cost,
    },
}

/// Execute only a certified policy. The journal supplies each synthetic observation,
/// and the caller supplies the list of actions authorized by the mandate.
pub fn replay(
    fixture: &Fixture,
    receipt: &Receipt,
    journal: &[Observation],
    mandate: &[&str],
    budget: &Cost,
    target: Target,
) -> Result<Execution, CheckError> {
    check(fixture, receipt, budget, target)?;
    let Decision::Certified { tree, .. } = &receipt.decision else {
        return Err(CheckError::NotCertified);
    };
    let (mut node, mut spent) = (tree, Cost::default());
    for observation in journal {
        let Policy::Test { test, children } = node else {
            return Err(CheckError::UnexpectedObservation);
        };
        if observation.test != *test {
            return Err(CheckError::UnexpectedObservation);
        }
        if !fixture
            .context
            .as_ref()
            .is_some_and(|expected| same_metadata(expected, &observation.context))
            || observation.source != "synthetic-oracle-v1"
        {
            return Err(CheckError::UntrustedObservation);
        }
        node = children
            .get(&observation.outcome)
            .ok_or(CheckError::OutcomeOutsideFamily)?;
        spent = spent.plus(&fixture.tests[test].cost);
    }
    Ok(match node {
        Policy::Test { .. } => Execution::PendingObservation { spent },
        Policy::Leaf { models, action } => match action {
            Some(action) if target == Target::Action && mandate.contains(&action.as_str()) => {
                Execution::ActionAuthorized {
                    action: action.clone(),
                    residual_models: models.clone(),
                    spent,
                }
            }
            _ => Execution::NoActionMandate {
                action: action.clone(),
                residual_models: models.clone(),
                spent,
            },
        },
    })
}
