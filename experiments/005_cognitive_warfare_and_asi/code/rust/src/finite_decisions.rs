//! Exact observation policies for a fixed, finite family of models.
//! Fixtures supply the available tests, costs, action permissions and assumptions.

mod canonical_json;
mod oracle;
mod replay;

pub(crate) use canonical_json::canonical as legacy_json;
pub use canonical_json::digest;
pub use oracle::OracleError;
pub use replay::{check, replay, CheckError, Execution, Observation};

use num_bigint::BigUint;
use serde::{de::Error as _, Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{Number, Value};
use std::{
    collections::{btree_map::Entry, BTreeMap, BTreeSet},
    fmt,
    hash::Hash,
};

/// An exact, nonnegative number of observation units, encoded as a JSON integer.
#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub struct Cost(BigUint);

impl Cost {
    fn plus(&self, other: &Self) -> Self {
        Self(&self.0 + &other.0)
    }
}

impl From<u64> for Cost {
    fn from(value: u64) -> Self {
        Self(value.into())
    }
}

impl From<BigUint> for Cost {
    fn from(value: BigUint) -> Self {
        Self(value)
    }
}

impl fmt::Display for Cost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl Serialize for Cost {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.to_string()
            .parse::<Number>()
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Cost {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let number = Number::deserialize(deserializer)?;
        BigUint::parse_bytes(number.as_str().as_bytes(), 10)
            .map(Self)
            .ok_or_else(|| D::Error::custom("expected a nonnegative integer cost"))
    }
}

#[derive(Deserialize)]
struct Test {
    cost: Cost,
    outcomes: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct FixtureInput {
    models: Vec<String>,
    actions: BTreeMap<String, Vec<String>>,
    tests: BTreeMap<String, Test>,
    assumptions: Value,
}

/// Validated finite data with the full supplied JSON bound into its receipts.
/// The optimizer supports at most twelve models and ten tests. Receipt replay
/// needs only the supplied policy and does not enumerate candidate policies.
pub struct Fixture {
    models: Vec<String>,
    actions: BTreeMap<String, BTreeSet<String>>,
    tests: BTreeMap<String, Test>,
    assumptions: Value,
    context: Option<Value>,
    sha256: String,
}

impl Fixture {
    pub fn from_value(value: &Value) -> Result<Self, serde_json::Error> {
        let input = FixtureInput::deserialize(value)?;
        let models: BTreeSet<_> = input.models.iter().map(String::as_str).collect();
        if models.is_empty() || models.len() != input.models.len() {
            return Err(serde_json::Error::custom("require unique model IDs"));
        }
        if input.actions.len() != models.len() || !declared(&input.assumptions) {
            return Err(serde_json::Error::custom(
                "complete action table and assumptions required",
            ));
        }
        let mut actions = BTreeMap::new();
        for (model, supplied) in input.actions {
            let count = supplied.len();
            let allowed: BTreeSet<_> = supplied.into_iter().collect();
            if !models.contains(model.as_str()) || allowed.len() != count {
                return Err(serde_json::Error::custom(
                    "action table must contain one unique string list per model",
                ));
            }
            actions.insert(model, allowed);
        }
        for (name, test) in &input.tests {
            if test.cost.0 == BigUint::ZERO {
                return Err(serde_json::Error::custom(format!(
                    "test {name:?} needs positive integer cost"
                )));
            }
            if test.outcomes.len() != models.len()
                || test
                    .outcomes
                    .keys()
                    .any(|model| !models.contains(model.as_str()))
            {
                return Err(serde_json::Error::custom(format!(
                    "test {name:?} needs one string outcome per model"
                )));
            }
        }
        Ok(Self {
            models: input.models,
            actions,
            tests: input.tests,
            assumptions: input.assumptions,
            context: value.get("context").cloned(),
            sha256: digest(value)?,
        })
    }

    pub fn models(&self) -> &[String] {
        &self.models
    }

    pub fn context(&self) -> Option<&Value> {
        self.context.as_ref()
    }

    /// Intersect the allowed actions of the named models. Empty input returns no action.
    pub fn common<'a>(&'a self, models: &[&str]) -> Result<BTreeSet<&'a str>, OracleError> {
        let rows = models
            .iter()
            .map(|&model| self.actions.get(model).ok_or(OracleError::UnknownModel))
            .collect::<Result<Vec<_>, _>>()?;
        let Some((first, rest)) = rows.split_first() else {
            return Ok(BTreeSet::new());
        };
        Ok(first
            .iter()
            .filter(|action| rest.iter().all(|row| row.contains(*action)))
            .map(String::as_str)
            .collect())
    }
}

impl<'de> Deserialize<'de> for Fixture {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Self::from_value(&Value::deserialize(deserializer)?).map_err(D::Error::custom)
    }
}

fn declared(value: &Value) -> bool {
    match value {
        Value::Null => false,
        Value::Bool(value) => *value,
        Value::Number(number) => number.as_f64().is_none_or(|number| number != 0.0),
        Value::String(text) => !text.is_empty(),
        Value::Array(values) => !values.is_empty(),
        Value::Object(fields) => !fields.is_empty(),
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Target {
    Action,
    Identity,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum Policy {
    Test {
        test: String,
        children: BTreeMap<String, Policy>,
    },
    Leaf {
        models: Vec<String>,
        #[serde(deserialize_with = "Option::deserialize")]
        action: Option<String>,
    },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Decision {
    Certified { worst_cost: Cost, tree: Policy },
    UnresolvedBudget { worst_cost: Cost, tree: Policy },
    Impossible { certificate: Vec<String> },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct Receipt {
    pub version: u32,
    pub fixture_sha256: String,
    pub assumptions: Value,
    pub target: Target,
    pub budget: Cost,
    pub replay: String,
    #[serde(flatten)]
    pub decision: Decision,
}

/// Each occupied report fiber must share at least one supplied action.
pub fn sufficient<R: Ord, A: Ord>(
    rows: impl IntoIterator<Item = (R, impl IntoIterator<Item = A>)>,
) -> bool {
    let mut permitted = BTreeMap::new();
    for (report, actions) in rows {
        let actions: BTreeSet<_> = actions.into_iter().collect();
        let common = match permitted.entry(report) {
            Entry::Vacant(entry) => entry.insert(actions),
            Entry::Occupied(entry) => {
                let common: &mut BTreeSet<_> = entry.into_mut();
                common.retain(|action| actions.contains(action));
                common
            }
        };
        if common.is_empty() {
            return false;
        }
    }
    true
}

/// A query is reproducible from the reported labels if it has a readout on their image.
pub fn query_sufficient<R: Eq + Hash, A: PartialEq>(
    rows: impl IntoIterator<Item = (R, A)>,
) -> bool {
    crate::decoder(rows).is_some()
}
