//! Report-fiber evaluation for a supplied finite table.
//!
//! The native receipt covers the finite collision or decoder result.
//! The Python certificate's wire format and replay protocol belong to a
//! separate layer.

use std::collections::{btree_map::Entry, BTreeMap};

use serde::{Deserialize, Serialize};
use serde_json::Value;
use thiserror::Error;

/// A state and its report and query values. Values must be exact JSON.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct DescentRow {
    pub state_id: String,
    pub report: Value,
    pub query: Value,
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum DescentError {
    #[error("scope_id must be a nonempty string")]
    EmptyScope,
    #[error("state_id must be a nonempty string")]
    EmptyStateId,
    #[error("duplicate state ID: {0}")]
    DuplicateStateId(String),
    #[error("report and query values require exact integers or rational strings")]
    InexactNumber,
}

/// Two distinct states with equal reports and different queries.
#[derive(Debug)]
pub struct DescentCollision<'a> {
    pub left: &'a DescentRow,
    pub right: &'a DescentRow,
}

#[derive(Debug)]
pub struct DescentReceipt<'a> {
    pub scope_id: &'a str,
    pub carrier_size: usize,
    pub outcome: DescentOutcome<'a>,
}

#[derive(Debug)]
pub enum DescentOutcome<'a> {
    ReportInsufficient { collision: DescentCollision<'a> },
    DecoderVerified { decoder: Vec<DecoderEntry<'a>> },
}

#[derive(Debug)]
pub struct DecoderEntry<'a> {
    pub report: &'a Value,
    pub query: &'a Value,
}

impl DescentReceipt<'_> {
    /// Schema identifier for this native evaluator result.
    pub const fn schema(&self) -> &'static str {
        "lggr.descent.v1"
    }

    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }

    pub const fn status(&self) -> &'static str {
        match self.outcome {
            DescentOutcome::ReportInsufficient { .. } => "REPORT_INSUFFICIENT",
            DescentOutcome::DecoderVerified { .. } => "DECODER_VERIFIED",
        }
    }
}

/// Find a report collision or build a decoder on the realized reports.
pub fn analyze_descent<'a>(
    rows: &'a [DescentRow],
    scope_id: &'a str,
) -> Result<DescentReceipt<'a>, DescentError> {
    if scope_id.trim().is_empty() {
        return Err(DescentError::EmptyScope);
    }

    let mut ordered: Vec<_> = rows.iter().collect();
    ordered.sort_unstable_by(|left, right| left.state_id.cmp(&right.state_id));
    if let Some(pair) = ordered
        .windows(2)
        .find(|pair| pair[0].state_id == pair[1].state_id)
    {
        return Err(DescentError::DuplicateStateId(pair[0].state_id.clone()));
    }

    let keyed_rows = ordered
        .into_iter()
        .map(|row| {
            if row.state_id.trim().is_empty() {
                return Err(DescentError::EmptyStateId);
            }
            Ok((exact_key(&row.report)?, exact_key(&row.query)?, row))
        })
        .collect::<Result<Vec<_>, _>>()?;

    let receipt = |outcome| DescentReceipt {
        scope_id,
        carrier_size: rows.len(),
        outcome,
    };
    let mut representatives: BTreeMap<String, (String, &DescentRow)> = BTreeMap::new();
    for (report, query, row) in keyed_rows {
        match representatives.entry(report) {
            Entry::Occupied(entry) => {
                let (previous_query, previous_row) = entry.get();
                if previous_query != &query {
                    return Ok(receipt(DescentOutcome::ReportInsufficient {
                        collision: DescentCollision {
                            left: previous_row,
                            right: row,
                        },
                    }));
                }
            }
            Entry::Vacant(entry) => {
                entry.insert((query, row));
            }
        }
    }
    let decoder = representatives
        .into_values()
        .map(|(_, row)| DecoderEntry {
            report: &row.report,
            query: &row.query,
        })
        .collect();
    Ok(receipt(DescentOutcome::DecoderVerified { decoder }))
}

fn exact_key(value: &Value) -> Result<String, DescentError> {
    fn validate(value: &Value) -> Result<(), DescentError> {
        match value {
            Value::Number(number) if number.is_f64() => Err(DescentError::InexactNumber),
            Value::Array(items) => items.iter().try_for_each(validate),
            Value::Object(items) => items.values().try_for_each(validate),
            _ => Ok(()),
        }
    }

    validate(value)?;
    let mut sorted = value.clone();
    sorted.sort_all_objects();
    Ok(sorted.to_string())
}

#[cfg(test)]
mod tests {
    use super::{analyze_descent, DescentOutcome, DescentRow};
    use serde_json::json;

    #[test]
    fn report_fiber_collision_is_insufficient() {
        let rows = [
            DescentRow {
                state_id: "s1".into(),
                report: json!("r1"),
                query: json!(1),
            },
            DescentRow {
                state_id: "s2".into(),
                report: json!("r1"),
                query: json!(2),
            },
        ];

        let receipt = analyze_descent(&rows, "selftest").expect("valid finite table");
        assert_eq!(receipt.schema(), "lggr.descent.v1");
        assert_eq!(receipt.authority_effect(), "None");
        assert_eq!(receipt.scope_id, "selftest");
        assert_eq!(receipt.status(), "REPORT_INSUFFICIENT");
        let DescentOutcome::ReportInsufficient { collision } = receipt.outcome else {
            panic!("expected a collision");
        };
        assert_eq!(collision.left.state_id, "s1");
        assert_eq!(collision.left.report, json!("r1"));
        assert_eq!(collision.left.query, json!(1));
        assert_eq!(collision.right.state_id, "s2");
        assert_eq!(collision.right.report, json!("r1"));
        assert_eq!(collision.right.query, json!(2));
    }

    #[test]
    fn boolean_and_integer_one_do_not_share_a_fiber() {
        let rows = [
            DescentRow {
                state_id: "bool".into(),
                report: json!(true),
                query: json!("keep"),
            },
            DescentRow {
                state_id: "integer".into(),
                report: json!(1),
                query: json!("drop"),
            },
        ];

        let receipt = analyze_descent(&rows, "selftest").expect("valid finite table");
        assert_eq!(receipt.schema(), "lggr.descent.v1");
        assert_eq!(receipt.authority_effect(), "None");
        assert_eq!(receipt.status(), "DECODER_VERIFIED");
        let DescentOutcome::DecoderVerified { decoder } = receipt.outcome else {
            panic!("expected a decoder");
        };
        let pairs: Vec<_> = decoder
            .iter()
            .map(|entry| (entry.report, entry.query))
            .collect();
        assert_eq!(
            pairs,
            vec![(&json!(1), &json!("drop")), (&json!(true), &json!("keep"))]
        );
    }
}
