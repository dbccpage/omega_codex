//! Accepted limits for context operations (CTX-03).
//!
//! The pilot runs synchronously within its finite caps. It enforces one
//! client limit, `max_work_units`, against its exact declared work. It cannot
//! enforce a wall clock, a money budget or a stop handle, so a request carrying
//! any other limit is refused by name (`LIMIT_UNSUPPORTED`) rather than
//! accepted and ignored. The work count is a count of table rows, not a
//! wall-clock bound.
//! AuthorityEffect: None.

use serde_json::{json, Value};

use super::admission::object;
use super::refusal::{ContextRefusal, RefusalCode};
use crate::jcs::Jcs;

/// The one client limit the pilot enforces.
pub const MAX_WORK_UNITS: &str = "max_work_units";

/// Limits checked before execution. `execute` receives only this type, so an
/// operation never sees an unchecked limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AcceptedLimits {
    declared_work_units: u64,
    max_work_units: Option<u64>,
}

fn natural_text(tree: &Jcs) -> Option<u64> {
    let Jcs::String(text) = tree else { return None };
    let canonical = text == "0"
        || (!text.starts_with('0') && !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()));
    if !canonical || text.len() > 19 {
        return None;
    }
    text.parse().ok()
}

impl AcceptedLimits {
    /// Accept `limits` for an operation that will do exactly `declared` work.
    pub(crate) fn accept(limits: Option<&Jcs>, declared: u64) -> Result<Self, ContextRefusal> {
        let mut max_work_units = None;
        if let Some(tree) = limits {
            for (key, value) in object(tree, "limits")? {
                if key != MAX_WORK_UNITS {
                    return Err(ContextRefusal::new(
                        RefusalCode::LimitUnsupported,
                        format!("limits.{key}"),
                    ));
                }
                let max = natural_text(value).ok_or_else(|| {
                    ContextRefusal::new(RefusalCode::WrongType, format!("limits.{key}"))
                })?;
                if max < declared {
                    return Err(ContextRefusal::new(
                        RefusalCode::WorkLimitBelowDeclared,
                        format!("limits.{key}: declared {declared}, limit {max}"),
                    ));
                }
                max_work_units = Some(max);
            }
        }
        Ok(Self {
            declared_work_units: declared,
            max_work_units,
        })
    }

    pub fn declared_work_units(&self) -> u64 {
        self.declared_work_units
    }

    /// Only limits the operation enforces appear here.
    pub fn to_json(&self) -> Value {
        json!({
            "work_units": {
                "declared": self.declared_work_units.to_string(),
                "max": self.max_work_units.map(|m| m.to_string()),
            }
        })
    }
}
