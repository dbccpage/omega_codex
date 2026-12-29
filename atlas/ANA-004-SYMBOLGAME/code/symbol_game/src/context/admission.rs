//! Raw-byte admission for context requests (ticket EC-09a).
//!
//! The body is admitted in one pass by the shared screen (`jcs_subset.rs`):
//! duplicate keys at any depth, a BOM, carriage returns, invalid UTF-8,
//! non-integer numbers, `-0`, out-of-range integers and oversize input are
//! refused before any value exists. `serde_json::Value` never sees unadmitted
//! bytes. Two digests stay apart: `input_sha256` over the bytes as received,
//! and the operation's normalized digest.
//! AuthorityEffect: None.

use sha2::{Digest, Sha256};

use super::refusal::{ContextRefusal, RefusalCode};
use super::registry::OperationId;
use crate::jcs::{admit, Jcs, Limits, CONTEXT_LIMITS, CONTEXT_VERIFY_LIMITS};

/// New canonical records order object keys by UTF-16 code units.
pub const CANON_JCS_UTF16: &str = "omega.canon.jcs-utf16.v1";
/// Key order of digests kept compatible with Python `sort_keys`: code points.
pub const CANON_PY_SORTKEYS: &str = "omega.canon.py-sortkeys.v1";

/// SHA-256 hex of the body exactly as received.
pub fn input_sha256(body: &[u8]) -> String {
    hex::encode(Sha256::digest(body))
}

/// Shared admission and transport limits for each operation.
pub(crate) fn request_limits(operation: OperationId) -> Limits {
    match operation {
        OperationId::ObservationCostSolve => CONTEXT_LIMITS,
        OperationId::ObservationCostVerify => CONTEXT_VERIFY_LIMITS,
    }
}

/// Admit a raw body, or refuse it with the screen's code.
pub(crate) fn admit_body(body: &[u8], operation: OperationId) -> Result<Jcs, ContextRefusal> {
    admit(body, request_limits(operation))
        .map_err(|f| ContextRefusal::new(RefusalCode::Admission(f.code), f.detail))
}

/// Encode an admitted tree with the UTF-16 key order used for new canonical records.
#[cfg(test)]
pub(crate) fn jcs_utf16_bytes(tree: &Jcs) -> Option<Vec<u8>> {
    tree.canonical_bytes().ok()
}

/// The members of an admitted object, or a typed refusal naming `scope`.
pub(crate) fn object<'a>(
    tree: &'a Jcs,
    scope: &str,
) -> Result<&'a [(String, Jcs)], ContextRefusal> {
    match tree {
        Jcs::Object(pairs) => Ok(pairs),
        _ => Err(ContextRefusal::new(RefusalCode::WrongType, scope)),
    }
}

/// Exactly the `required` keys, plus any of `optional`; anything else is an
/// unknown field, refused by name (an `operator`, `allow_paid` or `price`
/// field included: the host stamps the operator and no body grants payment).
pub(crate) fn exact_fields<'a>(
    pairs: &'a [(String, Jcs)],
    required: &[&str],
    optional: &[&str],
    scope: &str,
) -> Result<Vec<Option<&'a Jcs>>, ContextRefusal> {
    if let Some((key, _)) = pairs
        .iter()
        .find(|(k, _)| !required.contains(&k.as_str()) && !optional.contains(&k.as_str()))
    {
        return Err(ContextRefusal::new(
            RefusalCode::UnknownField,
            format!("{scope}{key}"),
        ));
    }
    let get = |name: &str| pairs.iter().find(|(k, _)| k == name).map(|(_, v)| v);
    let mut out = Vec::new();
    for name in required {
        out.push(Some(get(name).ok_or_else(|| {
            ContextRefusal::new(RefusalCode::MissingField, format!("{scope}{name}"))
        })?));
    }
    out.extend(optional.iter().map(|name| get(name)));
    Ok(out)
}

/// The admitted request: the operation's payload and its optional limits.
pub struct Envelope<'a> {
    pub(crate) instance: &'a Jcs,
    pub(crate) certificate: Option<&'a Jcs>,
    pub(crate) limits: Option<&'a Jcs>,
}

impl<'a> Envelope<'a> {
    /// `{"instance": ..., "limits"?: ...}` for solve, plus `"certificate"`
    /// for verify.
    pub(crate) fn read(tree: &'a Jcs, operation: OperationId) -> Result<Self, ContextRefusal> {
        let pairs = object(tree, "body")?;
        match operation {
            OperationId::ObservationCostSolve => {
                let f = exact_fields(pairs, &["instance"], &["limits"], "")?;
                Ok(Self {
                    instance: f[0].unwrap_or(&Jcs::Null),
                    certificate: None,
                    limits: f[1],
                })
            }
            OperationId::ObservationCostVerify => {
                let f = exact_fields(pairs, &["instance", "certificate"], &["limits"], "")?;
                Ok(Self {
                    instance: f[0].unwrap_or(&Jcs::Null),
                    certificate: f[1],
                    limits: f[2],
                })
            }
        }
    }
}

/// Convert an admitted tree to a `serde_json::Value` for a solver API that
/// takes one. Only admitted trees reach this; integers are within the safe
/// range by admission.
pub(crate) fn to_value(tree: &Jcs) -> serde_json::Value {
    use serde_json::Value;
    match tree {
        Jcs::Null => Value::Null,
        Jcs::Bool(b) => Value::Bool(*b),
        Jcs::Integer(i) => Value::from(*i),
        Jcs::String(s) => Value::String(s.clone()),
        Jcs::Array(items) => Value::Array(items.iter().map(to_value).collect()),
        Jcs::Object(pairs) => Value::Object(
            pairs
                .iter()
                .map(|(k, v)| (k.clone(), to_value(v)))
                .collect(),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_two_key_orders_differ_and_each_digest_is_pinned() {
        // U+E000 is one UTF-16 unit; U+1F600 is a surrogate pair starting at
        // 0xD83D, so UTF-16 order puts it first and code-point order last.
        let body = "{\"\u{E000}\":1,\"\u{1F600}\":2}".as_bytes();
        let tree = admit_body(body, OperationId::ObservationCostSolve).unwrap();
        let utf16 = jcs_utf16_bytes(&tree).unwrap();
        assert_eq!(utf16, "{\"\u{1F600}\":2,\"\u{E000}\":1}".as_bytes());
        let code_point = serde_json::to_string(&to_value(&tree)).unwrap();
        assert_eq!(code_point, "{\"\u{E000}\":1,\"\u{1F600}\":2}");
        assert_eq!(
            input_sha256(&utf16),
            "28c95d1bbb2209223307e62f489020e8f9e0cfa16adf2daf6d88127a1e8dd22a"
        );
        assert_eq!(
            input_sha256(code_point.as_bytes()),
            "871954531859c7572c6279f90eb83a594ddc3a289e8bdc28d2a84ffb8c1a1703"
        );
    }
}
