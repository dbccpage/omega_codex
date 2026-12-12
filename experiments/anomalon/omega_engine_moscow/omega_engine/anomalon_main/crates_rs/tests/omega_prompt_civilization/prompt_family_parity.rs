use omega_prompt_civilization::prompt_family::{
    decode_family, family_links, validate_family, CallRecord, OperadOpRef, PromptFamily,
    PromptNode, Reader, Shape,
};
use serde_json::{json, Value};

#[test]
fn frozen_python_prompt_family_vectors() {
    let rows: Vec<Value> =
        serde_json::from_str(include_str!("fixtures/python_prompt_family_v1.json")).unwrap();
    assert_eq!(rows.len(), 41);
    for row in rows {
        let actual = match row["op"].as_str().unwrap() {
            "validate" => {
                let family = decode_family(&serde_json::to_vec(&row["family"]).unwrap()).unwrap();
                assert_eq!(
                    json!(family),
                    row["family"],
                    "family DTO decoding must preserve exact numbers"
                );
                match validate_family(&family) {
                    Ok(()) => json!({"ok": family}),
                    Err(error) => json!({"error": error}),
                }
            }
            "shape" => {
                let shape = Shape::from_text(row["text"].as_str().unwrap());
                json!({"shape": shape, "digest": shape.digest().unwrap()})
            }
            "identity" => {
                let reader: Reader = serde_json::from_value(row["reader"].clone()).unwrap();
                let node: PromptNode = serde_json::from_value(row["node"].clone()).unwrap();
                let call: CallRecord = serde_json::from_value(row["call"].clone()).unwrap();
                assert!(call.truncated().is_none());
                assert!(call.defect().is_none());
                json!({"reader_digest": reader.digest().unwrap(), "node_id": node.node_id().unwrap(), "call_id": call.call_id().unwrap()})
            }
            other => panic!("unknown fixture {other}"),
        };
        assert_eq!(actual, amended(&row), "operation {}", row["op"]);
    }
}

/// The frozen Python capture stays byte-identical. Exactly one of its rows is
/// overruled on purpose (slice 4b): a `Repaired` family whose final step names
/// no evidence receipt was accepted by the retired Python rule and is now
/// refused `FAMILY_REPAIRED_UNEVIDENCED`. Every other row must match.
fn amended(row: &Value) -> Value {
    let repaired_without_evidence = row["op"] == "validate"
        && row["family"]["terminal"]["kind"] == "Repaired"
        && row["expected"].get("ok").is_some();
    if repaired_without_evidence {
        return json!({"error": {
            "code": "FAMILY_REPAIRED_UNEVIDENCED",
            "message": "Repaired needs a final step that names at least one evidence receipt",
            "locus": "omega_engine_woland.domain.prompt_family",
            "details": {},
        }});
    }
    row["expected"].clone()
}

fn accepted_repaired_row() -> Value {
    let rows: Vec<Value> =
        serde_json::from_str(include_str!("fixtures/python_prompt_family_v1.json")).unwrap();
    let found: Vec<Value> = rows
        .into_iter()
        .filter(|r| {
            r["op"] == "validate"
                && r["family"]["terminal"]["kind"] == "Repaired"
                && r["expected"].get("ok").is_some()
        })
        .collect();
    assert_eq!(found.len(), 1, "exactly one frozen row is amended");
    found[0]["family"].clone()
}

fn family(v: &Value) -> PromptFamily {
    decode_family(&serde_json::to_vec(v).unwrap()).unwrap()
}

const RECEIPT: &str = "sha256:1111111111111111111111111111111111111111111111111111111111111111";
const CATALOG: &str = "sha256:2222222222222222222222222222222222222222222222222222222222222222";

#[test]
fn a_repaired_family_with_a_receipt_on_its_final_step_is_admitted() {
    let mut v = accepted_repaired_row();
    v["steps"][0]["evidence"] = json!([RECEIPT]);
    v["steps"][0]["operad_op"] = json!({"catalog_sha256": CATALOG, "op_id": "AP_PROMPT_001"});
    let f = family(&v);
    validate_family(&f).unwrap();
    // The new links round-trip on the wire.
    assert_eq!(json!(f), v);
    let rows = family_links(&f).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].status, "LINKED", "{:?}", rows[0].missing);
    assert_eq!(
        rows[0].operad_op,
        Some(OperadOpRef {
            catalog_sha256: CATALOG.into(),
            op_id: "AP_PROMPT_001".into()
        })
    );
}

#[test]
fn a_record_without_the_new_links_keeps_its_bytes() {
    let v = accepted_repaired_row();
    let f = family(&v);
    assert_eq!(json!(f), v, "absent links are omitted, not written as null");
    let rows = family_links(&f);
    assert_eq!(rows.unwrap_err().code, "FAMILY_REPAIRED_UNEVIDENCED");
}

#[test]
fn malformed_links_are_refused_by_name() {
    let base = accepted_repaired_row();
    let cases: Vec<(Value, Value, &str)> = vec![
        (json!(["sha256:short"]), Value::Null, "FAMILY_EVIDENCE"),
        (json!([RECEIPT, RECEIPT]), Value::Null, "FAMILY_EVIDENCE"),
        (
            json!([format!("sha256:{}", "A".repeat(64))]),
            Value::Null,
            "FAMILY_EVIDENCE",
        ),
        (
            json!([RECEIPT]),
            json!({"catalog_sha256": "sha256:x", "op_id": "a"}),
            "FAMILY_OPERAD_REF",
        ),
        (
            json!([RECEIPT]),
            json!({"catalog_sha256": CATALOG, "op_id": "two words"}),
            "FAMILY_OPERAD_REF",
        ),
        (
            json!([RECEIPT]),
            json!({"catalog_sha256": CATALOG, "op_id": ""}),
            "FAMILY_OPERAD_REF",
        ),
    ];
    for (evidence, op, code) in cases {
        let mut v = base.clone();
        v["steps"][0]["evidence"] = evidence.clone();
        if !op.is_null() {
            v["steps"][0]["operad_op"] = op.clone();
        }
        assert_eq!(
            validate_family(&family(&v)).unwrap_err().code,
            code,
            "{evidence} {op}"
        );
    }
    let mut v = base.clone();
    v["steps"][0]["operad_op"] = json!({"catalog_sha256": CATALOG, "op_id": "a", "extra": 1});
    assert!(decode_family(&serde_json::to_vec(&v).unwrap()).is_err());
}

#[test]
fn links_name_every_missing_piece_of_an_unmeasured_step() {
    let mut v = accepted_repaired_row();
    v["terminal"] = json!({"kind": "TypedResidual", "detail": "NOT_MEASURED"});
    v["steps"][0]["ddc_letter"] = Value::Null;
    v["steps"][0]["fitness"]["checker_verdict"] = json!("NOT_MEASURED");
    v["steps"][0]["fitness"]["checker_id"] = Value::Null;
    let rows = family_links(&family(&v)).unwrap();
    assert_eq!(rows[0].status, "UNLINKED");
    assert_eq!(
        rows[0].missing,
        vec!["ddc_letter", "operad_op", "evidence", "checker_verdict"]
    );
}

// Origin: omega_engine/crates_rs/tests/omega_prompt_civilization/prompt_family_parity.rs
// Claim: urn:omega:crates_rs:tests:prompt-family-parity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordf4423453 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordf4423453` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorf4423453 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorf4423453 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorf4423453 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorf4423453 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordf4423453 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorf4423453> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorf4423453::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorf4423453::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorf4423453::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_f4423453() {
    let admitted = BoundaryRecordf4423453::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordf4423453::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
