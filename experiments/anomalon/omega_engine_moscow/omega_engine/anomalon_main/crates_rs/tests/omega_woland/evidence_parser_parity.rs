use omega_woland::evidence_parse::{
    parse_checker_receipt, parse_structured_critique, CritiqueStatus, StructuredCritique,
};
use serde_json::{json, Value};

fn eval_checker_receipt_row(row: &Value) -> Value {
    let raw = hex::decode(row["raw_hex"].as_str().unwrap()).unwrap();
    match parse_checker_receipt(&raw) {
        Ok(record) => {
            assert_eq!(json!(record.verdict()), row["expected"]["ok"]["verdict"]);
            assert_eq!(
                json!(record.candidate_content_sha256()),
                row["expected"]["ok"]["candidate_content_sha256"]
            );
            assert_eq!(
                json!(record.checker_id()),
                row["expected"]["ok"]["checker_id"]
            );
            assert_eq!(
                json!(record.candidate_id()),
                row["expected"]["ok"]["candidate_id"]
            );
            json!({"ok":record.to_dict()})
        }
        Err(error) => json!({"error":error}),
    }
}

fn eval_critique_row(row: &Value) -> Value {
    match parse_structured_critique(&row["input"]) {
        Ok(record) => {
            assert_eq!(json!(record.blocking()), row["expected"]["ok"]["blocking"]);
            assert_eq!(json!(record.status()), row["expected"]["ok"]["status"]);
            assert_eq!(
                json!(record.challenge_kind()),
                row["expected"]["ok"]["challenge_kind"]
            );
            assert_eq!(
                json!(record.counterexample()),
                row["expected"]["ok"]["counterexample"]
            );
            json!({"ok":record.to_dict()})
        }
        Err(error) => json!({"error":error}),
    }
}

#[test]
fn frozen_python_checker_receipt_and_structured_critique_semantics(
) -> Result<(), Box<dyn std::error::Error>> {
    let fixture: Value =
        serde_json::from_str(include_str!("fixtures/python_evidence_parsers_v1.json"))?;
    let rows = fixture["vectors"].as_array().ok_or("vectors required")?;
    assert_eq!(rows.len(), 93);
    for (index, row) in rows.iter().enumerate() {
        let actual = match row["op"].as_str().unwrap() {
            "checker_receipt" => eval_checker_receipt_row(row),
            "critique" => eval_critique_row(row),
            op => panic!("unknown op {op}"),
        };
        assert_eq!(
            actual, row["expected"],
            "parser vector {index}: {}",
            row["op"]
        );
    }
    Ok(())
}

#[test]
fn malformed_critique_cannot_be_constructed_as_nonblocking() {
    let error = StructuredCritique::new(
        CritiqueStatus::Malformed,
        false,
        String::new(),
        "LOGIC".into(),
        "bad reply".into(),
    )
    .expect_err("fail closed");
    assert_eq!(error.code, "WOLAND_EVIDENCE_VALUE_ERROR");
    assert!(StructuredCritique::new(
        CritiqueStatus::Structured,
        false,
        String::new(),
        "UNKNOWN".into(),
        String::new()
    )
    .is_err());
    let finding = parse_structured_critique(&json!("```critique\n{bad JSON}\n```"))
        .expect("malformed finding");
    assert!(finding.blocking());
    assert_eq!(finding.status(), CritiqueStatus::Malformed);
    assert!(parse_checker_receipt(b"\xff").is_err());
}

const RECEIPT_HEAD: &str = r#""candidate_content_sha256": "sha256:0db52f4076c082518412afd3dd3576e2cb0c63703fd7fed5e23ade60efef31d9", "checker_id": "host.check""#;

fn receipt_error(body: &str) -> String {
    match parse_checker_receipt(body.as_bytes()) {
        Ok(record) => panic!("receipt admitted: {:?}", record.to_dict()),
        Err(error) => error.message,
    }
}

// WH-05: before the shared decoder, serde_json kept the last duplicate value
// and this receipt parsed as REJECTED.
#[test]
fn duplicate_key_refused() {
    let body = format!(r#"{{"verdict": "ACCEPTED", {RECEIPT_HEAD}, "verdict": "REJECTED"}}"#);
    let message = receipt_error(&body);
    assert!(message.contains("MODEL_JSON_DUPLICATE_KEY"), "{message}");
    assert!(
        message.contains("\"verdict\""),
        "the refusal names the key: {message}"
    );
    let critique = parse_structured_critique(&json!(
        "```critique\n{\"blocking\": false, \"blocking\": true, \"counterexample\": \"w\"}\n```"
    ))
    .expect("a malformed finding, not an error");
    assert_eq!(critique.status(), CritiqueStatus::Malformed);
    assert!(critique.blocking());
    assert!(critique.parse_error().contains("MODEL_JSON_DUPLICATE_KEY"));
}

#[test]
fn decimal_numeral_refused() {
    for numeral in ["1.5", "1e3", "-0", "9007199254740992"] {
        let body = format!(r#"{{"verdict": "ACCEPTED", {RECEIPT_HEAD}, "unused": {numeral}}}"#);
        let message = receipt_error(&body);
        assert!(
            message.contains("MODEL_JSON_NUMERAL_REFUSED"),
            "{numeral}: {message}"
        );
    }
    let body = format!(r#"{{"verdict": "ACCEPTED", {RECEIPT_HEAD}, "unused": 9007199254740991}}"#);
    assert!(parse_checker_receipt(body.as_bytes()).is_ok());
}

#[test]
fn depth_bound_refused() {
    let deep = format!("{}{}", "[".repeat(40), "]".repeat(40));
    let body = format!(r#"{{"verdict": "ACCEPTED", {RECEIPT_HEAD}, "unused": {deep}}}"#);
    let message = receipt_error(&body);
    assert!(message.contains("MODEL_JSON_TOO_DEEP"), "{message}");
}

// Origin: omega_engine/crates_rs/tests/omega_woland/evidence_parser_parity.rs
// Claim: urn:omega:crates_rs:tests:evidence-parser-parity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[test]
fn model_json_refuses_serde_number_object_aliases() {
    use omega_woland::model_json::{decode, GATE_PAYLOAD, MODEL_TEXT};
    for profile in [MODEL_TEXT, GATE_PAYLOAD] {
        for raw in [
            r#"{"$serde_json::private::Number":"1"}"#,
            r#"{"\u0024serde_json::private::Number":"9007199254740991"}"#,
            r#"{"nested":{"$serde_json::private::Number":"1e400"}}"#,
        ] {
            assert_eq!(
                decode(raw.as_bytes(), profile).unwrap_err().code,
                "MODEL_JSON_RESERVED_KEY"
            );
        }
        let text = br#"{"text":"$serde_json::private::Number"}"#;
        assert!(decode(text, profile).unwrap().is_object());
    }
}
