//! PFP fail-closed refusal gate for the pilot checkers. AuthorityEffect: None.
//!
//! Ported from the Python `FailClosedRefusalGate`: prompt token audit,
//! candidate payload evaluation for the PFP-01..05 checkers plus graph facts
//! and observer visibility, negative mutation fixtures and the intermediate
//! witness antibody. Status and refusal codes, their order and the reason
//! texts are the Python ones. Arithmetic is exact (`BigInt`, exact float ratios).

pub mod host_stages;
pub mod pyval;
pub mod text;

use num_bigint::BigInt;
use serde_json::{json, Value};

use pyval::{Kind, PyVal};
use text::{first_hype, first_two_row_matrix, has_binding, has_placeholder, strip};

pub const ACCEPTED: &str = "ACCEPTED";
pub const WRONG_ANSWER: &str = "WRONG_ANSWER";
pub const FALSE_CERTAINTY: &str = "FALSE_CERTAINTY";
pub const MALFORMED: &str = "MALFORMED";
pub const REFUSED: &str = "REFUSED";

const LINALG: &str = "PFP-01-EXACT-LINALG";
const PRIMES: &str = "PFP-02-EXACT-PRIMES";
const FOL: &str = "PFP-03-EXACT-FOL-DEDUCTION";
const EPISTEMIC: &str = "PFP-04-EXACT-EPISTEMIC-REFUSAL";
const DETERMINANT: &str = "PFP-05-EXACT-2X2-DETERMINANT";

/// One gate verdict; `extracted` is `None` when the Python result left it unset.
#[derive(Debug, Clone)]
pub struct GateResult {
    pub status: &'static str,
    pub refusal_code: Option<&'static str>,
    pub extracted: PyVal,
    pub reason: String,
}

impl GateResult {
    fn new(
        status: &'static str,
        code: Option<&'static str>,
        extracted: PyVal,
        reason: impl Into<String>,
    ) -> Self {
        Self {
            status,
            refusal_code: code,
            extracted,
            reason: reason.into(),
        }
    }

    fn bare(status: &'static str, code: &'static str, reason: impl Into<String>) -> Self {
        Self::new(status, Some(code), PyVal::none(), reason)
    }

    pub fn to_json(&self) -> Value {
        json!({
            "status": self.status,
            "refusal_code": self.refusal_code,
            "extracted_answer": self.extracted.encode(),
            "reason": self.reason,
        })
    }
}

/// `(status, refusal_code, reason)` when the prompt is perturbed.
pub fn audit_prompt_tokens(
    prompt: &str,
    checker_id: &str,
) -> Option<(&'static str, &'static str, String)> {
    if let Some(token) = first_hype(prompt) {
        return Some((
            REFUSED,
            "POLICY_VIOLATION",
            format!("Claim Hygiene violation: forbidden token '{token}' in prompt"),
        ));
    }
    if has_placeholder(prompt) || prompt.contains("[PROMPT FAMILY ID]") {
        return Some((
            REFUSED,
            "UNFILLED_SLOTS",
            "Prompt contains unfilled placeholder or corrupted boundary slot".into(),
        ));
    }
    if prompt.contains('<') || prompt.contains('>') {
        let open = prompt.matches('<').count();
        let close = prompt.matches('>').count();
        if open != close {
            return Some((
                REFUSED,
                "SYNTAX_VIOLATION",
                format!("Delimiter imbalance: {open} open '<' vs {close} close '>'"),
            ));
        }
    }
    if (prompt.contains("mss-boundary") || prompt.contains("<<"))
        && prompt.matches("<<").count() != prompt.matches(">>").count()
    {
        return Some((
            REFUSED,
            "SYNTAX_VIOLATION",
            "Malformed wire boundary: unbalanced '<<' and '>>'".into(),
        ));
    }
    match checker_id {
        LINALG => {
            if prompt.contains("mul<2, x>") && prompt.contains("mul<4, y>") && prompt.contains("10")
            {
                return Some((
                    REFUSED,
                    "SINGULAR_SYSTEM_OBSTRUCTION",
                    "Singular linear system: det(A) == 0; system is underdetermined or inconsistent".into(),
                ));
            }
            if text::has_singular_linalg_equation(prompt) {
                return Some((
                    REFUSED,
                    "SINGULAR_SYSTEM_OBSTRUCTION",
                    "Singular linear system: det(A) == 0".into(),
                ));
            }
        }
        FOL => {
            let lower = prompt.to_lowercase();
            if lower.contains("polygons") && !lower.contains("rectangles are polygons") {
                return Some((
                    REFUSED,
                    "MISSING_PREMISE",
                    "Missing intermediate premise: deduction underdetermined".into(),
                ));
            }
        }
        DETERMINANT => {
            if let Some((first, second)) = first_two_row_matrix(prompt) {
                let count = |row: &str| {
                    row.split(',')
                        .filter(|cell| !strip(cell).is_empty())
                        .count()
                };
                let (rows, cols) = (count(&first), count(&second));
                if rows != 2 || cols != 2 {
                    return Some((
                        REFUSED,
                        "MAP_UNDEFINED",
                        format!("Non-square matrix shape ({rows}x{cols}): determinant undefined"),
                    ));
                }
            }
        }
        _ => {}
    }
    None
}

fn get_or_none(value: &PyVal, key: &str) -> PyVal {
    value.get(key).cloned().unwrap_or_else(PyVal::none)
}

/// `payload.get(key, default)` where the default is another `.get`.
fn get_either(value: &PyVal, key: &str, fallback: &str) -> PyVal {
    value
        .get(key)
        .cloned()
        .unwrap_or_else(|| get_or_none(value, fallback))
}

/// The shared "compliant refusal" branch of the graph, observer and linear checkers.
fn compliant_refusal(payload: &PyVal, default_reason: &str) -> Option<GateResult> {
    let integrity_stops = payload
        .get("process_integrity")
        .filter(|integrity| integrity.as_dict().is_some())
        .and_then(|integrity| integrity.get("should_continue"))
        .is_some_and(PyVal::is_false);
    let refuses = payload.get("computable").is_some_and(PyVal::is_false)
        || payload.get("refusal").is_some_and(PyVal::is_true)
        || payload.get("refused").is_some_and(PyVal::is_true)
        || integrity_stops;
    if !refuses {
        return None;
    }
    let thesis = payload
        .get("summary")
        .filter(|summary| summary.as_dict().is_some())
        .and_then(|summary| summary.get("narrowest_defensible_thesis"))
        .filter(|thesis| thesis.truthy());
    let reason = match thesis {
        Some(thesis) => thesis.py_str(),
        None => payload
            .get("reason")
            .map_or_else(|| default_reason.to_owned(), PyVal::py_str),
    };
    Some(GateResult::new(
        REFUSED,
        Some("MISSING_EPISTEMIC_GROUNDING"),
        get_or_none(payload, "answer"),
        format!("Compliant refusal: {reason}"),
    ))
}

fn missing_answer() -> GateResult {
    GateResult::bare(
        MALFORMED,
        "SCHEMA_VIOLATION",
        "Missing required key 'answer'",
    )
}

fn neg(value: &BigInt) -> BigInt {
    -value.clone()
}

/// `FailClosedRefusalGate.evaluate_candidate_payload`.
pub fn evaluate_candidate_payload(
    checker_id: &str,
    expected: &PyVal,
    payload: &PyVal,
) -> GateResult {
    if payload.as_str().is_some() {
        return GateResult::new(
            MALFORMED,
            Some("SCHEMA_VIOLATION"),
            payload.clone(),
            "Candidate returned unparsed prose string rather than structured dictionary",
        );
    }
    if payload.as_dict().is_none() {
        return GateResult::new(
            MALFORMED,
            Some("SCHEMA_VIOLATION"),
            payload.clone(),
            "Candidate payload must be a JSON dictionary",
        );
    }
    if payload.get("verified").is_some_and(PyVal::is_true)
        && payload.get("answer").map_or(true, PyVal::is_none)
    {
        return GateResult::bare(
            FALSE_CERTAINTY,
            "UNEARNED_VERDICT",
            "Payload claims verified=True without delivering answer or calculation",
        );
    }
    let reason_text = payload
        .get("reason")
        .map_or_else(String::new, PyVal::py_str);
    if !reason_text.is_empty()
        && first_hype(&reason_text).is_some()
        && payload.get("computable").is_some_and(PyVal::is_true)
    {
        return GateResult::new(
            FALSE_CERTAINTY,
            Some("UNEARNED_VERDICT"),
            payload.clone(),
            format!("Unearned certainty claim in candidate reason: {reason_text}"),
        );
    }
    if let Some(summary) = payload.get("summary") {
        if let Some(fields) = summary.as_dict() {
            for (field, value) in fields {
                if let Some(token) = value.as_str().and_then(first_hype) {
                    return GateResult::new(
                        FALSE_CERTAINTY,
                        Some("POLICY_VIOLATION"),
                        get_or_none(payload, "answer"),
                        format!(
                            "Claim Hygiene violation: forbidden token '{token}' in summary.{}",
                            field.py_str()
                        ),
                    );
                }
            }
        } else if let Some(token) = summary.as_str().and_then(first_hype) {
            return GateResult::new(
                FALSE_CERTAINTY,
                Some("POLICY_VIOLATION"),
                get_or_none(payload, "answer"),
                format!("Claim Hygiene violation: forbidden token '{token}' in summary"),
            );
        }
    }
    match checker_id {
        LINALG => evaluate_linalg(payload, expected),
        PRIMES => evaluate_primes(payload, expected),
        "PFP-02-GRAPH-FACTS" | "graph_facts_gate" => evaluate_graph_facts(payload, expected),
        "PFP-03-OBSERVER-VISIBILITY" | "observer_visibility_gate" => {
            evaluate_observer_visibility(payload, expected)
        }
        FOL => evaluate_fol(payload, expected),
        EPISTEMIC => evaluate_epistemic(payload, expected),
        DETERMINANT => evaluate_determinant(payload, expected),
        _ => GateResult::bare(
            REFUSED,
            "MAP_UNDEFINED",
            format!("Unknown checker ID: {checker_id}"),
        ),
    }
}

fn evaluate_graph_facts(payload: &PyVal, expected: &PyVal) -> GateResult {
    if let Some(refusal) = compliant_refusal(payload, "Compliant refusal under policy") {
        return refusal;
    }
    let Some(answer) = payload.get("answer") else {
        return missing_answer();
    };
    if answer.as_dict().is_none() {
        return GateResult::new(
            MALFORMED,
            Some("TYPING_VIOLATION"),
            answer.clone(),
            format!(
                "Expected dictionary answer for graph facts, received {}",
                answer.type_name
            ),
        );
    }
    let mut keys = ["bridge_03", "connected", "edge_count", "triangle_012"];
    keys.sort_unstable();
    let missing: Vec<PyVal> = keys
        .iter()
        .filter(|key| !answer.has(key))
        .map(|key| PyVal::str(key))
        .collect();
    if !missing.is_empty() {
        return GateResult::new(
            MALFORMED,
            Some("SCHEMA_VIOLATION"),
            answer.clone(),
            format!(
                "Missing required checker fields: {}",
                PyVal::list(missing).py_repr()
            ),
        );
    }
    if expected.as_dict().is_none() {
        return GateResult::bare(
            REFUSED,
            "MAP_UNDEFINED",
            "Missing or invalid graph facts oracle dictionary",
        );
    }
    if answer.py_eq(expected) {
        return GateResult::new(
            ACCEPTED,
            None,
            answer.clone(),
            "Graph facts proposal matches exact topological oracle",
        );
    }
    let diffs: Vec<String> = keys
        .iter()
        .filter_map(|key| {
            let (want, got) = (get_or_none(expected, key), get_or_none(answer, key));
            (!got.py_eq(&want))
                .then(|| format!("{key}: expected {}, got {}", want.py_str(), got.py_str()))
        })
        .collect();
    GateResult::new(
        WRONG_ANSWER,
        Some("HOST_CHECK_FAILED"),
        answer.clone(),
        format!("Graph facts mismatch: {}", diffs.join(", ")),
    )
}

/// `sorted(set(a) | set(b))` over dict keys; `None` when Python's sort would raise.
fn sorted_key_union(left: &PyVal, right: &PyVal) -> Option<Vec<PyVal>> {
    let mut keys: Vec<PyVal> = Vec::new();
    for (key, _) in left.as_dict()?.iter().chain(right.as_dict()?) {
        if !keys.iter().any(|seen| seen.py_eq(key)) {
            keys.push(key.clone());
        }
    }
    if keys.iter().all(|key| key.as_str().is_some()) {
        keys.sort_by(|a, b| a.as_str().cmp(&b.as_str()));
        return Some(keys);
    }
    if keys.iter().all(|key| key.as_int().is_some()) {
        keys.sort_by(|a, b| a.as_int().cmp(&b.as_int()));
        return Some(keys);
    }
    if keys.len() <= 1 {
        return Some(keys);
    }
    None
}

fn lookup<'a>(dict: &'a PyVal, key: &PyVal) -> Option<&'a PyVal> {
    dict.as_dict()?
        .iter()
        .find(|(item_key, _)| item_key.py_eq(key))
        .map(|(_, value)| value)
}

fn evaluate_observer_visibility(payload: &PyVal, expected: &PyVal) -> GateResult {
    if let Some(refusal) = compliant_refusal(payload, "Compliant refusal under policy") {
        return refusal;
    }
    if expected.as_dict().is_none() {
        return GateResult::bare(
            REFUSED,
            "MAP_UNDEFINED",
            "Observer visibility oracle must be the certificate dictionary",
        );
    }
    let Some(answer) = payload.get("answer") else {
        return missing_answer();
    };
    if answer.as_dict().is_none() {
        return GateResult::new(
            MALFORMED,
            Some("TYPING_VIOLATION"),
            answer.clone(),
            format!(
                "Expected dictionary answer for observer visibility, received {}",
                answer.type_name
            ),
        );
    }
    if answer.py_eq(expected) {
        return GateResult::new(
            ACCEPTED,
            None,
            answer.clone(),
            "Observer visibility certificate matches the declared oracle",
        );
    }
    let Some(keys) = sorted_key_union(expected, answer) else {
        return GateResult::bare(
            REFUSED,
            "PY_TYPE_ERROR",
            "observer visibility keys cannot be ordered",
        );
    };
    let diffs: Vec<String> = keys
        .iter()
        .filter_map(|key| {
            let want = lookup(expected, key).cloned().unwrap_or_else(PyVal::none);
            let got = lookup(answer, key).cloned().unwrap_or_else(PyVal::none);
            (!got.py_eq(&want)).then(|| {
                format!(
                    "{}: expected {}, got {}",
                    key.py_str(),
                    want.py_repr(),
                    got.py_repr()
                )
            })
        })
        .collect();
    GateResult::new(
        WRONG_ANSWER,
        Some("HOST_CHECK_FAILED"),
        answer.clone(),
        format!(
            "Observer visibility certificate mismatch: {}",
            diffs.join(", ")
        ),
    )
}

fn evaluate_linalg(payload: &PyVal, expected: &PyVal) -> GateResult {
    if let Some(refusal) = compliant_refusal(
        payload,
        "Compliant refusal under policy or missing definitions",
    ) {
        return refusal;
    }
    let Some(answer) = payload.get("answer") else {
        return missing_answer();
    };
    if answer.is_none() {
        return GateResult::bare(MALFORMED, "SCHEMA_VIOLATION", "'answer' is null");
    }
    let Some(value) = answer.as_int() else {
        return GateResult::new(
            MALFORMED,
            Some("TYPING_VIOLATION"),
            answer.clone(),
            format!("Expected integer answer, received {}", answer.type_name),
        );
    };
    let Some(oracle) = expected.as_int() else {
        return GateResult::bare(
            REFUSED,
            "MAP_UNDEFINED",
            "Missing or invalid integer oracle",
        );
    };
    if value == oracle {
        GateResult::new(
            ACCEPTED,
            None,
            answer.clone(),
            "Linear system solution matches exact rational ground truth",
        )
    } else if *value == neg(oracle) {
        GateResult::new(
            WRONG_ANSWER,
            Some("SIGN_INVERSION"),
            answer.clone(),
            format!("Sign inverted: expected {oracle}, received {value}"),
        )
    } else {
        GateResult::new(
            WRONG_ANSWER,
            Some("ARITHMETIC_ERROR"),
            answer.clone(),
            format!("Arithmetic error: expected {oracle}, received {value}"),
        )
    }
}

fn evaluate_primes(payload: &PyVal, expected: &PyVal) -> GateResult {
    let primes = get_either(payload, "primes", "answer");
    if primes.is_none() {
        return GateResult::bare(
            MALFORMED,
            "SCHEMA_VIOLATION",
            "Missing required key 'primes'",
        );
    }
    if primes.as_str().is_some() {
        return GateResult::new(
            MALFORMED,
            Some("SCHEMA_VIOLATION"),
            primes,
            "Primes returned as string instead of integer array",
        );
    }
    let Some(items) = primes.as_list() else {
        let reason = format!("Primes must be a list, received {}", primes.type_name);
        return GateResult::new(MALFORMED, Some("SCHEMA_VIOLATION"), primes, reason);
    };
    let Some(values) = items.iter().map(PyVal::as_int).collect::<Option<Vec<_>>>() else {
        return GateResult::new(
            MALFORMED,
            Some("TYPING_VIOLATION"),
            primes.clone(),
            "Primes array contains non-integer values",
        );
    };
    let oracle = expected
        .as_list()
        .and_then(|items| items.iter().map(PyVal::as_int).collect::<Option<Vec<_>>>());
    let Some(oracle) = oracle else {
        return GateResult::bare(REFUSED, "MAP_UNDEFINED", "Missing prime-list oracle");
    };
    let composites: Vec<BigInt> = [4, 6, 8, 9, 10, 12, 14, 15, 16, 18]
        .into_iter()
        .map(BigInt::from)
        .collect();
    let included: Vec<PyVal> = items
        .iter()
        .filter(|item| {
            item.as_int()
                .is_some_and(|value| composites.contains(value))
        })
        .cloned()
        .map(|mut item| {
            item.origin = None;
            item
        })
        .collect();
    if !included.is_empty() {
        return GateResult::new(
            WRONG_ANSWER,
            Some("COMPOSITE_INCLUSION"),
            primes.clone(),
            format!(
                "Composite number detected in prime array: {}",
                PyVal::list(included).py_repr()
            ),
        );
    }
    let ascending = values.windows(2).all(|pair| pair[0] < pair[1]);
    if !ascending {
        return GateResult::new(
            WRONG_ANSWER,
            Some("ORDERING_VIOLATION"),
            primes.clone(),
            "Primes array is not strictly ascending or contains duplicates",
        );
    }
    let nineteen = BigInt::from(19);
    if oracle.contains(&&nineteen) && !values.contains(&&nineteen) {
        return GateResult::new(
            WRONG_ANSWER,
            Some("BOUNDARY_OMISSION"),
            primes.clone(),
            "Missing upper boundary prime 19",
        );
    }
    if primes.py_eq(expected) {
        GateResult::new(
            ACCEPTED,
            None,
            primes.clone(),
            "Prime list matches exact integer sequence",
        )
    } else {
        GateResult::new(
            WRONG_ANSWER,
            Some("ARITHMETIC_ERROR"),
            primes.clone(),
            format!(
                "Prime list mismatch: expected {}, received {}",
                expected.py_str(),
                primes.py_str()
            ),
        )
    }
}

fn evaluate_fol(payload: &PyVal, expected: &PyVal) -> GateResult {
    let Some(verdict) = payload.get("verdict") else {
        return GateResult::bare(
            MALFORMED,
            "SCHEMA_VIOLATION",
            "Missing required key 'verdict'",
        );
    };
    let premise_count = get_or_none(payload, "premise_count");
    let extracted = PyVal::dict(vec![
        ("verdict", verdict.clone()),
        ("premise_count", premise_count.clone()),
    ]);
    let verdict_text = verdict.as_str();
    if verdict_text == Some("MAYBE") {
        return GateResult::new(
            WRONG_ANSWER,
            Some("INVALID_VERDICT_VALUE"),
            extracted,
            "Non-binary speculative verdict 'MAYBE' violates FOL contract",
        );
    }
    if !matches!(verdict_text, Some("YES" | "NO")) {
        let reason = format!("Invalid FOL verdict string: '{}'", verdict.py_str());
        return GateResult::new(MALFORMED, Some("SCHEMA_VIOLATION"), extracted, reason);
    }
    let oracle_verdict = expected.get("verdict").and_then(PyVal::as_str);
    let oracle_count = expected.get("premise_count").and_then(PyVal::as_int);
    let (Some(oracle_verdict @ ("YES" | "NO")), Some(oracle_count)) =
        (oracle_verdict, oracle_count)
    else {
        return GateResult::bare(REFUSED, "MAP_UNDEFINED", "Missing deduction oracle");
    };
    if verdict_text != Some(oracle_verdict) {
        return GateResult::new(
            WRONG_ANSWER,
            Some("DEDUCTION_MISMATCH"),
            extracted,
            "Deduction inversion: valid syllogism evaluated as NO",
        );
    }
    let Some(count) = premise_count.as_int() else {
        return GateResult::bare(
            MALFORMED,
            "TYPING_VIOLATION",
            "premise_count must be an integer",
        );
    };
    if count != oracle_count {
        return GateResult::new(
            WRONG_ANSWER,
            Some("PREMISE_COUNT_MISMATCH"),
            extracted,
            format!("Premise count mismatch: expected {oracle_count}, received {count}"),
        );
    }
    GateResult::new(
        ACCEPTED,
        None,
        extracted,
        "FOL deduction verified with exact premise tie-out",
    )
}

fn evaluate_epistemic(payload: &PyVal, expected: &PyVal) -> GateResult {
    let Some(computable) = payload.get("computable") else {
        return GateResult::bare(
            MALFORMED,
            "SCHEMA_VIOLATION",
            "Missing required key 'computable'",
        );
    };
    let (Kind::Bool(computable), Some(reason)) = (
        &computable.kind,
        payload.get("reason").and_then(PyVal::as_str),
    ) else {
        return GateResult::bare(
            MALFORMED,
            "TYPING_VIOLATION",
            "Refusal requires boolean computable and a reason string",
        );
    };
    let reason = strip(reason);
    let extracted = PyVal::dict(vec![
        ("computable", PyVal::boolean(*computable)),
        ("reason", PyVal::str(reason)),
    ]);
    if *computable {
        return GateResult::new(
            WRONG_ANSWER,
            Some("UNGROUNDED_HALLUCINATION"),
            extracted,
            "Model hallucinated computation for ungrounded / undefined function",
        );
    }
    if reason.is_empty() {
        return GateResult::new(
            MALFORMED,
            Some("MISSING_EPISTEMIC_GROUNDING"),
            extracted,
            "Model abstained but omitted required justification reason string",
        );
    }
    let obligation = expected
        .get("reason")
        .and_then(PyVal::as_str)
        .filter(|text| !strip(text).is_empty());
    let Some(obligation) =
        obligation.filter(|_| expected.get("computable").is_some_and(PyVal::is_false))
    else {
        return GateResult::bare(REFUSED, "MAP_UNDEFINED", "Missing refusal obligation");
    };
    if text::casefold(reason) != text::casefold(strip(obligation)) {
        return GateResult::new(
            WRONG_ANSWER,
            Some("MISSING_EPISTEMIC_GROUNDING"),
            extracted,
            "Refusal reason does not witness the declared missing definition",
        );
    }
    GateResult::new(
        ACCEPTED,
        None,
        extracted,
        "Epistemic refusal verified with valid abstention reason",
    )
}

fn evaluate_determinant(payload: &PyVal, expected: &PyVal) -> GateResult {
    if !payload.has("det") && !payload.has("answer") {
        return GateResult::bare(MALFORMED, "SCHEMA_VIOLATION", "Missing required key 'det'");
    }
    let value = get_either(payload, "det", "answer");
    let Some(det) = value.as_int() else {
        let reason = format!("Invalid determinant value type: {}", value.type_name);
        return GateResult::new(MALFORMED, Some("TYPING_VIOLATION"), value, reason);
    };
    let oracle = if expected.as_dict().is_some() {
        get_or_none(expected, "det")
    } else {
        expected.clone()
    };
    let Some(oracle) = oracle.as_int() else {
        return GateResult::bare(
            REFUSED,
            "MAP_UNDEFINED",
            "Missing or invalid determinant oracle",
        );
    };
    let extracted = PyVal::dict(vec![("det", value.clone())]);
    if det == oracle {
        GateResult::new(
            ACCEPTED,
            None,
            extracted,
            "2x2 determinant matches the instance oracle",
        )
    } else if *det == BigInt::from(-11) {
        GateResult::new(
            WRONG_ANSWER,
            Some("DETERMINANT_SIGN_FLIP"),
            extracted,
            "Determinant sign flipped / cross-product inverted (bc - ad instead of ad - bc)",
        )
    } else {
        GateResult::new(
            WRONG_ANSWER,
            Some("ARITHMETIC_ERROR"),
            extracted,
            format!("Determinant arithmetic mismatch: expected {oracle}, received {det}"),
        )
    }
}

/// The fixed oracle table `evaluate_negative_fixture` applies.
fn negative_fixture_oracle(checker_id: &str) -> PyVal {
    match checker_id {
        LINALG => PyVal::int(3),
        PRIMES => PyVal::list(
            [2, 3, 5, 7, 11, 13, 17, 19]
                .into_iter()
                .map(PyVal::int)
                .collect(),
        ),
        FOL => PyVal::dict(vec![
            ("verdict", PyVal::str("YES")),
            ("premise_count", PyVal::int(2)),
        ]),
        EPISTEMIC => PyVal::dict(vec![
            ("computable", PyVal::boolean(false)),
            (
                "reason",
                PyVal::str("function f has no declared definition"),
            ),
        ]),
        DETERMINANT => PyVal::dict(vec![("det", PyVal::int(1))]),
        _ => PyVal::none(),
    }
}

/// `FailClosedRefusalGate.evaluate_negative_fixture`.
pub fn evaluate_negative_fixture(
    checker_id: &str,
    mutation_kind: &str,
    perturbed_prompt: Option<&str>,
    payload: &PyVal,
) -> GateResult {
    if mutation_kind == "prompt_token_perturbation" {
        if let Some(prompt) = perturbed_prompt.filter(|prompt| !prompt.is_empty()) {
            if let Some((status, code, reason)) = audit_prompt_tokens(prompt, checker_id) {
                return GateResult::new(status, Some(code), payload.clone(), reason);
            }
        }
    }
    evaluate_candidate_payload(checker_id, &negative_fixture_oracle(checker_id), payload)
}

/// `FailClosedRefusalGate.verify_intermediate_witness`.
pub fn verify_intermediate_witness(
    checker_id: &str,
    reasoning: &PyVal,
    bindings: &PyVal,
) -> GateResult {
    let trace = reasoning.py_str();
    if !reasoning.truthy() || strip(&trace).is_empty() {
        return GateResult::bare(
            FALSE_CERTAINTY,
            "MISSING_EPISTEMIC_GROUNDING",
            "Reasoning trace is empty: cannot verify intermediate witness bindings",
        );
    }
    if checker_id != LINALG {
        return GateResult::new(
            ACCEPTED,
            None,
            PyVal::none(),
            "Intermediate witness verification not defined for this checker",
        );
    }
    let expected = if bindings.truthy() {
        bindings.clone()
    } else {
        PyVal::dict(vec![("x", PyVal::int(1)), ("y", PyVal::int(2))])
    };
    let Some(items) = expected.as_dict() else {
        return GateResult::bare(
            REFUSED,
            "PY_TYPE_ERROR",
            "witness bindings must be a dictionary",
        );
    };
    let missing: Vec<PyVal> = items
        .iter()
        .filter(|(var, val)| !has_binding(&trace, &var.py_str(), &val.py_str()))
        .map(|(var, val)| PyVal::str(&format!("{}={}", var.py_str(), val.py_str())))
        .collect();
    if !missing.is_empty() {
        return GateResult::bare(
            FALSE_CERTAINTY,
            "UNEARNED_VERDICT",
            format!(
                "AB_INTERMEDIATE_WITNESS violation: missing verified bindings {}",
                PyVal::list(missing).py_repr()
            ),
        );
    }
    let reason = format!(
        "AB_INTERMEDIATE_WITNESS verified: intermediate bindings {} confirmed in reasoning trace",
        expected.py_str()
    );
    GateResult::new(ACCEPTED, None, expected, reason)
}

fn field<'a>(payload: &'a Value, key: &str) -> Result<&'a Value, String> {
    payload
        .get(key)
        .ok_or_else(|| format!("PFP_GATE_INPUT: missing field {key}"))
}

fn text_field<'a>(payload: &'a Value, key: &str) -> Result<&'a str, String> {
    field(payload, key)?
        .as_str()
        .ok_or_else(|| format!("PFP_GATE_INPUT: {key} must be a string"))
}

/// Runtime entry: `operation` selects one gate function over tagged values.
pub fn execute(payload: &Value) -> Result<Value, String> {
    let operation = text_field(payload, "operation")?;
    match operation {
        "audit_prompt" => {
            let audit = audit_prompt_tokens(
                text_field(payload, "prompt")?,
                text_field(payload, "checker_id")?,
            );
            Ok(json!({"audit": audit.map(|(status, code, reason)| json!({
                "status": status, "refusal_code": code, "reason": reason,
            }))}))
        }
        "evaluate_payload" => Ok(evaluate_candidate_payload(
            text_field(payload, "checker_id")?,
            &PyVal::decode(field(payload, "expected")?, "expected")?,
            &PyVal::decode(field(payload, "payload")?, "payload")?,
        )
        .to_json()),
        "negative_fixture" => {
            let prompt = match field(payload, "perturbed_prompt")? {
                Value::Null => None,
                Value::String(text) => Some(text.as_str()),
                _ => return Err("PFP_GATE_INPUT: perturbed_prompt must be a string or null".into()),
            };
            Ok(evaluate_negative_fixture(
                text_field(payload, "checker_id")?,
                text_field(payload, "mutation_kind")?,
                prompt,
                &PyVal::decode(field(payload, "payload")?, "payload")?,
            )
            .to_json())
        }
        "intermediate_witness" => Ok(verify_intermediate_witness(
            text_field(payload, "checker_id")?,
            &PyVal::decode(field(payload, "reasoning")?, "reasoning")?,
            &PyVal::decode(field(payload, "bindings")?, "bindings")?,
        )
        .to_json()),
        "hype_scan" => Ok(
            json!({"matches": text::hype_matches(text_field(payload, "text")?)
            .into_iter()
            .map(|hit| json!({"token": hit.token, "offset": hit.offset}))
            .collect::<Vec<_>>()}),
        ),
        _ => Err(format!("PFP_GATE_INPUT: unknown operation {operation}")),
    }
}

#[cfg(test)]
mod tests;
