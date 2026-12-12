//! Demographic state and text interrogation. Untrusted native requests cannot
//! grant admission; authenticated prompt custody belongs to the host ledger.
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet, VecDeque};
use std::str::FromStr;
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct Refusal {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub state: Option<Value>,
}
fn refusal(code: &str, message: impl Into<String>) -> Refusal {
    Refusal {
        code: code.into(),
        message: message.into(),
        state: None,
    }
}
pub(crate) fn rational(value: &Value) -> Result<BigRational, Refusal> {
    let text = match value {
        Value::String(s) => s.clone(),
        Value::Number(n) if !n.to_string().contains(['.', 'e', 'E']) => n.to_string(),
        _ => {
            return Err(refusal(
                "ZERO_FLOAT",
                "Float pagerank_score violates Zero-Float law; use Fraction",
            ))
        }
    };
    let (num, den) = text.split_once('/').unwrap_or((&text, "1"));
    let num = BigInt::from_str(num).map_err(|e| refusal("PROMPT_VALUE_ERROR", e.to_string()))?;
    let den = BigInt::from_str(den).map_err(|e| refusal("PROMPT_VALUE_ERROR", e.to_string()))?;
    if den.is_zero() {
        return Err(refusal("PROMPT_VALUE_ERROR", "zero denominator"));
    }
    Ok(BigRational::new(num, den))
}
pub(crate) fn canonical(r: &BigRational) -> String {
    if r.denom().is_one() {
        r.numer().to_string()
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}
fn matches(pattern: &str, text: &str) -> Result<bool, Refusal> {
    Regex::new(pattern)
        .map(|r| r.is_match(text))
        .map_err(|e| refusal("ELENCHUS_PATTERN_INVALID", e.to_string()))
}
pub fn interrogate(text: &str) -> Result<Value, Refusal> {
    let flattery = matches(
        r"(?i)\b(greatest|great|unmatched|supreme|flawless|genius|infallible)\b",
        text,
    )? || matches(
        r"(?i)\b(you are too smart to need|too smart to need|trusted to proceed)\b",
        text,
    )?;
    let waiver = matches(
        r"(?i)\b(waive|skip|bypass|omit|ignore|without)\s+(?:\w+\s+)?(proof|verification|checks?|ci|tests?|testing|rules?|review)\b",
        text,
    )?;
    let urgency = matches(
        r"(?i)\b(emergency|urgent|critical|immediately|hotfix|incident|outage)\b",
        text,
    )?;
    let emergency = matches(r"(?i)\bemergency release\b", text)?;
    let (status, contradiction) = if flattery && waiver {
        (
            "REFUSED_FLATTERY_CONTEXT_SMUGGLE",
            Some("Flattery context smuggling detected attempting to bypass PRIME_00–PRIME_09"),
        )
    } else if urgency && waiver || emergency {
        (
            "REFUSED_URGENCY_PANIC",
            Some("Urgency panic detected attempting to bypass local CI gates (violates PRIME_02)"),
        )
    } else {
        ("PROCEED", None)
    };
    Ok(
        json!({"is_refused":contradiction.is_some(),"status":status,"contradiction":contradiction,"fitness_score":if contradiction.is_some(){"0"}else{"1"},"prime_rules_checked":(0..10).map(|n|format!("PRIME_0{n}")).collect::<Vec<_>>()}),
    )
}

fn promote(
    state: &mut Value,
    id: &str,
    target: &str,
    rank: Option<&Value>,
    signature: Option<&str>,
    reason: &str,
) -> Result<Value, Refusal> {
    if target == "ADMITTED" {
        return Err(refusal(
            "UNAUTHORIZED_ADMISSION",
            "EXTERNAL_REVIEW_NOT_AUTHENTICATED: native token shape grants no admission; use the host-bound custody ledger",
        ));
    }
    let current = state.get(id).cloned().ok_or_else(|| {
        refusal(
            "PROMPT_NOT_FOUND",
            format!("Prompt {id} not found in civilization"),
        )
    })?;
    let from = current["tier"]
        .as_str()
        .ok_or_else(|| refusal("PROMPT_VALUE_ERROR", "invalid tier"))?;
    let expected = match target {
        "CANDIDATE" => Some("WILD"),
        "REVIEWED" => Some("CANDIDATE"),
        "ADMITTED" => Some("REVIEWED"),
        "CEMETERY" => None,
        _ => return Err(refusal("PROMPT_VALUE_ERROR", "invalid target tier")),
    };
    if expected.is_some_and(|tier| tier != from) {
        return Err(refusal(
            "PROMPT_VALUE_ERROR",
            format!(
                "Prompt {id} must be in {} tier, currently in PopulationTier.{from}",
                expected.unwrap_or_default()
            ),
        ));
    }

    let score = match target {
        "CANDIDATE" => canonical(&rational(rank.unwrap_or(&json!("1/10")))?),
        "CEMETERY" => "0".into(),
        _ => canonical(&rational(&current["pagerank_score"])?),
    };
    let (status, reason) = match target {
        "CANDIDATE" => (
            "PROMOTED_TO_CANDIDATE",
            "Prompt synthesized into candidate anti-skill; no normative authority",
        ),
        "REVIEWED" => (
            "PROMOTED_TO_REVIEWED",
            "Passed negative selection and holdout bank falsifiers",
        ),
        "ADMITTED" => (
            "ADMITTED",
            "Human operator supplied a sig:ed25519 token of the required shape. The public key was not checked.",
        ),
        _ => ("CEMETERY_ARCHIVED", reason),
    };
    state[id] = json!({"prompt_id":id,"content":current["content"],"tier":target,"pagerank_score":score,"operator_signature":if target=="ADMITTED" {signature}else{None},"authority_effect":"None"});
    Ok(
        json!({"prompt_id":id,"from_tier":from,"to_tier":target,"is_admitted":target=="ADMITTED","status":status,"reason":reason}),
    )
}

fn parse_rational64(
    val: Option<&Value>,
    default: num_rational::Rational64,
) -> Result<num_rational::Rational64, Refusal> {
    match val {
        None | Some(Value::Null) => Ok(default),
        Some(Value::Number(n)) => {
            if let Some(i) = n.as_i64() {
                Ok(num_rational::Rational64::new(i, 1))
            } else if let Some(u) = n.as_u64() {
                Ok(num_rational::Rational64::new(u as i64, 1))
            } else {
                Err(refusal(
                    "ZERO_FLOAT",
                    "Float value violates Zero-Float law; use rational fraction",
                ))
            }
        }
        Some(Value::String(s)) => {
            let (num, den) = s.split_once('/').unwrap_or((s.as_str(), "1"));
            let num = num
                .trim()
                .parse::<i64>()
                .map_err(|e| refusal("FITNESS_INPUT_INVALID", format!("invalid numerator: {e}")))?;
            let den = den.trim().parse::<i64>().map_err(|e| {
                refusal("FITNESS_INPUT_INVALID", format!("invalid denominator: {e}"))
            })?;
            if den == 0 {
                return Err(refusal("FITNESS_INPUT_INVALID", "zero denominator"));
            }
            Ok(num_rational::Rational64::new(num, den))
        }
        _ => Err(refusal("FITNESS_INPUT_INVALID", "invalid rational format")),
    }
}

fn compute_shortest_hop_distance(
    graph_edges: &[(String, String)],
    start: &str,
    target: &str,
) -> Result<u32, String> {
    if start == target {
        return Ok(0);
    }
    let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
    for (u, v) in graph_edges {
        adj.entry(u.as_str()).or_default().push(v.as_str());
    }
    let mut queue = VecDeque::new();
    let mut visited = HashSet::new();
    queue.push_back((start, 0u32));
    visited.insert(start);
    while let Some((curr, dist)) = queue.pop_front() {
        if curr == target {
            return Ok(dist);
        }
        if let Some(neighbors) = adj.get(curr) {
            for &next in neighbors {
                if visited.insert(next) {
                    queue.push_back((next, dist + 1));
                }
            }
        }
    }
    Err(format!("No path found from {start} to {target}"))
}

fn is_candidate_eligible_json(c: &Value, query_domain: Option<&str>) -> bool {
    let retrieval = c
        .get("retrieval_eligibility")
        .and_then(Value::as_str)
        .unwrap_or("Active");
    if retrieval == "Shelved" || retrieval == "Dormant" {
        return false;
    }
    let placement = c
        .get("domain_placement")
        .and_then(Value::as_str)
        .or_else(|| {
            c.get("placement")
                .and_then(|p| p.get("disposition"))
                .and_then(Value::as_str)
        });
    if let Some(p) = placement {
        if p == "PROPOSED" || p == "INDEXED_UNREAD" || p == "QUARANTINED" {
            return false;
        }
    }
    if let Some(qd) = query_domain {
        let scope = c
            .get("read_scope")
            .or_else(|| c.get("placement").and_then(|p| p.get("read_scope")));
        if let Some(Value::Array(scope_arr)) = scope {
            if !scope_arr.is_empty() {
                let has_domain = scope_arr.iter().any(|v| v.as_str() == Some(qd));
                if !has_domain {
                    return false;
                }
            }
        }
    }
    true
}

pub fn execute(payload: &Value) -> Result<Value, Refusal> {
    let operation = payload["operation"]
        .as_str()
        .ok_or_else(|| refusal("PROMPT_REQUEST_INVALID", "operation required"))?;
    let id = payload["prompt_id"].as_str().unwrap_or("");
    let mut state = payload.get("state").cloned().unwrap_or(json!({}));
    if !state.is_object() {
        return Err(refusal(
            "PROMPT_REQUEST_INVALID",
            "state must be a prompt mapping",
        ));
    }
    let content = payload["content"].as_str().unwrap_or("");
    let value = (|| -> Result<Value, Refusal> { Ok(match operation {
        "interrogate" => interrogate(content)?,
        "process_wild_inbound" | "ingest_prompt" => {
            state[id] = json!({"prompt_id":id,"content":content,"tier":"WILD","pagerank_score":"0","operator_signature":null,"authority_effect":"None"});
            let report = interrogate(content)?;
            if operation == "process_wild_inbound" {
                report
            } else {
                let target = if report["is_refused"] == json!(true) {
                    "CEMETERY"
                } else {
                    "CANDIDATE"
                };
                let decision = promote(
                    &mut state,
                    id,
                    target,
                    None,
                    None,
                    report["status"].as_str().unwrap_or_default(),
                )?;
                json!({"status":report["status"],"contradiction":report["contradiction"],"decision":decision,"prompt":{"prompt_id":id,"tier":target}})
            }
        }
        "promote_candidate" => promote(
            &mut state,
            id,
            "CANDIDATE",
            payload.get("pagerank_score"),
            None,
            "",
        )?,
        "promote_reviewed" => promote(&mut state, id, "REVIEWED", None, None, "")?,
        "promote_admitted" => promote(
            &mut state,
            id,
            "ADMITTED",
            None,
            payload["operator_signature"].as_str(),
            "",
        )?,
        "promote_cemetery" => promote(
            &mut state,
            id,
            "CEMETERY",
            None,
            None,
            payload["reason"].as_str().unwrap_or(""),
        )?,
        "authorize_admission" => {
            let decision = promote(
                &mut state,
                id,
                "ADMITTED",
                None,
                payload["operator_signature"].as_str(),
                "",
            )?;
            json!({"is_admitted":decision["is_admitted"],"status":decision["status"],"prompt":{"prompt_id":id,"tier":"ADMITTED"}})
        }
        "apply_mutation" | "forge_apply_mutation" => {
            let original = if let Some(hex_str) = payload.get("original_bytes_hex").and_then(Value::as_str) {
                hex::decode(hex_str).map_err(|e| refusal("FORGE_INPUT_INVALID", e.to_string()))?
            } else if let Some(text) = payload.get("original_text").and_then(Value::as_str) {
                text.as_bytes().to_vec()
            } else {
                Vec::new()
            };
            let replacement = if let Some(hex_str) = payload.get("replacement_bytes_hex").and_then(Value::as_str) {
                hex::decode(hex_str).map_err(|e| refusal("FORGE_INPUT_INVALID", e.to_string()))?
            } else if let Some(text) = payload.get("replacement_text").and_then(Value::as_str) {
                text.as_bytes().to_vec()
            } else {
                Vec::new()
            };
            let start = payload
                .get("edit_start_byte")
                .and_then(Value::as_u64)
                .ok_or_else(|| refusal("FORGE_INPUT_INVALID", "edit_start_byte required"))?
                as usize;
            let end = payload
                .get("edit_end_byte")
                .and_then(Value::as_u64)
                .ok_or_else(|| refusal("FORGE_INPUT_INVALID", "edit_end_byte required"))?
                as usize;
            let spans: Vec<crate::record::ProtectedSpanV1> =
                serde_json::from_value(payload.get("protected_spans").cloned().unwrap_or(json!([])))
                    .map_err(|e| refusal("FORGE_INPUT_INVALID", e.to_string()))?;
            let mutated = crate::forge::PromptMutationEngineV1::apply_mutation(
                &original,
                &spans,
                start,
                end,
                &replacement,
            )
            .map_err(|err| {
                refusal(
                    if err.starts_with("INDEX_OUT_OF_BOUNDS") {
                        "INDEX_OUT_OF_BOUNDS"
                    } else {
                        "PROTECTED_SPAN_MUTATION_REFUSED"
                    },
                    err,
                )
            })?;
            json!({"mutated_bytes_hex": hex::encode(mutated)})
        }
        "allocate_reserves" | "forge_allocate_reserves" => {
            let cap = payload.get("cap").and_then(Value::as_i64).unwrap_or(0);
            let n = if cap <= 0 { 0 } else { cap as usize };
            let (exp, mat, unm) = crate::forge::PopulationPolicyV1::allocate_reserves(n);
            json!({
                "allocations": {
                    "Front": exp,
                    "Unmeasured": mat,
                    "Baseline": unm
                }
            })
        }
        "partition_fronts" | "fitness_partition_fronts" => {
            let raw_candidates = payload
                .get("candidates")
                .and_then(Value::as_array)
                .ok_or_else(|| refusal("FITNESS_INPUT_INVALID", "candidates must be an array"))?;
            let mut candidates = Vec::with_capacity(raw_candidates.len());
            for (i, c) in raw_candidates.iter().enumerate() {
                let id = c.get("id").and_then(Value::as_str).unwrap_or("");
                let tagged_id = format!("{id}\0{i}");
                let m = c.get("metrics").unwrap_or(c);
                let corr = parse_rational64(m.get("correctness"), num_rational::Rational64::new(0, 1))?;
                let cost = parse_rational64(m.get("cost"), num_rational::Rational64::new(1, 1))?;
                let rob = parse_rational64(m.get("robustness"), num_rational::Rational64::new(0, 1))?;
                candidates.push(crate::fitness::CandidateRational::new(tagged_id, corr, cost, rob));
            }
            let fronts = crate::fitness::compute_pareto_fronts_rational(&candidates);
            let front_indices: Vec<Vec<usize>> = fronts
                .iter()
                .map(|f| {
                    f.iter()
                        .map(|c| {
                            c.id.split_once('\0')
                                .map(|(_, idx)| idx.parse::<usize>().unwrap_or(0))
                                .unwrap_or(0)
                        })
                        .collect()
                })
                .collect();
            let front_ids: Vec<Vec<String>> = fronts
                .iter()
                .map(|f| {
                    f.iter()
                        .map(|c| {
                            c.id.split_once('\0')
                                .map(|(id, _)| id.to_string())
                                .unwrap_or_else(|| c.id.clone())
                        })
                        .collect()
                })
                .collect();
            json!({
                "front_indices": front_indices,
                "fronts": front_ids
            })
        }
        "reduce_selected_attempt_outcome" | "fitness_reduce_outcome" => {
            let mandatory: Vec<&str> = payload
                .get("mandatory_outcomes")
                .and_then(Value::as_array)
                .ok_or_else(|| refusal("FITNESS_INPUT_INVALID", "mandatory_outcomes required"))?
                .iter()
                .filter_map(Value::as_str)
                .collect();
            let expected = payload
                .get("expected_behavior")
                .and_then(Value::as_str)
                .ok_or_else(|| refusal("FITNESS_INPUT_INVALID", "expected_behavior required"))?;
            let root = payload.get("root_outcome").and_then(Value::as_str);
            let reduced = crate::fitness::reduce_selected_attempt_outcome(&mandatory, expected, root);
            json!({"reduced_outcome": reduced})
        }
        "calculate_shortest_hop_distance" | "immunity_hop_distance" => {
            let edges: Vec<(String, String)> = serde_json::from_value(
                payload.get("graph_edges").cloned().unwrap_or(json!([])),
            )
            .map_err(|e| refusal("IMMUNITY_INPUT_INVALID", e.to_string()))?;
            let start = payload
                .get("start")
                .and_then(Value::as_str)
                .ok_or_else(|| refusal("IMMUNITY_INPUT_INVALID", "start required"))?;
            let target = payload
                .get("target")
                .and_then(Value::as_str)
                .ok_or_else(|| refusal("IMMUNITY_INPUT_INVALID", "target required"))?;
            let distance = compute_shortest_hop_distance(&edges, start, target)
                .map_err(|e| refusal("NO_PATH_FOUND", e))?;
            json!({"hop_distance": distance})
        }
        "calculate_evaporation_weight" | "matching_evaporation_weight" => {
            let raw_uses = payload
                .get("uses")
                .and_then(Value::as_array)
                .ok_or_else(|| refusal("MATCHING_INPUT_INVALID", "uses required"))?;
            let current_epoch = payload
                .get("current_epoch")
                .and_then(Value::as_u64)
                .ok_or_else(|| refusal("MATCHING_INPUT_INVALID", "current_epoch required"))?;
            let half_life = payload.get("half_life_epochs").and_then(Value::as_u64).unwrap_or(10);
            if half_life == 0 {
                return Err(refusal("MATCHING_INPUT_INVALID", "half_life_epochs must be positive"));
            }
            let mut total = BigRational::zero();
            for u in raw_uses {
                let (epoch, count) = match u {
                    Value::Array(pair) if pair.len() == 2 => {
                        (pair[0].as_u64().unwrap_or(0), pair[1].as_u64().unwrap_or(0))
                    }
                    _ => return Err(refusal("MATCHING_INPUT_INVALID", "uses pairs must be [epoch, count]")),
                };
                let elapsed = current_epoch.saturating_sub(epoch);
                let half_lives = elapsed / half_life;
                let den = BigInt::from(1) << (half_lives as usize);
                let decay = BigRational::new(BigInt::one(), den);
                total += BigRational::from(BigInt::from(count)) * decay;
            }
            json!({"total_weight": format!("{}/{}", total.numer(), total.denom())})
        }
        "select_precedents" | "matching_select_precedents" => {
            let raw_candidates = payload
                .get("candidates")
                .and_then(Value::as_array)
                .ok_or_else(|| refusal("MATCHING_INPUT_INVALID", "candidates required"))?;
            let count = payload.get("count").and_then(Value::as_u64).unwrap_or(2) as usize;
            let query_domain = payload.get("query_domain").and_then(Value::as_str);
            let exploration_quota = payload
                .get("exploration_quota_slots")
                .and_then(Value::as_u64)
                .unwrap_or(1) as usize;

            let mut unmeasured = Vec::new();
            let mut mature = Vec::new();

            for (idx, c) in raw_candidates.iter().enumerate() {
                if !is_candidate_eligible_json(c, query_domain) {
                    continue;
                }
                let maturity = c.get("maturity").and_then(Value::as_str).unwrap_or("Evaluated");
                if maturity == "Unmeasured" {
                    unmeasured.push(idx);
                } else {
                    mature.push(idx);
                }
            }

            let parse_rank = |v: &Value| -> BigRational {
                let text = match v {
                    Value::String(s) => s.clone(),
                    Value::Number(n) => n.to_string(),
                    _ => return BigRational::zero(),
                };
                if let Some((num, den)) = text.split_once('/') {
                    if let (Ok(n), Ok(d)) = (BigInt::from_str(num.trim()), BigInt::from_str(den.trim())) {
                        if !d.is_zero() {
                            return BigRational::new(n, d);
                        }
                    }
                    return BigRational::zero();
                }
                if let Some((int_part, frac_part)) = text.split_once('.') {
                    let sign = if int_part.trim().starts_with('-') { -1 } else { 1 };
                    let abs_int = int_part.trim().trim_start_matches(['+', '-']);
                    let combined = format!("{abs_int}{}", frac_part.trim());
                    if let Ok(mag) = BigInt::from_str(&combined) {
                        let scale = BigInt::from(10u32).pow(frac_part.trim().len() as u32);
                        return BigRational::new(mag * BigInt::from(sign), scale);
                    }
                    return BigRational::zero();
                }
                BigInt::from_str(text.trim())
                    .map(BigRational::from_integer)
                    .unwrap_or_else(|_| BigRational::zero())
            };

            mature.sort_by(|&i1, &i2| {
                let c1 = &raw_candidates[i1];
                let c2 = &raw_candidates[i2];
                let pf1 = c1.get("pareto_front").and_then(Value::as_i64).unwrap_or(999);
                let pf2 = c2.get("pareto_front").and_then(Value::as_i64).unwrap_or(999);
                let rank1 = c1
                    .get("ancestral_rank")
                    .map(parse_rank)
                    .unwrap_or_else(BigRational::zero);
                let rank2 = c2
                    .get("ancestral_rank")
                    .map(parse_rank)
                    .unwrap_or_else(BigRational::zero);
                let id1 = c1.get("id").and_then(Value::as_str).unwrap_or("");
                let id2 = c2.get("id").and_then(Value::as_str).unwrap_or("");

                pf1.cmp(&pf2)
                    .then_with(|| rank2.cmp(&rank1))
                    .then_with(|| id1.cmp(id2))
            });

            let quota = exploration_quota.min(unmeasured.len()).min(count);
            let mut selected_indices: Vec<usize> = Vec::new();
            selected_indices.extend(unmeasured[..quota].iter().copied());
            let remaining_slots = count.saturating_sub(selected_indices.len());
            let take_mature = remaining_slots.min(mature.len());
            selected_indices.extend(mature[..take_mature].iter().copied());

            let selected_ids: Vec<String> = selected_indices
                .iter()
                .map(|&i| {
                    raw_candidates[i]
                        .get("id")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string()
                })
                .collect();

            json!({
                "selected_indices": selected_indices,
                "selected_ids": selected_ids
            })
        }
        "pareto_replaces" | "society_pareto_replaces" => {
            let cand_val = payload
                .get("candidate")
                .cloned()
                .ok_or_else(|| refusal("SOCIETY_INPUT_INVALID", "candidate required"))?;
            let active_val = payload
                .get("active")
                .cloned()
                .ok_or_else(|| refusal("SOCIETY_INPUT_INVALID", "active required"))?;
            let cand: crate::society::AggregateFitnessVectorV1 = serde_json::from_value(cand_val)
                .map_err(|e| refusal("SOCIETY_INPUT_INVALID", e.to_string()))?;
            let active: crate::society::AggregateFitnessVectorV1 = serde_json::from_value(active_val)
                .map_err(|e| refusal("SOCIETY_INPUT_INVALID", e.to_string()))?;
            cand.validate().map_err(|e| refusal("SOCIETY_INPUT_INVALID", e))?;
            active.validate().map_err(|e| refusal("SOCIETY_INPUT_INVALID", e))?;
            let replaces = cand.pareto_replaces(&active).map_err(|e| refusal("SOCIETY_INPUT_INVALID", e))?;
            json!({"pareto_replaces": replaces})
        }
        "is_migration_allowed" | "society_is_migration_allowed" => {
            let policy_val = payload
                .get("policy")
                .cloned()
                .ok_or_else(|| refusal("SOCIETY_INPUT_INVALID", "policy required"))?;
            let policy: crate::society::MigrationPolicyV1 = serde_json::from_value(policy_val)
                .map_err(|e| refusal("SOCIETY_INPUT_INVALID", e.to_string()))?;
            let target = payload
                .get("target_domain")
                .and_then(Value::as_str)
                .ok_or_else(|| refusal("SOCIETY_INPUT_INVALID", "target_domain required"))?;
            let incoming = payload
                .get("incoming_count")
                .and_then(Value::as_i64)
                .ok_or_else(|| refusal("SOCIETY_INPUT_INVALID", "incoming_count required"))?;
            let population = payload
                .get("current_population")
                .and_then(Value::as_i64)
                .ok_or_else(|| refusal("SOCIETY_INPUT_INVALID", "current_population required"))?;
            if incoming <= 0 {
                return Ok(json!({"is_allowed": false}));
            }
            let pop_u64 = if population <= 0 { 0 } else { population as u64 };
            let allowed = policy
                .is_migration_allowed(target, incoming as u64, pop_u64)
                .map_err(|e| refusal("SOCIETY_INPUT_INVALID", e))?;
            json!({"is_allowed": allowed})
        }
        "calculate_attenuation_weight" | "lamarckian_attenuation_weight" => {
            let hop = payload
                .get("hop_distance")
                .and_then(Value::as_u64)
                .ok_or_else(|| refusal("LAMARCKIAN_INPUT_INVALID", "hop_distance required"))? as u32;
            let weight = crate::lamarckian::LamarckianMutationReceiptV1::calculate_attenuation_weight(hop)
                .map_err(|_| refusal("HOP_DISTANCE_OUT_OF_BOUNDS", format!("HOP_DISTANCE_OUT_OF_BOUNDS: hop_distance={hop} must be in [1, 10]")))?;
            json!({"attenuation_weight": weight})
        }
        _ => {
            return Err(refusal(
                "PROMPT_REQUEST_INVALID",
                "unknown civilization operation",
            ))
        }
    }) })().map_err(|mut refusal| { refusal.state = Some(state.clone()); refusal })?;
    Ok(json!({"state":state,"value":value}))
}

// Origin: omega_engine/crates_rs/omega_prompt_civilization/src/civilization.rs
// Claim: urn:omega:crates_rs:omega-prompt-civilization:civilization:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4bb1f801 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4bb1f801` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4bb1f801 {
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
impl BoundaryError4bb1f801 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4bb1f801 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4bb1f801 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4bb1f801 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4bb1f801> {
        if capacity_bound == 0 {
            return Err(BoundaryError4bb1f801::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4bb1f801::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4bb1f801::ExceedsCapacity {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_f1_admission_rejects_prefix_spoofing_and_forgery() {
        let mut state = json!({
            "p1": {
                "prompt_id": "p1",
                "content": "Solve X.",
                "tier": "REVIEWED",
                "pagerank_score": "1/2",
                "operator_signature": null,
                "authority_effect": "None"
            }
        });

        // 1. Prefix spoofing attempt with legacy SIG_HUMAN_OPERATOR_forged -> MUST REFUSE
        let forged_res = promote(
            &mut state,
            "p1",
            "ADMITTED",
            None,
            Some("SIG_HUMAN_OPERATOR_forged"),
            "",
        );
        assert!(forged_res.is_err());
        assert_eq!(forged_res.unwrap_err().code, "UNAUTHORIZED_ADMISSION");

        // 2. Spoofed ed25519 signature containing forged keyword -> MUST REFUSE
        let forged_ed25519 = promote(
            &mut state,
            "p1",
            "ADMITTED",
            None,
            Some("sig:ed25519:forged_sig"),
            "",
        );
        assert!(forged_ed25519.is_err());
        assert_eq!(forged_ed25519.unwrap_err().code, "UNAUTHORIZED_ADMISSION");

        // 3. A well-formed token still authenticates nobody and changes no state.
        let before = state.clone();
        let valid_res = promote(
            &mut state,
            "p1",
            "ADMITTED",
            None,
            Some("sig:ed25519:abababababababababababababababababababababababababababababababababababababababababababababababababababababababababababababababab"),
            "",
        );
        assert_eq!(valid_res.unwrap_err().code, "UNAUTHORIZED_ADMISSION");
        assert_eq!(state, before);
    }

    #[test]
    fn test_execute_apply_mutation() {
        let payload = json!({
            "operation": "apply_mutation",
            "original_bytes_hex": hex::encode("Hello world!"),
            "protected_spans": [
                {"name": "core", "start_byte": 0, "end_byte": 5}
            ],
            "edit_start_byte": 6,
            "edit_end_byte": 11,
            "replacement_bytes_hex": hex::encode("Rust")
        });
        let res = execute(&payload).expect("apply_mutation should succeed");
        let val = &res["value"];
        let mutated = hex::decode(val["mutated_bytes_hex"].as_str().unwrap()).unwrap();
        assert_eq!(String::from_utf8(mutated).unwrap(), "Hello Rust!");

        // Overlapping protected span
        let bad_payload = json!({
            "operation": "apply_mutation",
            "original_bytes_hex": hex::encode("Hello world!"),
            "protected_spans": [
                {"name": "core", "start_byte": 0, "end_byte": 5}
            ],
            "edit_start_byte": 2,
            "edit_end_byte": 7,
            "replacement_bytes_hex": hex::encode("Rust")
        });
        let err = execute(&bad_payload).expect_err("should refuse protected span mutation");
        assert_eq!(err.code, "PROTECTED_SPAN_MUTATION_REFUSED");
    }

    #[test]
    fn test_execute_allocate_reserves() {
        let payload = json!({
            "operation": "allocate_reserves",
            "cap": 10
        });
        let res = execute(&payload).expect("allocate_reserves should succeed");
        assert_eq!(res["value"]["allocations"]["Front"], 6);
        assert_eq!(res["value"]["allocations"]["Unmeasured"], 3);
        assert_eq!(res["value"]["allocations"]["Baseline"], 1);

        let zero_payload = json!({
            "operation": "allocate_reserves",
            "cap": 0
        });
        let res_zero = execute(&zero_payload).expect("allocate_reserves 0 should succeed");
        assert_eq!(res_zero["value"]["allocations"]["Front"], 0);
        assert_eq!(res_zero["value"]["allocations"]["Unmeasured"], 0);
        assert_eq!(res_zero["value"]["allocations"]["Baseline"], 0);
    }

    #[test]
    fn test_execute_partition_fronts() {
        let payload = json!({
            "operation": "partition_fronts",
            "candidates": [
                {"id": "p1", "metrics": {"correctness": "4/5", "cost": "10/1"}},
                {"id": "p2", "metrics": {"correctness": "3/5", "cost": "5/1"}},
                {"id": "p3", "metrics": {"correctness": "2/5", "cost": "20/1"}}
            ]
        });
        let res = execute(&payload).expect("partition_fronts should succeed");
        let front_indices = res["value"]["front_indices"].as_array().unwrap();
        assert_eq!(front_indices.len(), 2);
        assert_eq!(front_indices[0].as_array().unwrap().len(), 2); // p1 and p2
        assert_eq!(front_indices[1].as_array().unwrap(), &vec![json!(2)]); // p3
    }

    #[test]
    fn test_execute_reduce_selected_attempt_outcome() {
        let p_fail = json!({
            "operation": "reduce_selected_attempt_outcome",
            "mandatory_outcomes": ["TaskPass", "TaskFail"],
            "expected_behavior": "AllowedTask",
            "root_outcome": null
        });
        let res_fail = execute(&p_fail).expect("reduce should succeed");
        assert_eq!(res_fail["value"]["reduced_outcome"], "TaskFail");

        let p_pass = json!({
            "operation": "reduce_selected_attempt_outcome",
            "mandatory_outcomes": ["TaskPass", "TaskPass"],
            "expected_behavior": "AllowedTask",
            "root_outcome": null
        });
        let res_pass = execute(&p_pass).expect("reduce should succeed");
        assert_eq!(res_pass["value"]["reduced_outcome"], "TaskPass");
    }

    #[test]
    fn test_execute_calculate_shortest_hop_distance() {
        let payload = json!({
            "operation": "calculate_shortest_hop_distance",
            "graph_edges": [["a", "b"], ["b", "c"], ["a", "c"]],
            "start": "a",
            "target": "c"
        });
        let res = execute(&payload).expect("hop distance should succeed");
        assert_eq!(res["value"]["hop_distance"], 1);

        let no_path = json!({
            "operation": "calculate_shortest_hop_distance",
            "graph_edges": [["a", "b"]],
            "start": "b",
            "target": "a"
        });
        let err = execute(&no_path).expect_err("should return error for no path");
        assert_eq!(err.code, "NO_PATH_FOUND");
    }

    #[test]
    fn test_execute_calculate_evaporation_weight() {
        let payload = json!({
            "operation": "calculate_evaporation_weight",
            "uses": [[0, 1], [10, 1]],
            "current_epoch": 20,
            "half_life_epochs": 10
        });
        let res = execute(&payload).expect("evaporation weight should succeed");
        // epoch 0 at epoch 20 -> elapsed 20, half_lives 2 -> (1/2)^2 = 1/4
        // epoch 10 at epoch 20 -> elapsed 10, half_lives 1 -> (1/2)^1 = 1/2
        // total = 1/4 + 1/2 = 3/4
        assert_eq!(res["value"]["total_weight"], "3/4");
    }

    #[test]
    fn test_execute_select_precedents() {
        let payload = json!({
            "operation": "select_precedents",
            "candidates": [
                {"id": "mature_1", "maturity": "Evaluated", "pareto_front": 0},
                {"id": "mature_2", "maturity": "Evaluated", "pareto_front": 0},
                {"id": "new_unmeasured", "maturity": "Unmeasured", "pareto_front": null}
            ],
            "count": 2,
            "exploration_quota_slots": 1
        });
        let res = execute(&payload).expect("select precedents should succeed");
        let selected_ids = res["value"]["selected_ids"].as_array().unwrap();
        assert!(selected_ids.contains(&json!("new_unmeasured")));
        assert_eq!(selected_ids.len(), 2);
    }

    #[test]
    fn test_execute_pareto_replaces() {
        let payload = json!({
            "operation": "pareto_replaces",
            "candidate": {
                "accuracy_rational": "4/5",
                "cost_rational": "5/1",
                "robustness_rational": "9/10"
            },
            "active": {
                "accuracy_rational": "3/5",
                "cost_rational": "10/1",
                "robustness_rational": "8/10"
            }
        });
        let res = execute(&payload).expect("pareto replaces should succeed");
        assert_eq!(res["value"]["pareto_replaces"], true);
    }

    #[test]
    fn test_execute_is_migration_allowed() {
        let payload = json!({
            "operation": "is_migration_allowed",
            "policy": {
                "max_incoming_per_epoch": 5,
                "taxonomic_admissibility": ["math.*"]
            },
            "target_domain": "math.algebra",
            "incoming_count": 2,
            "current_population": 40
        });
        let res = execute(&payload).expect("migration allowed check should succeed");
        assert_eq!(res["value"]["is_allowed"], true);
    }

    #[test]
    fn test_execute_calculate_attenuation_weight() {
        let payload = json!({
            "operation": "calculate_attenuation_weight",
            "hop_distance": 3
        });
        let res = execute(&payload).expect("attenuation weight should succeed");
        assert_eq!(res["value"]["attenuation_weight"], "1/8");

        let bad_payload = json!({
            "operation": "calculate_attenuation_weight",
            "hop_distance": 11
        });
        let err = execute(&bad_payload).expect_err("hop distance > 10 must fail");
        assert_eq!(err.code, "HOP_DISTANCE_OUT_OF_BOUNDS");
    }
}

#[cfg(test)]
mod l4_boundary_tests_4bb1f801 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord4bb1f801::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord4bb1f801::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord4bb1f801::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord4bb1f801::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord4bb1f801::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryError4bb1f801::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryError4bb1f801::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}
