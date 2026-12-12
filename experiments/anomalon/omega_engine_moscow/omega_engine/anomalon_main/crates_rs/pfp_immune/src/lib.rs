//! Exact immune decide owner shared by typed callers, JSON and the CLI.
//! AuthorityEffect: None.
use num_bigint::BigInt;
use num_rational::BigRational;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Pass { json: String },
    Fail { json: String },
}

impl Outcome {
    pub fn json(&self) -> &str {
        match self {
            Outcome::Pass { json } => json,
            Outcome::Fail { json } => json,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireRational {
    pub num: i64,
    pub den: i64,
}

// Subcommand: decide
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecideInput {
    pub signal1_matches: Vec<String>,
    pub danger_score: WireRational,
    pub threshold: WireRational,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecideOutput {
    pub status: String,
    pub disposition: String,
}

pub fn handle_decide(payload: &str) -> Result<Outcome, String> {
    let input: DecideInput =
        serde_json::from_str(payload).map_err(|e| format!("invalid decide input: {e}"))?;
    decide(input)
}

pub fn decide(input: DecideInput) -> Result<Outcome, String> {
    if input.danger_score.den == 0 || input.threshold.den == 0 {
        return Err("division by zero in rational denominator".to_string());
    }

    let danger_score = BigRational::new(
        BigInt::from(input.danger_score.num),
        BigInt::from(input.danger_score.den),
    );
    let threshold = BigRational::new(
        BigInt::from(input.threshold.num),
        BigInt::from(input.threshold.den),
    );

    let danger_present = danger_score > threshold;
    let match_present = !input.signal1_matches.is_empty();

    let (status, disposition) = match (match_present, danger_present) {
        (false, false) => (
            "PASS".to_string(),
            "no rule match and no host danger".to_string(),
        ),
        (true, false) => (
            "DIAGNOSTIC_OR_NORMALIZE".to_string(),
            "rule match without host danger: diagnostic only".to_string(),
        ),
        (false, true) => (
            "HOLD_OR_REPAIR".to_string(),
            format!(
                "host danger score {}/{} exceeds threshold {}/{}",
                input.danger_score.num,
                input.danger_score.den,
                input.threshold.num,
                input.threshold.den
            ),
        ),
        (true, true) => (
            "HOLD_OR_REPAIR".to_string(),
            format!(
                "two-signal activation: rule match and host danger score {}/{} exceeds threshold {}/{}",
                input.danger_score.num,
                input.danger_score.den,
                input.threshold.num,
                input.threshold.den
            ),
        ),
    };

    let is_pass = status == "PASS";
    let out = DecideOutput {
        status,
        disposition,
    };
    let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
    if is_pass {
        Ok(Outcome::Pass { json })
    } else {
        Ok(Outcome::Fail { json })
    }
}
