//! Stateless ranking over supplied numeric features.

use serde::Deserialize;
use std::{collections::BTreeSet, error::Error};

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Method {
    Fixed,
    Cheapest,
    Learned,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Candidate {
    id: String,
    features: [f64; 6],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    method: Method,
    weights: [f64; 6],
    candidates: Vec<Candidate>,
}

/// Decode and rank a request. Equal scores use ascending candidate identity.
pub fn rank_request(input: &str) -> Result<Vec<String>, Box<dyn Error>> {
    let request: Request = serde_json::from_str(input)?;
    if !(1..=5).contains(&request.candidates.len()) {
        return Err("candidate cap".into());
    }
    if request
        .weights
        .iter()
        .any(|weight| !(-100.0 < *weight && *weight < 100.0))
    {
        return Err("weight range".into());
    }
    let mut seen = BTreeSet::new();
    let mut scored = Vec::with_capacity(request.candidates.len());
    for candidate in request.candidates {
        if !(1..=128).contains(&candidate.id.chars().count()) || !seen.insert(candidate.id.clone())
        {
            return Err("candidate identity".into());
        }
        if candidate
            .features
            .iter()
            .any(|feature| !(0.0..=1.0).contains(feature))
        {
            return Err("public feature range".into());
        }
        let score = match request.method {
            Method::Fixed => 0.0,
            Method::Cheapest => candidate.features[1],
            Method::Learned => request
                .weights
                .iter()
                .zip(candidate.features)
                .map(|(w, x)| w * x)
                .sum(),
        };
        scored.push((score + 0.0, candidate.id));
    }
    scored.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    Ok(scored.into_iter().map(|(_, id)| id).collect())
}

/// Serve line-delimited requests without task or oracle state.
pub fn serve(
    input: impl std::io::BufRead,
    mut output: impl std::io::Write,
) -> Result<(), Box<dyn Error>> {
    writeln!(output, r#"{{"ready":true}}"#)?;
    output.flush()?;
    for line in input.lines() {
        let line = line?;
        let start = crate::process_clock::cpu_ns()?;
        let ranked = rank_request(&line);
        let elapsed = crate::process_clock::cpu_ns()?.saturating_sub(start);
        let reply = match ranked {
            Ok(order) => serde_json::json!({"order": order, "worker_cpu_ns": elapsed}),
            Err(error) => serde_json::json!({"error": error.to_string(), "worker_cpu_ns": elapsed}),
        };
        serde_json::to_writer(&mut output, &reply)?;
        writeln!(output)?;
        output.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::rank_request;

    const CANDIDATES: &str = r#"[{"id":"b","features":[0.2,0,0,0,0,0]},
        {"id":"a","features":[0.4,0.4,0,0,0,0]},
        {"id":"c","features":[0.2,0,0,0,0,0]}]"#;

    fn request(method: &str, weights: &str, candidates: &str) -> String {
        format!(r#"{{"method":"{method}","weights":{weights},"candidates":{candidates}}}"#)
    }

    #[test]
    fn methods_and_ties_match_the_python_worker() {
        let weights = "[-1,0,0,0,0,0]";
        for (method, expected) in [
            ("fixed", ["a", "b", "c"]),
            ("cheapest", ["b", "c", "a"]),
            ("learned", ["a", "b", "c"]),
        ] {
            assert_eq!(
                rank_request(&request(method, weights, CANDIDATES)).unwrap(),
                expected
            );
        }
    }

    #[test]
    fn refuses_ambiguous_or_out_of_contract_requests() {
        let weights = "[0,0,0,0,0,0]";
        for invalid in [
            r#"{"method":"fixed","method":"learned","weights":[0,0,0,0,0,0],"candidates":[]}"#
                .to_owned(),
            request("fixed", "[NaN,0,0,0,0,0]", CANDIDATES),
            request("fixed", "[100,0,0,0,0,0]", CANDIDATES),
            request("fixed", weights, r#"[{"id":"","features":[0,0,0,0,0,0]}]"#),
            request("fixed", weights, r#"[{"id":"a","features":[0,0,0,0,0,2]}]"#),
            request("fixed", weights, &CANDIDATES.replace(r#""c""#, r#""b""#)),
        ] {
            assert!(rank_request(&invalid).is_err(), "{invalid}");
        }
    }
}
