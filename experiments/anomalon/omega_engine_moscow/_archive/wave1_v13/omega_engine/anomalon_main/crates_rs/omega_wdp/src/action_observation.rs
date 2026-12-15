//! Versioned action-set observation owner. Exact bounded integer-cost slice.
//! A certificate checks complete Bellman rows, not pairwise approximations.
//! AuthorityEffect: None. Verification never invokes the producer.
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

fn unique_map<'de, D, V>(deserializer: D) -> Result<BTreeMap<String, V>, D::Error>
where
    D: serde::Deserializer<'de>,
    V: Deserialize<'de>,
{
    struct Unique<V>(std::marker::PhantomData<V>);
    impl<'de, V: Deserialize<'de>> serde::de::Visitor<'de> for Unique<V> {
        type Value = BTreeMap<String, V>;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("an object with unique keys")
        }
        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> Result<Self::Value, A::Error> {
            let mut result = BTreeMap::new();
            while let Some((key, value)) = map.next_entry::<String, V>()? {
                if result.insert(key, value).is_some() {
                    return Err(serde::de::Error::custom("duplicate map key"));
                }
            }
            Ok(result)
        }
    }
    deserializer.deserialize_map(Unique(std::marker::PhantomData))
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instrument {
    pub cost: u64,
    #[serde(deserialize_with = "unique_map")]
    pub outcomes: BTreeMap<String, String>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub schema: String,
    pub states: Vec<String>,
    #[serde(deserialize_with = "unique_map")]
    pub permitted_actions: BTreeMap<String, Vec<String>>,
    #[serde(deserialize_with = "unique_map")]
    pub instruments: BTreeMap<String, Instrument>,
    pub observation_budget: u64,
    pub compute_limit: u64,
    #[serde(deserialize_with = "unique_map")]
    pub context: BTreeMap<String, String>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Row {
    pub value: Option<u64>,
    pub test: Option<String>,
    pub action: Option<String>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub schema: String,
    pub request_sha256: String,
    pub status: String,
    pub rows: Vec<Row>,
    pub authority_effect: String,
}
pub fn digest<T: Serialize>(x: &T) -> String {
    let value = serde_json::to_value(x).expect("serializable contract");
    format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(&value).expect("JSON"))
    )
}
fn validate(r: &Request) -> Result<(), String> {
    if r.schema != "institution-witness-decision/v2" {
        return Err("unsupported_schema".into());
    }
    let n = r.states.len();
    if n == 0 {
        return Err("inconsistent_evidence_or_model".into());
    }
    if n > 12 || r.instruments.len() > 10 || r.context.is_empty() {
        return Err("unsupported_input".into());
    }
    let labels: BTreeSet<_> = r.states.iter().cloned().collect();
    if labels.len() != n
        || labels.iter().any(|s| s.is_empty())
        || r.permitted_actions.keys().cloned().collect::<BTreeSet<_>>() != labels
    {
        return Err("invalid_states".into());
    }
    for actions in r.permitted_actions.values() {
        if actions.len() > 100
            || actions.iter().any(|x| x.is_empty())
            || actions.iter().collect::<BTreeSet<_>>().len() != actions.len()
        {
            return Err("invalid_actions".into());
        }
    }
    for (name, t) in &r.instruments {
        if name.is_empty()
            || t.cost == 0
            || t.cost > 1_000_000_000
            || t.outcomes.keys().cloned().collect::<BTreeSet<_>>() != labels
        {
            return Err("invalid_instrument".into());
        }
    }
    // Declared subset/instrument admission units, not an upper bound on CPU work.
    // Set intersections, string comparison and serialization add work; the host also times out.
    let work = (1u64 << n) * (r.instruments.len().max(1) as u64);
    if r.compute_limit > 1_000_000 || work > r.compute_limit {
        return Err("compute_exhausted".into());
    }
    Ok(())
}
fn action(r: &Request, mask: usize) -> Option<String> {
    let first = (0..r.states.len()).find(|i| mask & (1 << i) != 0)?;
    let mut candidates = r.permitted_actions[&r.states[first]].clone();
    candidates.sort();
    candidates.into_iter().find(|a| {
        (0..r.states.len())
            .filter(|i| mask & (1 << i) != 0)
            .all(|i| r.permitted_actions[&r.states[i]].contains(a))
    })
}
fn branches(r: &Request, mask: usize, t: &Instrument) -> Vec<usize> {
    let mut groups = BTreeMap::new();
    for (i, s) in r.states.iter().enumerate() {
        if mask & (1 << i) != 0 {
            *groups.entry(&t.outcomes[s]).or_insert(0) |= 1 << i;
        }
    }
    groups.into_values().collect()
}
fn status(value: Option<u64>, budget: u64) -> String {
    match value {
        None => "impossible_witness_family",
        Some(v) if v > budget => "unresolved_budget",
        Some(_) => "certified_actionable",
    }
    .into()
}
pub fn solve(r: &Request) -> Result<Certificate, String> {
    validate(r)?;
    let mut rows = vec![Row {
        value: None,
        test: None,
        action: None,
    }];
    for mask in 1..1usize << r.states.len() {
        if let Some(a) = action(r, mask) {
            rows.push(Row {
                value: Some(0),
                test: None,
                action: Some(a),
            });
            continue;
        }
        let mut best: Option<(u64, String)> = None;
        for (name, t) in &r.instruments {
            let children = branches(r, mask, t);
            if children.len() < 2 {
                continue;
            }
            let values: Option<Vec<_>> = children.iter().map(|k| rows[*k].value).collect();
            if let Some(v) = values {
                let choice = (t.cost + v.into_iter().max().unwrap_or(0), name.clone());
                if best.as_ref().map_or(true, |b| choice < *b) {
                    best = Some(choice);
                }
            }
        }
        rows.push(match best {
            Some((v, t)) => Row {
                value: Some(v),
                test: Some(t),
                action: None,
            },
            None => Row {
                value: None,
                test: None,
                action: None,
            },
        });
    }
    Ok(Certificate {
        schema: r.schema.clone(),
        request_sha256: digest(r),
        status: status(rows.last().unwrap().value, r.observation_budget),
        rows,
        authority_effect: "None".into(),
    })
}
pub fn verify(r: &Request, c: &Certificate) -> Result<(), String> {
    validate(r)?;
    let reject = || Err("invalid_certificate".into());
    if c.schema != r.schema
        || c.request_sha256 != digest(r)
        || c.authority_effect != "None"
        || c.rows.len() != 1 << r.states.len()
    {
        return reject();
    }
    if c.rows[0]
        != (Row {
            value: None,
            test: None,
            action: None,
        })
    {
        return reject();
    }
    for mask in 1..c.rows.len() {
        let row = &c.rows[mask];
        // Independently check terminal intersection directly, not producer action().
        let members: Vec<_> = r
            .states
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, s)| s)
            .collect();
        let allowed: BTreeSet<_> = r.permitted_actions[members[0]]
            .iter()
            .filter(|a| members.iter().all(|s| r.permitted_actions[*s].contains(a)))
            .cloned()
            .collect();
        if !allowed.is_empty() {
            if row.value != Some(0) || row.test.is_some() || row.action.as_ref() != allowed.first()
            {
                return reject();
            }
            continue;
        }
        let mut choices = Vec::new();
        for (name, t) in &r.instruments {
            let outcomes: BTreeSet<_> = members.iter().map(|s| &t.outcomes[*s]).collect();
            if outcomes.len() < 2 {
                continue;
            }
            let mut costs = Vec::new();
            for o in outcomes {
                let child = r
                    .states
                    .iter()
                    .enumerate()
                    .filter(|(i, s)| mask & (1 << i) != 0 && &t.outcomes[*s] == o)
                    .fold(0, |m, (i, _)| m | (1 << i));
                if let Some(v) = c.rows[child].value {
                    costs.push(v);
                } else {
                    costs.clear();
                    break;
                }
            }
            if let Some(worst) = costs.into_iter().max() {
                choices.push((t.cost + worst, name.clone()));
            }
        }
        choices.sort();
        let expected = choices.first();
        if row.action.is_some()
            || row.value != expected.map(|x| x.0)
            || row.test.as_ref() != expected.map(|x| &x.1)
        {
            return reject();
        }
    }
    if c.status != status(c.rows.last().unwrap().value, r.observation_budget) {
        return reject();
    }
    Ok(())
}

/// No strictly refining observation step at the initial belief. Used only for LOSS.
pub fn initial_stalled(r: &Request) -> Result<bool, String> {
    validate(r)?;
    Ok(r.instruments
        .values()
        .all(|t| t.outcomes.values().collect::<BTreeSet<_>>().len() < 2))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn triple() -> Request {
        serde_json::from_value(serde_json::json!({"schema":"institution-witness-decision/v2","states":["a","b","c"],"permitted_actions":{"a":["x","y"],"b":["y","z"],"c":["x","z"]},"instruments":{"split":{"cost":1,"outcomes":{"a":"0","b":"1","c":"1"}}},"observation_budget":1,"compute_limit":100,"context":{"fixture":"triple"}})).unwrap()
    }
    #[test]
    fn triple_is_not_pairwise() {
        let r = triple();
        let c = solve(&r).unwrap();
        assert_eq!(c.rows[7].value, Some(1));
        assert!(verify(&r, &c).is_ok());
    }
    #[test]
    fn impossible_and_budget() {
        let mut r = triple();
        r.observation_budget = 0;
        assert_eq!(solve(&r).unwrap().status, "unresolved_budget");
        r.instruments.clear();
        let c = solve(&r).unwrap();
        assert_eq!(c.status, "impossible_witness_family");
        assert!(verify(&r, &c).is_ok());
    }
    #[test]
    fn zero_and_resource() {
        let mut r = triple();
        for a in r.permitted_actions.values_mut() {
            a.push("common".into());
        }
        r.instruments.clear();
        r.observation_budget = 0;
        let c = solve(&r).unwrap();
        assert_eq!(c.rows[7].value, Some(0));
        assert!(verify(&r, &c).is_ok());
        r.compute_limit = 0;
        assert_eq!(solve(&r).unwrap_err(), "compute_exhausted");
    }
    #[test]
    fn tampering() {
        let r = triple();
        let c = solve(&r).unwrap();
        for i in 1..8 {
            let mut bad = c.clone();
            bad.rows[i].value = Some(99);
            assert!(verify(&r, &bad).is_err());
        }
    }

    #[test]
    fn loss_need_not_be_stalled() {
        let mut r = triple();
        r.permitted_actions.get_mut("a").unwrap().clear();
        assert_eq!(solve(&r).unwrap().status, "impossible_witness_family");
        assert!(!initial_stalled(&r).unwrap());
        r.instruments.clear();
        assert!(initial_stalled(&r).unwrap());
    }

    #[test]
    fn rejects_duplicate_table_keys() {
        let text = serde_json::to_string(&triple()).unwrap();
        let duplicate = text.replace("\"context\":{", "\"context\":{\"fixture\":\"other\",");
        assert!(serde_json::from_str::<Request>(&duplicate).is_err());
    }
}
