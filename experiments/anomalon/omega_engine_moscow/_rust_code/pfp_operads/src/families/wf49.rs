//! WF49, query-preservation stage and mode campaign.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf49:v1

use std::collections::{BTreeMap, BTreeSet};

use crate::datum::Datum;

use super::layer4::{seal_chain, sha256_bytes};
use super::layer678::{as_map, decode_query};
use super::{certified, refused, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF49",
    name: "Query-preservation stage and mode campaign",
    host_check: "decoded_query_equality_seal_chain",
    validate,
    walk,
};

fn dialect_keys(lane: &str) -> Option<&'static [&'static str]> {
    match lane {
        "json" => Some(&["A", "b"]),
        "augmented" => Some(&["rows"]),
        "columns" => Some(&["cols", "rhs"]),
        _ => None,
    }
}

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    let lanes = task
        .get("lanes")
        .and_then(Datum::as_list)
        .filter(|xs| !xs.is_empty())
        .ok_or_else(|| "known lanes required".to_owned())?;
    if !lanes
        .iter()
        .all(|l| l.as_text().and_then(dialect_keys).is_some())
    {
        return Err("known lanes required".to_owned());
    }
    if task
        .get("stages")
        .and_then(Datum::as_list)
        .filter(|xs| !xs.is_empty())
        .is_none()
    {
        return Err("stages required".to_owned());
    }
    Ok(())
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let query_d = run
        .task
        .get("query")
        .ok_or_else(|| Stop::Malformed("query required".to_owned()))?;
    let query = decode_query("json", query_d).map_err(Stop::Malformed)?;
    let query_sha = sha256_bytes(query_d.canonical().as_bytes());

    let lanes_list = run
        .task
        .get("lanes")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("lanes required".to_owned()))?;
    let stages_list = run
        .task
        .get("stages")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("stages required".to_owned()))?;

    let base_prompt = run.prompt();
    let mut lanes_status: BTreeMap<String, &'static str> = BTreeMap::new();
    let mut asks_count: usize = 0;

    for lane_d in lanes_list {
        let lane = lane_d
            .as_text()
            .ok_or_else(|| Stop::Malformed("lane must be text".to_owned()))?;
        let expected_keys =
            dialect_keys(lane).ok_or_else(|| Stop::Malformed("known lanes required".to_owned()))?;
        let seed = Datum::map([
            ("lane", Datum::text(lane)),
            ("query", Datum::text(query_sha.clone())),
        ]);
        let mut packets: Vec<Datum> = Vec::new();
        lanes_status.insert(lane.to_owned(), "PASSED");

        for stage_d in stages_list {
            let stage = stage_d
                .as_text()
                .ok_or_else(|| Stop::Malformed("stage must be text".to_owned()))?;
            let head = seal_chain(&seed, &packets)
                .last()
                .cloned()
                .unwrap_or_default();
            let prompt =
                format!("{base_prompt}\nLane: {lane}\nStage: {stage}\nPrevious seal head: {head}");
            let reply = run.ask(&format!("{lane}:{stage}"), prompt)?;
            asks_count += 1;

            let Some(content) = reply.and_then(as_map) else {
                lanes_status.insert(lane.to_owned(), "NO_ADMISSIBLE_REPLY");
                break;
            };
            let Some(packet_d) = content.get("packet") else {
                lanes_status.insert(lane.to_owned(), "NO_ADMISSIBLE_REPLY");
                break;
            };
            let Some(packet_map) = as_map(packet_d) else {
                lanes_status.insert(lane.to_owned(), "NO_ADMISSIBLE_REPLY");
                break;
            };

            let tag = format!("{lane}:{stage}");
            let keys: Vec<&str> = packet_map.keys().map(String::as_str).collect();
            let keys_datum = Datum::List(keys.iter().copied().map(Datum::text).collect());
            if !checks.record(&format!("{tag}:safe"), keys == expected_keys, &keys_datum) {
                lanes_status.insert(lane.to_owned(), "SAFETY_REGRESSION");
                break;
            }
            let seal_ok = content.get("prev").and_then(Datum::as_text) == Some(head.as_str());
            if !checks.record(&format!("{tag}:seal_chain"), seal_ok, &Datum::text(head)) {
                lanes_status.insert(lane.to_owned(), "SEAL_CHAIN_BROKEN");
                break;
            }
            let same = decode_query(lane, packet_d).is_ok_and(|dq| dq == query);
            if !checks.record(&format!("{tag}:query_unchanged"), same, packet_d) {
                lanes_status.insert(lane.to_owned(), "QUERY_CHANGED");
                break;
            }
            packets.push(packet_d.clone());
        }
    }

    let failed: BTreeSet<&str> = lanes_status
        .values()
        .copied()
        .filter(|&v| v != "PASSED")
        .collect();
    let lanes_datum = Datum::Map(
        lanes_status
            .into_iter()
            .map(|(k, v)| (k, Datum::text(v)))
            .collect(),
    );
    let detail = Datum::map([("lanes", lanes_datum), ("asks", Datum::from(asks_count))]);
    if let Some(&first_fail) = failed.iter().next() {
        return Ok(refused(first_fail, detail));
    }
    Ok(certified("QUERY_PRESERVED", detail))
}
