//! The repository's implementation of `tripartite::AuditDeps`: the four steps of the audit
//! that belong to other checks are delegated to their Rust ports, with no second copy here.
//!
//! * `validate_dag`: `checks_g03::validate::validate_dag_data` on the same root;
//! * `node_gated_execution`: `checks_g07::gated_execution::node_gated_execution`;
//! * `validated_evidence_class` and `execute_computational_checks`:
//!   `checks_g08::dag_evidence_class`, the latter with its cargo runner.
//!
//! Each crate carries its own JSON value type; values cross by their JSON text, so nothing
//! is reinterpreted on the way.

use crate::pyjson::{self, J};
use crate::tripartite::AuditDeps;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Mutex;

static CACHED_SERDE_NODES: Mutex<Option<(usize, Vec<serde_json::Value>)>> = Mutex::new(None);

/// The audit dependencies backed by the ports in checks_g03, checks_g07 and checks_g08.
pub struct RepoAuditDeps;

fn text(v: &J) -> String {
    pyjson::dumps(v, pyjson::COMPACT)
}

fn to_g03(v: &J) -> Result<checks_g03::pyjson::J, String> {
    checks_g03::pyjson::J::parse(&text(v))
}

fn to_g08(v: &J) -> Result<checks_g08::pyjson::J, String> {
    checks_g08::pyjson::J::parse(&text(v))
}

fn to_serde(v: &J) -> Result<serde_json::Value, String> {
    serde_json::from_str(&text(v)).map_err(|e| e.to_string())
}

fn from_serde(v: &serde_json::Value) -> Result<J, String> {
    pyjson::parse(&v.to_string())
}

fn from_g08(v: &checks_g08::pyjson::J) -> Result<J, String> {
    pyjson::parse(&v.dumps(None, false))
}

impl AuditDeps for RepoAuditDeps {
    fn validate_dag(&self, dag: &J, root: &Path) -> Result<(), String> {
        let src = checks_g03::source::Source::dir(root);
        checks_g03::validate::validate_dag_data(&to_g03(dag)?, &src, checks_g03::validate::Options::default()).map(|_| ())
    }

    fn node_gated_execution(&self, node: &J, nodes: &[J], root: &Path) -> Result<(String, Vec<J>), String> {
        let node = to_serde(node)?;
        let mut cache = CACHED_SERDE_NODES.lock().unwrap();
        if cache.as_ref().map_or(true, |(len, _)| *len != nodes.len()) {
            let converted = nodes.iter().map(to_serde).collect::<Result<Vec<_>, _>>()?;
            *cache = Some((nodes.len(), converted));
        }
        let serde_nodes = &cache.as_ref().unwrap().1;
        let (state, records) = checks_g07::gated_execution::node_gated_execution(&node, serde_nodes, root);
        Ok((state, records.iter().map(from_serde).collect::<Result<Vec<_>, _>>()?))
    }

    fn validated_evidence_class(&self, node: &J, root: &Path) -> Result<Option<String>, String> {
        checks_g08::dag_evidence_class::validated_evidence_class(&to_g08(node)?, root)
    }

    fn execute_computational_checks(&self, node: &J, root: &Path, cache: &mut BTreeMap<String, J>) -> Result<Vec<J>, String> {
        let mut c08 = BTreeMap::new();
        for (k, v) in cache.iter() {
            c08.insert(k.clone(), to_g08(v)?);
        }
        let runner = checks_g08::dag_evidence_class::cargo_runner;
        let records = checks_g08::dag_evidence_class::execute_computational_checks(&to_g08(node)?, root, Some(&mut c08), &runner);
        for (k, v) in c08.iter() {
            if !cache.contains_key(k) {
                cache.insert(k.clone(), from_g08(v)?);
            }
        }
        records?.iter().map(from_g08).collect()
    }
}
