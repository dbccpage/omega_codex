//! --- yaml
//! title: governance_checker
//! file_name: main.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/governance_checker/main.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use anomalon_core::meta10_axioms::{CognitionMode, EmbodimentAnchor, LawRef, Signature, TypeRef};
use anomalon_core::meta9_rules::{validate_signature, Issue, Severity};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::PathBuf;

/// ---------- Parsing helpers ----------

fn parse_signature_value(v: serde_json::Value) -> serde_json::Result<Signature> {
    // Allow flexible order in JSON fields; rely on serde to enforce shape.
    serde_json::from_value(v)
}

fn load_registry_jsonl(path: &PathBuf) -> anyhow::Result<HashMap<String, Signature>> {
    let file = File::open(path)?;
    let reader = BufReader::new(file);
    let mut out = HashMap::new();

    for (lineno, line) in reader.lines().enumerate() {
        let line = line?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let v: serde_json::Value = serde_json::from_str(trimmed)
            .map_err(|e| anyhow::anyhow!("JSONL parse error at line {}: {}", lineno + 1, e))?;
        let sig = parse_signature_value(v)
            .map_err(|e| anyhow::anyhow!("Signature decode error at line {}: {}", lineno + 1, e))?;
        if out.insert(sig.id.clone(), sig).is_some() {
            return Err(anyhow::anyhow!("Duplicate signature id in registry"));
        }
    }
    Ok(out)
}

fn load_adjacency(path: &PathBuf) -> anyhow::Result<HashMap<String, Vec<String>>> {
    let mut s = String::new();
    File::open(path)?.read_to_string(&mut s)?;
    let raw: BTreeMap<String, Vec<String>> = serde_json::from_str(&s)?;
    Ok(raw.into_iter().map(|(k, v)| (k, v)).collect())
}

fn load_tier_to_mode(policy_path: Option<PathBuf>) -> anyhow::Result<HashMap<u32, CognitionMode>> {
    if let Some(p) = policy_path {
        let mut s = String::new();
        File::open(p)?.read_to_string(&mut s)?;
        let raw: BTreeMap<String, String> = serde_json::from_str(&s)?;
        let mut out = HashMap::new();
        for (k, v) in raw {
            let tier: u32 = k.parse()?;
            let mode = match v.as_str() {
                "EMBODIED" => CognitionMode::EMBODIED,
                "EMBEDDED" => CognitionMode::EMBEDDED,
                "ENACTED"  => CognitionMode::ENACTED,
                "EXTENDED" => CognitionMode::EXTENDED,
                other => {
                    // Unknown label => skip or treat as warning upstream
                    eprintln!("WARN: Unknown CognitionMode '{}'; skipping", other);
                    continue;
                }
            };
            out.insert(tier, mode);
        }
        Ok(out)
    } else {
        Ok(HashMap::new())
    }
}

/// ---------- Adjacency integrity ----------

fn check_adjacency(
    graph: &HashMap<String, Vec<String>>,
    known_ids: &HashSet<String>,
) -> Vec<Issue> {
    let mut issues = Vec::new();

    for (u, vs) in graph {
        if !known_ids.contains(u) {
            issues.push(Issue {
                code: "ADJ_UNKNOWN_NODE".into(),
                message: format!("Unknown node: {}", u),
                subject: u.clone(),
                severity: Severity::ERROR,
                details: None,
            });
        }
        for v in vs {
            if !known_ids.contains(v) {
                issues.push(Issue {
                    code: "ADJ_UNKNOWN_EDGE".into(),
                    message: format!("{} -> unknown {}", u, v),
                    subject: u.clone(),
                    severity: Severity::ERROR,
                    details: None,
                });
            }
            if u == v {
                issues.push(Issue {
                    code: "ADJ_SELF_LOOP".into(),
                    message: format!("Self-loop at {}", u),
                    subject: u.clone(),
                    severity: Severity::WARN,
                    details: None,
                });
            }
        }
    }
    issues
}

/// Example soft constraint: edges should not go from higher tier to lower tier.
fn check_tier_monotonicity(
    graph: &HashMap<String, Vec<String>>,
    registry: &HashMap<String, Signature>,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    for (u, vs) in graph {
        let t_u = registry.get(u).map(|s| s.tier);
        for v in vs {
            let t_v = registry.get(v).map(|s| s.tier);
            if let (Some(tu), Some(tv)) = (t_u, t_v) {
                if tu > tv {
                    issues.push(Issue {
                        code: "ADJ_TIER_REGRESSION".into(),
                        message: format!("Edge {}(tier {}) -> {}(tier {}) regresses tier", u, tu, v, tv),
                        subject: u.clone(),
                        severity: Severity::WARN,
                        details: Some(serde_json::json!({ "from": tu, "to": tv })),
                    });
                }
            }
        }
    }
    issues
}

/// ---------- Report ----------

#[derive(Debug, Serialize)]
struct ReportCounts {
    ERROR: usize,
    WARN: usize,
    INFO: usize,
    TOTAL: usize,
}

#[derive(Debug, Serialize)]
struct Report<'a> {
    counts: ReportCounts,
    issues: &'a [Issue],
    nodes: usize,
    edges: usize,
}

fn summarize(issues: &[Issue], nodes: usize, edges: usize) -> Report {
    let error = issues.iter().filter(|i| i.severity == Severity::ERROR).count();
    let warn  = issues.iter().filter(|i| i.severity == Severity::WARN).count();
    let info  = issues.iter().filter(|i| i.severity == Severity::INFO).count();
    let total = issues.len();
    Report {
        counts: ReportCounts { ERROR: error, WARN: warn, INFO: info, TOTAL: total },
        issues,
        nodes,
        edges,
    }
}

/// ---------- CLI ----------
/// Usage:
///   governance_checker --registry path/to/lambda_registry.jsonl \
///                       --adjacency path/to/lambda_adjacency_graph.json \
///                       [--embodiment-policy path/to/tier_to_mode.json] \
///                       [--out report.json]
fn main() -> anyhow::Result<()> {
    let mut args = env::args().skip(1);
    let mut registry_path: Option<PathBuf> = None;
    let mut adjacency_path: Option<PathBuf> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;

    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--registry" => registry_path = args.next().map(PathBuf::from),
            "--adjacency" => adjacency_path = args.next().map(PathBuf::from),
            "--embodiment-policy" => policy_path = args.next().map(PathBuf::from),
            "--out" => out_path = args.next().map(PathBuf::from),
            unknown => {
                return Err(anyhow::anyhow!("Unknown arg: {}", unknown));
            }
        }
    }

    let registry_path = registry_path.ok_or_else(|| anyhow::anyhow!("--registry is required"))?;
    let adjacency_path = adjacency_path.ok_or_else(|| anyhow::anyhow!("--adjacency is required"))?;

    let registry = load_registry_jsonl(&registry_path)?;
    let graph = load_adjacency(&adjacency_path)?;
    let tier_to_mode = load_tier_to_mode(policy_path)?;

    // Meta9: per-signature checks
    let mut issues: Vec<Issue> = Vec::new();
    for sig in registry.values() {
        issues.extend(validate_signature(sig, &tier_to_mode));
    }

    // Meta9: adjacency integrity
    let known_ids: HashSet<String> = registry.keys().cloned().collect();
    issues.extend(check_adjacency(&graph, &known_ids));
    issues.extend(check_tier_monotonicity(&graph, &registry));

    let edges = graph.values().map(|v| v.len()).sum();
    let report = summarize(&issues, registry.len(), edges);

    let json = serde_json::to_string_pretty(&report)?;
    if let Some(out) = out_path {
        let mut f = File::create(out)?;
        f.write_all(json.as_bytes())?;
    } else {
        println!("{json}");
    }

    Ok(())
}
