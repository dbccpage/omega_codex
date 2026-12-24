//! --- yaml
//! title: omega_engine_motifs
//! file_name: omega_engine_motifs.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/omega_engine_motifs.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Autopoietic Growth
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent/lambdas/l108/motif_miner.rs
//! content_hash: 8b52042c68714474ae4435eed58275163aea69cb084b72c730f6094a81a038ee
//! version: 2
//! ---
//! # Epistemic Motif Extraction (UNS Domain Service)
//!
//! Replaces Python domain services with strict Rust structural verification.
//! Reads `unified_oe_trace.jsonl` and computes the most frequent logical motifs
//! (subgraphs) that led to Woland trap failures (H^1 > 0 obstructions).
//! These motifs pinpoint exactly where the Ascent Tower needs to invent a new Lambda.
//!
//! Pure functional logic bounded by adjunctions. No Python strings. No GIL.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObstructionMotif {
    pub subgraph_signature: String,
    pub frequency: usize,
    pub average_trace_length: f64,
    pub average_obstruction_magnitude: f64,
    pub motif_score: f64,
    pub primary_trap_detector: String,
}

struct MotifStats {
    count: usize,
    total_trace_len: usize,
    total_severity: f64,
    primary_trap: String,
}

pub struct MotifMiner {
    pub tracetable_path: String,
}

impl MotifMiner {
    pub fn new(path: &str) -> Self {
        Self {
            tracetable_path: path.to_string(),
        }
    }

    /// Read the entire Unified OE Trace database and compute the topological frequency
    /// of failure motifs.
    pub fn mine_frequent_obstructions(&self) -> Result<Vec<ObstructionMotif>, String> {
        let path = Path::new(&self.tracetable_path);
        if !path.exists() {
            return Err("Trace database not found.".into());
        }

        let file = File::open(path).map_err(|e| format!("IO Error: {}", e))?;
        let reader = BufReader::new(file);

        let mut motif_stats: HashMap<String, MotifStats> = HashMap::new();

        /// Lenient trace record for motif mining.
        /// Only requires the fields that MotifMiner actually uses.
        /// This parses both full EpistemicTrace records and simplified compost conversions.
        #[allow(dead_code)]
        #[derive(Debug, Deserialize)]
        struct MotifTraceRecord {
            #[serde(default)]
            morphism_id: String,
            #[serde(default)]
            rounds: Vec<serde_json::Value>,
            #[serde(default)]
            raw_phases: Vec<serde_json::Value>,
            #[serde(default)]
            outcome: MotifOutcome,
        }

        #[derive(Debug, Default, Deserialize)]
        struct MotifOutcome {
            #[serde(default)]
            alerts: Vec<MotifAlert>,
        }

        #[derive(Debug, Deserialize)]
        struct MotifAlert {
            #[serde(default)]
            detector: String,
            #[serde(default)]
            severity: f64,
            #[serde(default)]
            lambda_subgraph: Option<String>,
        }

        for line in reader.lines() {
            if let Ok(json_str) = line {
                if let Ok(trace) = serde_json::from_str::<MotifTraceRecord>(&json_str) {
                    let trace_len = trace.rounds.len().max(trace.raw_phases.len()).max(1);

                    for alert in &trace.outcome.alerts {
                        if let Some(subgraph) = &alert.lambda_subgraph {
                            // Canonicalize the subgraph signature (remove whitespace)
                            let sig = subgraph
                                .chars()
                                .filter(|c| !c.is_whitespace())
                                .collect::<String>();
                            let entry = motif_stats.entry(sig).or_insert(MotifStats {
                                count: 0,
                                total_trace_len: 0,
                                total_severity: 0.0,
                                primary_trap: alert.detector.clone(),
                            });

                            entry.count += 1;
                            entry.total_trace_len += trace_len;
                            entry.total_severity += alert.severity;
                        }
                    }
                }
            }
        }

        let mut motifs: Vec<ObstructionMotif> = motif_stats
            .into_iter()
            .map(|(subgraph_signature, stats)| {
                let freq = stats.count;
                let avg_len = stats.total_trace_len as f64 / freq as f64;
                let avg_sev = stats.total_severity / freq as f64;

                ObstructionMotif {
                    primary_trap_detector: stats.primary_trap,
                    subgraph_signature,
                    frequency: freq,
                    average_trace_length: avg_len,
                    average_obstruction_magnitude: avg_sev,
                    motif_score: freq as f64 * avg_len * avg_sev,
                }
            })
            .collect();

        // Sort descending by Motif Score (Frequency * Length * Severity)
        motifs.sort_by(|a, b| {
            b.motif_score
                .partial_cmp(&a.motif_score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });

        Ok(motifs)
    }

    /// Ergonomic method to fetch only the top N ranked motifs for Abadonna to process.
    pub fn top_motifs(&self, n: usize) -> Result<Vec<ObstructionMotif>, String> {
        let mut motifs = self.mine_frequent_obstructions()?;
        motifs.truncate(n);
        Ok(motifs)
    }

    /// Convert mined motifs into ObstructionRules for the proof-space MCTS.
    ///
    /// Delegates to `omega_engine_obstruction_map::motifs_to_obstruction_rules`.
    pub fn to_obstruction_rules(
        &self,
    ) -> Result<Vec<crate::omega_engine::omega_engine_obstruction_map::ObstructionRule>, String>
    {
        let motifs = self.mine_frequent_obstructions()?;
        Ok(crate::omega_engine::omega_engine_obstruction_map::motifs_to_obstruction_rules(&motifs))
    }
}

/// Standalone conversion: motifs → obstruction rules.
///
/// Convenience re-export for callers that already have motifs in hand.
pub fn motifs_to_obstruction_rules(
    motifs: &[ObstructionMotif],
) -> Vec<crate::omega_engine::omega_engine_obstruction_map::ObstructionRule> {
    crate::omega_engine::omega_engine_obstruction_map::motifs_to_obstruction_rules(motifs)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: create a temp file with given content and return its path as String.
    fn temp_file_with_content(suffix: &str, content: &str) -> String {
        let mut path = std::env::temp_dir();
        let unique_name = format!(
            "motif_miner_test_{}_{}.jsonl",
            suffix,
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        );
        path.push(unique_name);
        let path_str = path.to_string_lossy().to_string();
        std::fs::write(&path_str, content).expect("Failed to write temp file");
        path_str
    }

    #[test]
    fn test_missing_file_returns_error() {
        let miner = MotifMiner::new("/nonexistent/path/that/does/not/exist.jsonl");
        let result = miner.mine_frequent_obstructions();
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("not found"));
    }

    #[test]
    fn test_empty_file_returns_empty() {
        let path = temp_file_with_content("empty", "");
        let miner = MotifMiner::new(&path);
        let result = miner.mine_frequent_obstructions();
        assert!(result.is_ok());
        assert!(result.unwrap().is_empty());
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_single_alert_with_subgraph() {
        let json_line = r#"{"morphism_id":"m1","rounds":[1,2],"raw_phases":[],"outcome":{"alerts":[{"detector":"trap_a","severity":0.5,"lambda_subgraph":"L001->L002"}]}}"#;
        let path = temp_file_with_content("single_alert", json_line);
        let miner = MotifMiner::new(&path);

        let motifs = miner.mine_frequent_obstructions().unwrap();
        assert_eq!(motifs.len(), 1);

        let m = &motifs[0];
        assert_eq!(m.subgraph_signature, "L001->L002");
        assert_eq!(m.frequency, 1);
        assert_eq!(m.primary_trap_detector, "trap_a");
        assert!((m.average_obstruction_magnitude - 0.5).abs() < 1e-9);
        // trace_len = max(rounds.len()=2, raw_phases.len()=0, 1) = 2
        assert!((m.average_trace_length - 2.0).abs() < 1e-9);

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_multiple_lines_aggregate_stats() {
        // Two lines with same subgraph signature, different severities
        let line1 = r#"{"outcome":{"alerts":[{"detector":"d1","severity":1.0,"lambda_subgraph":"SIG_A"}]}}"#;
        let line2 = r#"{"outcome":{"alerts":[{"detector":"d2","severity":3.0,"lambda_subgraph":"SIG_A"}]}}"#;
        let content = format!("{}\n{}", line1, line2);
        let path = temp_file_with_content("aggregate", &content);
        let miner = MotifMiner::new(&path);

        let motifs = miner.mine_frequent_obstructions().unwrap();
        assert_eq!(motifs.len(), 1);

        let m = &motifs[0];
        assert_eq!(m.subgraph_signature, "SIG_A");
        assert_eq!(m.frequency, 2);
        // average severity = (1.0 + 3.0) / 2 = 2.0
        assert!((m.average_obstruction_magnitude - 2.0).abs() < 1e-9);

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_motif_score_sort_order() {
        // Create two different subgraphs with different scores
        // SIG_HIGH: freq=2, severity=10.0 each -> higher score
        // SIG_LOW: freq=1, severity=1.0 -> lower score
        let line1 = r#"{"outcome":{"alerts":[{"detector":"d","severity":10.0,"lambda_subgraph":"SIG_HIGH"}]}}"#;
        let line2 = r#"{"outcome":{"alerts":[{"detector":"d","severity":10.0,"lambda_subgraph":"SIG_HIGH"}]}}"#;
        let line3 = r#"{"outcome":{"alerts":[{"detector":"d","severity":1.0,"lambda_subgraph":"SIG_LOW"}]}}"#;
        let content = format!("{}\n{}\n{}", line1, line2, line3);
        let path = temp_file_with_content("sort_order", &content);
        let miner = MotifMiner::new(&path);

        let motifs = miner.mine_frequent_obstructions().unwrap();
        assert_eq!(motifs.len(), 2);

        // First motif should have higher score
        assert_eq!(motifs[0].subgraph_signature, "SIG_HIGH");
        assert_eq!(motifs[1].subgraph_signature, "SIG_LOW");
        assert!(motifs[0].motif_score > motifs[1].motif_score);

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_top_motifs_truncates() {
        // Create 3 different subgraphs
        let line1 =
            r#"{"outcome":{"alerts":[{"detector":"d","severity":3.0,"lambda_subgraph":"A"}]}}"#;
        let line2 =
            r#"{"outcome":{"alerts":[{"detector":"d","severity":2.0,"lambda_subgraph":"B"}]}}"#;
        let line3 =
            r#"{"outcome":{"alerts":[{"detector":"d","severity":1.0,"lambda_subgraph":"C"}]}}"#;
        let content = format!("{}\n{}\n{}", line1, line2, line3);
        let path = temp_file_with_content("truncate", &content);
        let miner = MotifMiner::new(&path);

        let top_1 = miner.top_motifs(1).unwrap();
        assert_eq!(top_1.len(), 1);
        // Should be the highest scoring one
        assert_eq!(top_1[0].subgraph_signature, "A");

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_lines_without_subgraph_ignored() {
        // Alert without lambda_subgraph should produce no motifs
        let line = r#"{"outcome":{"alerts":[{"detector":"d","severity":5.0}]}}"#;
        let path = temp_file_with_content("no_subgraph", line);
        let miner = MotifMiner::new(&path);

        let motifs = miner.mine_frequent_obstructions().unwrap();
        assert!(motifs.is_empty());

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_malformed_json_lines_skipped() {
        // Mix of valid and invalid JSON lines
        let valid_line =
            r#"{"outcome":{"alerts":[{"detector":"d","severity":1.0,"lambda_subgraph":"VALID"}]}}"#;
        let invalid_line1 = "this is not json at all";
        let invalid_line2 = r#"{"broken json"#;
        let content = format!(
            "{}\n{}\n{}\n{}",
            invalid_line1, valid_line, invalid_line2, valid_line
        );
        let path = temp_file_with_content("malformed", &content);
        let miner = MotifMiner::new(&path);

        let motifs = miner.mine_frequent_obstructions().unwrap();
        // Only valid lines with subgraph should be counted
        assert_eq!(motifs.len(), 1);
        assert_eq!(motifs[0].subgraph_signature, "VALID");
        assert_eq!(motifs[0].frequency, 2); // Two valid lines with same subgraph

        let _ = std::fs::remove_file(&path);
    }
}
