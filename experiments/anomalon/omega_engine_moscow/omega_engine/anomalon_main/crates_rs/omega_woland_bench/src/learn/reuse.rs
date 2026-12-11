//! The T9a reuse index: exact part text to a checked earlier answer.
//!
//! AuthorityEffect: None. Bench-local and rebuilt from the ledger, so a replay
//! sees the same index. Only host-checked W answers graded checked-correct
//! enter; the host-only reference (which reads the key) never does.
use crate::answer::BenchAnswer;
use crate::ledger::{BenchLedger, LedgerKind};
use crate::manifest::{sha256_hex, Manifest};
use crate::runner::{FinalAnswer, RunOutcome};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReuseEntry {
    pub answer: BenchAnswer,
    pub source_triple: String,
    pub grade_record_sha256: String,
}

#[derive(Debug, Clone, Default)]
pub struct ReuseIndex {
    map: BTreeMap<String, ReuseEntry>,
}

impl ReuseIndex {
    /// Build the index from the W grades of `source_test` (every test when
    /// `None`). A text enters only when every graded W triple of it is
    /// checked-correct, so reuse never picks the best of several samples.
    pub fn from_ledger(
        ledger: &BenchLedger,
        manifest: &Manifest,
        settled: &BTreeMap<String, RunOutcome>,
        source_test: Option<&str>,
    ) -> Self {
        let mut first: BTreeMap<String, ReuseEntry> = BTreeMap::new();
        let mut spoiled: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        for e in ledger.of_kind(LedgerKind::Grade) {
            let arm = e.body["arm"].as_str().unwrap_or_default();
            if !(arm == "WCold" || arm == "WWarm") || source_test.is_some_and(|t| e.body["test"] != t) {
                continue;
            }
            let Some(triple) = e.body["triple"].as_str() else { continue };
            let Some(outcome) = settled.get(triple) else { continue };
            let Some(instance) = manifest.instance(&outcome.instance_id) else { continue };
            let key = sha256_hex(instance.text.as_bytes());
            let Some(FinalAnswer::Answer(answer)) = &outcome.final_answer else {
                spoiled.insert(key);
                continue;
            };
            if e.body["grade"] != "CORRECT_WITNESSED" {
                spoiled.insert(key);
                continue;
            }
            first.entry(key).or_insert_with(|| ReuseEntry {
                answer: answer.clone(),
                source_triple: triple.to_string(),
                grade_record_sha256: e.record_sha256.clone(),
            });
        }
        first.retain(|k, _| !spoiled.contains(k));
        Self { map: first }
    }

    /// A hit only on byte-equal text.
    pub fn lookup(&self, part_text: &str) -> Option<&ReuseEntry> {
        self.map.get(&sha256_hex(part_text.as_bytes()))
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}
