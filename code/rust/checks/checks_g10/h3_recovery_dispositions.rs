//! Recovery dispositions for the H3V7N5QF archive gate.
//!
//! A blocking seed row may be `recovery=full` only when its account leaves no pin claim
//! open. The account of a row is `accounts/der_<n>_*.md` for the last `DER-93xx` in the
//! row's `omega_nodes`. A full row fails when that account sets `full_recovery_honest: no`,
//! has a `Still open` or `Open` section, or says a pin claim is not carried, stays open,
//! stays unclosed, or is unrecovered. Its owed remainder node must say it adds no further
//! blocking claim; a partial row's remainder node must say it records an open remainder.
//! `open_seed_files.tsv` must be exactly the `pin_files.tsv` rows of the partial blocking
//! seeds, in pin order.
//!
//! Source pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

use std::collections::BTreeMap;

pub const GATE_DIR: &str = "dag/derivations/integration/h3_completion_2026-11-15";

/// Phrases that name a pin claim the account does not carry.
pub const OPEN_MARKERS: [&str; 7] = [
    "full_recovery_honest: no",
    "\n## Still open",
    "\n## Open\n",
    "Not carried",
    "stays unclosed",
    "unrecovered",
    "stay open",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeedRow {
    pub derivation: String,
    pub recovery: String,
    pub omega_nodes: Vec<String>,
    pub blocks_archive: bool,
}

/// Parse `derivations.tsv` (tab separated, header first).
pub fn parse_derivations(text: &str) -> Result<Vec<SeedRow>, String> {
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().ok_or("empty derivations.tsv")?.split('\t').collect();
    let col = |name: &str| header.iter().position(|h| *h == name).ok_or(format!("no column {name}"));
    let (d, r, o, b) = (col("derivation")?, col("recovery")?, col("omega_nodes")?, col("blocks_archive")?);
    let mut rows = Vec::new();
    for line in lines.filter(|l| !l.trim().is_empty()) {
        let f: Vec<&str> = line.split('\t').collect();
        let get = |i: usize| f.get(i).copied().ok_or(format!("short row: {line}"));
        rows.push(SeedRow {
            derivation: get(d)?.to_string(),
            recovery: get(r)?.to_string(),
            omega_nodes: get(o)?.split(';').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect(),
            blocks_archive: get(b)? == "yes",
        });
    }
    Ok(rows)
}

/// The last `DER-93xx` id of a row, which names its account.
pub fn account_node(row: &SeedRow) -> Option<&str> {
    row.omega_nodes.iter().rev().map(String::as_str).find(|id| id.starts_with("DER-93") && id.len() == 8)
}

/// The owed remainder node of a row (`OWE-50xx`).
pub fn remainder_node(row: &SeedRow) -> Option<&str> {
    row.omega_nodes.iter().map(String::as_str).find(|id| id.starts_with("OWE-50") && id.len() == 8)
}

/// Open markers found in one account text.
pub fn open_markers(account: &str) -> Vec<&'static str> {
    let text = account.replace("\r\n", "\n");
    OPEN_MARKERS.iter().copied().filter(|m| text.contains(m)).collect()
}

/// Every disposition error. `accounts` maps a DER id to its account text, and `remainders`
/// maps an OWE id to its DAG statement.
pub fn disposition_errors(
    rows: &[SeedRow],
    accounts: &BTreeMap<String, String>,
    remainders: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut errors = Vec::new();
    for row in rows.iter().filter(|r| r.blocks_archive) {
        let seed = &row.derivation;
        match row.recovery.as_str() {
            "full" | "partial" => {}
            other => errors.push(format!("{seed}: recovery must be full or partial, not {other}")),
        }
        let full = row.recovery == "full";
        if let Some(der) = account_node(row) {
            match accounts.get(der) {
                None => errors.push(format!("{seed}: no account for {der}")),
                Some(text) if full => {
                    for m in open_markers(text) {
                        errors.push(format!("{seed}: marked full, but the {der} account says {m:?}"));
                    }
                }
                Some(_) => {}
            }
        }
        if let Some(owe) = remainder_node(row) {
            match remainders.get(owe) {
                None => errors.push(format!("{seed}: no DAG statement for {owe}")),
                Some(s) if full && !s.contains("adds no further blocking claim") => {
                    errors.push(format!("{seed}: marked full, but {owe} records an open remainder"))
                }
                Some(s) if !full && !s.contains("records that open remainder") => {
                    errors.push(format!("{seed}: marked partial, but {owe} does not record the open remainder"))
                }
                Some(_) => {}
            }
        }
    }
    errors
}

/// The expected `open_seed_files.tsv`: header plus the pin rows of partial blocking seeds.
pub fn expected_open_files(pin_files: &str, rows: &[SeedRow]) -> String {
    let partial: Vec<&str> =
        rows.iter().filter(|r| r.blocks_archive && r.recovery == "partial").map(|r| r.derivation.as_str()).collect();
    let mut out = String::new();
    for (i, line) in pin_files.lines().enumerate() {
        let keep = i == 0 || line.split('\t').nth(1).is_some_and(|d| partial.contains(&d));
        if keep {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}
