//! The H3 archive gate keeps a seed `partial` while its account leaves a pin claim open.
//! Library path: `checks_g10::h3_recovery_dispositions`.

use std::collections::BTreeMap;
use std::fs;

use checks_g10::h3_recovery_dispositions::{
    account_node, disposition_errors, expected_open_files, parse_derivations, SeedRow, GATE_DIR,
};
use codex_check_common::{dag, dag_nodes, repo_path};

fn read(rel: &str) -> String {
    fs::read_to_string(repo_path(rel)).unwrap_or_else(|e| panic!("{rel}: {e}")).replace("\r\n", "\n")
}

fn rows() -> Vec<SeedRow> {
    parse_derivations(&read(&format!("{GATE_DIR}/derivations.tsv"))).unwrap()
}

fn accounts() -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for entry in fs::read_dir(repo_path(&format!("{GATE_DIR}/accounts"))).unwrap() {
        let name = entry.unwrap().file_name().into_string().unwrap();
        if let Some(rest) = name.strip_prefix("der_") {
            let num: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
            out.insert(format!("DER-{num}"), read(&format!("{GATE_DIR}/accounts/{name}")));
        }
    }
    out
}

fn remainders() -> BTreeMap<String, String> {
    let d = dag().unwrap();
    dag_nodes(&d)
        .iter()
        .filter_map(|n| {
            let id = n["id"].as_str()?;
            id.starts_with("OWE-50").then(|| (id.to_string(), n["statement"].as_str().unwrap_or("").to_string()))
        })
        .collect()
}

#[test]
fn full_rows_leave_no_pin_claim_open() {
    let errors = disposition_errors(&rows(), &accounts(), &remainders());
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn gate_counts() {
    let rows = rows();
    let blocking: Vec<&SeedRow> = rows.iter().filter(|r| r.blocks_archive).collect();
    let full: Vec<&str> = blocking.iter().filter(|r| r.recovery == "full").map(|r| r.derivation.as_str()).collect();
    assert_eq!(blocking.len(), 25);
    assert_eq!(
        full,
        ["eleventh", "twelfth", "thirteenth", "fourteenth", "fifteenth", "seventeenth", "eighteenth", "nineteenth",
         "twentieth", "twentyfirst", "twentyfourth"]
    );
}

#[test]
fn open_seed_files_are_the_partial_pin_rows() {
    let rows = rows();
    let expected = expected_open_files(&read(&format!("{GATE_DIR}/pin_files.tsv")), &rows);
    let actual = read(&format!("{GATE_DIR}/open_seed_files.tsv"));
    assert_eq!(actual, expected);
    assert_eq!(actual.lines().count() - 1, 1063);
}

#[test]
fn archive_gate_table_matches_derivations() {
    let gate = read(&format!("{GATE_DIR}/ARCHIVE_GATE.md"));
    for row in rows().iter().filter(|r| r.blocks_archive) {
        let prefix = format!("| {} | ", row.derivation);
        let line = gate.lines().find(|l| l.starts_with(&prefix)).unwrap_or_else(|| panic!("no gate row {prefix}"));
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        assert_eq!(cells[3], row.recovery, "{line}");
    }
}

/// The check bites: restoring the reviewed seventh and twentysecond rows to full fails.
#[test]
fn marking_an_open_seed_full_is_rejected() {
    let accounts = accounts();
    let remainders = remainders();
    for seed in ["seventh", "ninth", "tenth", "twentysecond"] {
        let mut rows = rows();
        let row = rows.iter_mut().find(|r| r.derivation == seed).unwrap();
        assert_eq!(row.recovery, "partial", "{seed}");
        assert!(account_node(row).is_some());
        row.recovery = "full".into();
        let errors = disposition_errors(&rows, &accounts, &remainders);
        assert!(errors.iter().any(|e| e.starts_with(&format!("{seed}: marked full"))), "{seed}: {errors:?}");
    }
}

/// A full account with an explicit refusal of full recovery is rejected on its own.
#[test]
fn honest_no_flag_rejects_full() {
    let rows = vec![SeedRow {
        derivation: "x".into(),
        recovery: "full".into(),
        omega_nodes: vec!["DER-9399".into()],
        blocks_archive: true,
    }];
    let mut accounts = BTreeMap::new();
    accounts.insert("DER-9399".to_string(), "full_recovery_honest: no\n".to_string());
    assert_eq!(disposition_errors(&rows, &accounts, &BTreeMap::new()).len(), 1);
    accounts.insert("DER-9399".to_string(), "Open clauses: none.\n".to_string());
    assert!(disposition_errors(&rows, &accounts, &BTreeMap::new()).is_empty());
}
