//! Milestone m4: physics substrate contracts from the pinned source yaml.
//! No yaml pins a proof obligation, so this file has no per-id test.
//! It fails when a receipt hash drifts, a physics path is missing, or a
//! path is given an id without a concrete obligation.

use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, blob_at, obligation_ids, parsed, read, receipt_rows, source_repo, CONTRACT_COMMIT as COMMIT, RECEIPT, UPSTREAM,
};
use std::path::Path;

const NO_KEY: &str = "no proof_obligations key";
const NO_OBL: &str = "does not pin an open obligation";
const FSIGN: &str = "src.physics.bqnf_fsign_wiki_formal_statement is a wording note and is not a node.";
const REGGE: &str = "src.physics.bqnf_regge_wiki_nonclaim is a wording note and is not a node.";
const LORENTZ: &str = "src.physics.lorentzian_cdt_wiki_nonclaim is a wording note and is not a node.";

const STEMS: [&str; 21] = [
    "bianchi_regge",
    "bqnf_fsign",
    "bqnf_regge",
    "cdt_fermion_sign",
    "cdt_kd_doubling",
    "cdt_matter_coupling",
    "cdt_overlap_fermions",
    "cdt_spectral_dimension",
    "cdt_susy_witten",
    "cdt_topological_charge",
    "cdt_wick_mc",
    "cdt_zolotarev_overlap",
    "dfnf",
    "l1_constraint_closure",
    "lorentzian_cdt",
    "pachner_lp_scaling",
    "pwnf",
    "rcnf",
    "rpcnf",
    "schlafli_nf",
    "wdwnf",
];

fn wording(stem: &str) -> Option<&'static str> {
    match stem {
        "bqnf_fsign" => Some(FSIGN),
        "bqnf_regge" => Some(REGGE),
        "lorentzian_cdt" => Some(LORENTZ),
        _ => None,
    }
}

fn blob(repo: &Path, path: &str) -> Vec<u8> {
    blob_at(repo, COMMIT, path)
}

#[test]
fn test_m4_physics_receipts_have_no_open_obligation() {
    let rows = receipt_rows("| normal_forms/nf.physics.");
    assert_eq!(rows.len(), 63, "m4 receipt must have one row for each physics path");
    assert_eq!(receipt_rows("| normal_forms/nf.classical.").len(), 42, "classical receipts must stay in place");
    assert_eq!(receipt_rows("| normal_forms/nf.epistemic.").len(), 42, "epistemic receipts must stay in place");
    assert_eq!(receipt_rows("| normal_forms/nf.derivation.").len(), 30, "derivation receipts must stay in place");
    let mut seen = std::collections::BTreeSet::new();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        assert_eq!(row.commit, COMMIT, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert_eq!(row.node, "none", "{} was given an id without a concrete obligation", row.path);
        assert!(row.claim.contains(NO_KEY), "{} claim: {}", row.path, row.claim);
        assert!(row.claim.contains(NO_OBL), "{} claim: {}", row.path, row.claim);
        assert_clean_doc(&row.path, &row.claim);
    }
    let repo = source_repo();
    if let Some(repo) = &repo {
        for row in &rows {
            assert_eq!(sha256_hex(&blob(repo, &row.path)), row.sha, "{} hash drifted from the receipt", row.path);
        }
    }
    let mut expected = std::collections::BTreeSet::new();
    for stem in STEMS {
        if let Some(repo) = &repo {
            check_yaml(repo, stem);
        }
        let note = wording(stem);
        for ext in ["md", "svg", "yaml"] {
            let path = format!("normal_forms/nf.physics.{stem}.{ext}");
            expected.insert(path.clone());
            let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing {path}"));
            assert!(row.claim.contains(&format!("nf.physics.{stem}")), "{path}");
            match note {
                Some(sentence) => assert!(row.claim.contains(sentence), "{path} claim: {}", row.claim),
                None => assert!(!row.claim.contains("src.physics."), "{path} claim names a wording note that is not on this file"),
            }
        }
    }
    let got: std::collections::BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got, expected, "physics receipt paths");
    check_tree();
}

fn check_yaml(repo: &Path, stem: &str) {
    let yaml = String::from_utf8(blob(repo, &format!("normal_forms/nf.physics.{stem}.yaml"))).unwrap();
    let ids = obligation_ids(&yaml);
    assert!(
        ids.is_empty(),
        "{stem} yaml pins a concrete obligation; allocate the next id in OWE-7200 through OWE-7299: {ids:?}"
    );
    assert!(
        !yaml.lines().any(|line| {
            let line = line.trim_end_matches('\r');
            line == "proof_obligations:" || line.starts_with("proof_obligations:")
        }),
        "{stem} yaml has a proof_obligations key"
    );
    assert!(!yaml.contains("\n- id:"), "{stem} yaml pins an obligation item");
    assert!(
        !yaml.to_ascii_lowercase().contains("obligation"),
        "{stem} yaml names an obligation"
    );
}

fn check_tree() {
    let dag = parsed("dag/derivation_dag.json");
    let got: Vec<&str> = dag
        .g("nodes")
        .items()
        .iter()
        .filter_map(|n| n.g("id").as_str())
        .filter(|id| id.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (7200..=7299).contains(&n)))
        .collect();
    assert!(got.is_empty(), "m4 block must stay empty when no yaml pins an obligation: {got:?}");
    let spine = parsed("dag/codex_spine.json");
    for (key, _) in spine.g("assignments").members() {
        let n = key.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok());
        assert!(!n.is_some_and(|n| (7200..=7299).contains(&n)), "spine assignment {key}");
    }
    let ledger = read("atlas/atlas_claim_ledger.md");
    assert!(!ledger.contains("OWE-72"), "ledger must not gain an m4 claim row when no obligation is pinned");
    let atlas = read("atlas/atlas.md");
    assert!(atlas.contains("### Physics substrate contracts"), "atlas passage");
    assert!(atlas.contains("does not pin an open obligation"), "atlas passage");
    assert!(
        atlas.contains("dag/derivations/10_snf_retirement/m4_physics_contracts.md"),
        "atlas link"
    );
    let section = atlas.split("### Physics substrate contracts").nth(1).unwrap();
    assert_clean_doc("atlas m4 passage", section.split("\n### ").next().unwrap());
    let note = read("dag/derivations/10_snf_retirement/m4_physics_contracts.md");
    assert!(note.contains("adds no node"));
    assert!(note.contains(UPSTREAM));
    assert!(note.contains(FSIGN));
    assert!(note.contains(REGGE));
    assert!(note.contains(LORENTZ));
    assert!(note.contains("OWE-7200 through OWE-7299"));
    assert!(note.contains("DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours."));
    for stem in STEMS {
        assert!(note.contains(stem), "note misses {stem}");
    }
    assert_clean_doc("m4 note", &note);
    let header = read(RECEIPT);
    assert!(header.contains("The physics family is m4."));
}
