//! Milestone m4: physics substrate contracts from the pinned source yaml.
//! No yaml pins a proof obligation, so this file has no per-id test.
//! It fails when a receipt hash drifts, a physics path is missing, or a
//! path is given an id without a concrete obligation.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::path::PathBuf;
use std::process::Command;

const COMMIT: &str = "32cd93e9082e0e7b522d0b7183e3fa5b5d654625";
const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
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

fn source_repo() -> PathBuf {
    if let Ok(p) = std::env::var("SNF_SOURCE") {
        let p = PathBuf::from(p);
        assert!(p.join(".git").exists(), "SNF_SOURCE is not a git checkout: {}", p.display());
        return p;
    }
    let sibling = Source::repo().root().parent().expect("parent").join("simplex-normal-forms");
    assert!(
        sibling.join(".git").exists(),
        "pinned source repo is not beside the worktree at {}",
        sibling.display()
    );
    sibling
}

fn blob(path: &str) -> Vec<u8> {
    let repo = source_repo();
    let spec = format!("{COMMIT}:{path}");
    let out = Command::new("git")
        .args(["-C"])
        .arg(&repo)
        .args(["cat-file", "blob", &spec])
        .output()
        .unwrap_or_else(|err| panic!("git cat-file could not start: {err}"));
    assert!(
        out.status.success(),
        "git cat-file {spec} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

fn parsed(rel: &str) -> J {
    J::parse(&Source::repo().read_text(rel).expect(rel)).expect(rel)
}

struct Row {
    path: String,
    sha: String,
    commit: String,
    date: String,
    claim: String,
    node: String,
}

fn receipt_rows(prefix: &str) -> Vec<Row> {
    let text = Source::repo().read_text(RECEIPT).unwrap();
    let mut rows = Vec::new();
    for line in text.lines() {
        if !line.starts_with(prefix) {
            continue;
        }
        let cols: Vec<&str> = line.trim().trim_matches('|').split('|').map(str::trim).collect();
        assert_eq!(cols.len(), 6, "receipt row needs six columns: {line}");
        rows.push(Row {
            path: cols[0].to_string(),
            sha: cols[1].to_string(),
            commit: cols[2].to_string(),
            date: cols[3].to_string(),
            claim: cols[4].to_string(),
            node: cols[5].to_string(),
        });
    }
    rows
}

fn obligation_ids(yaml: &str) -> Vec<String> {
    let mut ids = Vec::new();
    let mut in_block = false;
    for line in yaml.lines() {
        let line = line.trim_end_matches('\r');
        if line == "proof_obligations: []" {
            return ids;
        }
        if line == "proof_obligations:" {
            in_block = true;
            continue;
        }
        if !in_block {
            continue;
        }
        if let Some(rest) = line.strip_prefix("- id:") {
            ids.push(rest.trim().to_string());
        } else if line.starts_with(' ') || line.starts_with('-') || line.is_empty() {
            continue;
        } else {
            break;
        }
    }
    ids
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
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        assert_eq!(sha256_hex(&blob(&row.path)), row.sha, "{} hash drifted from the receipt", row.path);
    }
    let mut expected = std::collections::BTreeSet::new();
    for stem in STEMS {
        let yaml_path = format!("normal_forms/nf.physics.{stem}.yaml");
        let yaml = String::from_utf8(blob(&yaml_path)).unwrap();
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
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(!ledger.contains("OWE-72"), "ledger must not gain an m4 claim row when no obligation is pinned");
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    assert!(atlas.contains("### Physics substrate contracts"), "atlas passage");
    assert!(atlas.contains("does not pin an open obligation"), "atlas passage");
    assert!(
        atlas.contains("dag/derivations/10_snf_retirement/m4_physics_contracts.md"),
        "atlas link"
    );
    assert!(forbidden_term(&atlas[atlas.rfind("### Physics substrate contracts").unwrap()..]).is_none());
    let note = Source::repo()
        .read_text("dag/derivations/10_snf_retirement/m4_physics_contracts.md")
        .unwrap();
    assert!(note.contains("adds no node"));
    assert!(note.contains(BASE));
    assert!(note.contains(FSIGN));
    assert!(note.contains(REGGE));
    assert!(note.contains(LORENTZ));
    assert!(note.contains("OWE-7200 through OWE-7299"));
    assert!(note.contains("DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours."));
    for stem in STEMS {
        assert!(note.contains(stem), "note misses {stem}");
    }
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let header = Source::repo().read_text(RECEIPT).unwrap();
    assert!(header.contains("The physics family is m4."));
}
