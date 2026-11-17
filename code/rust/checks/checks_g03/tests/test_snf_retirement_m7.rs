//! Milestone m7: atlas reading record.
//! The papers restate obligations already recorded in m1 through m6,
//! or they pin no open obligation. This file has no per-id test.
//! It fails when an atlas path lacks a receipt row, or when a new id
//! in OWE-7650 through OWE-7699 repeats an obligation already given an id.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::path::PathBuf;
use std::process::Command;

const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const NOTE: &str = "dag/derivations/10_snf_retirement/m7_atlas_reading.md";
const INVENTORY: &str = "dag/derivations/10_snf_retirement/inventory/atlas.tsv";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";
const KNOWN_EXTRA: &str = "nf.experimental.7nf";

struct Expect {
    path: &'static str,
    claim: &'static str,
    node: &'static str,
}

const EXPECT: [Expect; 16] = [
    Expect {
        path: "atlas/.gitkeep",
        claim: "The file is empty. It holds no claim and does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "none",
    },
    Expect {
        path: "atlas/archive/.gitkeep",
        claim: "The file is empty. It holds no claim and does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "none",
    },
    Expect {
        path: "atlas/archive/00-reading-note.md",
        claim: "The file is a reading index and a census of contract counts. It says the papers do not add a theorem. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "none",
    },
    Expect {
        path: "atlas/archive/01-claim-discipline-and-five-regimes.md",
        claim: "The file is a reading of the five regimes, the four-pillar profile, and the hygiene wall. Those sentences restate declarations already recorded. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "none",
    },
    Expect {
        path: "atlas/archive/02-classical-relational-normal-forms.md",
        claim: "The paper enters the eleven classical open obligations already recorded as OWE-7000, OWE-7001, OWE-7002, OWE-7003, OWE-7004, OWE-7005, OWE-7006, OWE-7007, OWE-7008, OWE-7009, OWE-7010. It does not pin an open obligation that m1 through m6 left unrecorded. Wording notes on this paper are not nodes.",
        node: "OWE-7000, OWE-7001, OWE-7002, OWE-7003, OWE-7004, OWE-7005, OWE-7006, OWE-7007, OWE-7008, OWE-7009, OWE-7010",
    },
    Expect {
        path: "atlas/archive/03-change-boundary-quotient-and-evidence.md",
        claim: "The paper enters the change and quotient open obligations already recorded as OWE-7300, OWE-7301, OWE-7302, OWE-7303, OWE-7304, OWE-7325, OWE-7326. Rational-quotient and sign-switching rows on this paper have no proof_obligations list. It does not pin an open obligation that m1 through m6 left unrecorded. Wording rows are not nodes.",
        node: "OWE-7300, OWE-7301, OWE-7302, OWE-7303, OWE-7304, OWE-7325, OWE-7326",
    },
    Expect {
        path: "atlas/archive/04-observation-authority-and-refusal.md",
        claim: "The paper enters the observation and evidence open obligations already recorded as OWE-7305, OWE-7050, OWE-7306, OWE-7307, OWE-7308. It does not pin an open obligation that m1 through m6 left unrecorded. Freshness and source-disagreement sentences are wording notes and are not nodes.",
        node: "OWE-7305, OWE-7050, OWE-7306, OWE-7307, OWE-7308",
    },
    Expect {
        path: "atlas/archive/05-representation-compilation-and-derivation.md",
        claim: "The paper enters the derivation open obligations OWE-7100 through OWE-7122 and OWE-7322, OWE-7323, and OWE-7324, and the representation open obligations OWE-7309 through OWE-7317. It does not pin an open obligation that m1 through m6 left unrecorded. The gaps RUST-01, O4-01, and O6-1 cite a path outside this inventory and are not nodes. Plan-completion sentences are wording notes and are not nodes.",
        node: "OWE-7100, OWE-7101, OWE-7102, OWE-7103, OWE-7104, OWE-7105, OWE-7106, OWE-7107, OWE-7108, OWE-7109, OWE-7110, OWE-7111, OWE-7112, OWE-7113, OWE-7114, OWE-7115, OWE-7116, OWE-7117, OWE-7118, OWE-7119, OWE-7120, OWE-7121, OWE-7122, OWE-7322, OWE-7323, OWE-7324, OWE-7309, OWE-7310, OWE-7311, OWE-7312, OWE-7313, OWE-7314, OWE-7315, OWE-7316, OWE-7317",
    },
    Expect {
        path: "atlas/archive/06-simplicial-physical-and-motion-contracts.md",
        claim: "The paper inventories vendored cochain declarations already linked to DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, and OWE-4548. DER-102 states pointed initiality, not this separation, so the witnessed-difference row links to DER-01. The paper also enters the motion and runtime open obligations already recorded as OWE-7318, OWE-7319, OWE-7320, and OWE-7321, and names the two boundary-quotient obligations already recorded as OWE-7325 and OWE-7326. It does not pin an open obligation that m1 through m6 left unrecorded. Physics pages in this paper have no proof_obligations key.",
        node: "DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548, OWE-7325, OWE-7326, OWE-7318, OWE-7319, OWE-7320, OWE-7321",
    },
    Expect {
        path: "atlas/archive/07-studio-ir-and-recorded-evidence.md",
        claim: "The file records deploy notes, counts, smoke names, and wording mismatches. It says those records are not proof dependencies and were not replayed. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "none",
    },
    Expect {
        path: "atlas/archive/08-parity-across-implementations.md",
        claim: "The paper names the cancellation already linked to OWE-4546 and the prime-attribute and superkey readings already recorded as OWE-7002 and OWE-7006. The frozen comparison and the simulator replay are archived records this repo does not rerun, so they are not nodes. The gaps RUST-01, O4-01, and O6-1 cite a path outside this inventory and are not nodes. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "OWE-4546, OWE-7002, OWE-7006",
    },
    Expect {
        path: "atlas/archive/09-contract-register.md",
        claim: "The file is a register of contract ids and a reading rule for status fields. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "none",
    },
    Expect {
        path: "atlas/archive/10-wiki-merged.md",
        claim: "The file is one reading of eight wiki pages. It says it does not add a theorem. It does not pin an open obligation that m1 through m6 left unrecorded. Name mismatches on this paper are wording notes and are not nodes.",
        node: "none",
    },
    Expect {
        path: "atlas/atlas.md",
        claim: "The entry names the two boundary-quotient obligations already recorded as OWE-7325 and OWE-7326, and the vendored cochain readings already linked to DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, and OWE-4548. Checked-slice statements reserved for a later milestone, the checker row, and the archived comparison are not given an id here. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "OWE-7325, OWE-7326, DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548",
    },
    Expect {
        path: "atlas/atlas_change_log.md",
        claim: "The change log records the two boundary-quotient obligations already recorded as OWE-7325 and OWE-7326, and the vendored cochain readings already linked to OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, and OWE-4548. It says the other open contract declarations were entered without a new obligation. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "OWE-7325, OWE-7326, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548",
    },
    Expect {
        path: "atlas/atlas_claim_ledger.md",
        claim: "The ledger is the source row list. The node column lists the open contract rows already recorded in m1 through m5 and the vendored rows that match an existing node, including DER-01 for the witnessed-difference separation. Prose rows are wording notes and are not nodes. Archived comparison rows are not nodes. Checked-slice rows reserved for a later milestone, and the checker row, are not given an id here. It does not pin an open obligation that m1 through m6 left unrecorded.",
        node: "OWE-7325, OWE-7326, OWE-7000, OWE-7001, OWE-7002, OWE-7003, OWE-7004, OWE-7005, OWE-7006, OWE-7007, OWE-7008, OWE-7009, OWE-7010, OWE-7300, OWE-7301, OWE-7302, OWE-7303, OWE-7304, OWE-7305, OWE-7050, OWE-7306, OWE-7307, OWE-7308, OWE-7100, OWE-7101, OWE-7102, OWE-7103, OWE-7104, OWE-7105, OWE-7106, OWE-7107, OWE-7108, OWE-7109, OWE-7110, OWE-7111, OWE-7112, OWE-7113, OWE-7114, OWE-7115, OWE-7116, OWE-7117, OWE-7118, OWE-7119, OWE-7120, OWE-7121, OWE-7122, OWE-7322, OWE-7323, OWE-7324, OWE-7309, OWE-7310, OWE-7311, OWE-7312, OWE-7313, OWE-7314, OWE-7315, OWE-7316, OWE-7317, OWE-7318, OWE-7319, OWE-7320, OWE-7321, OWE-3387, OWE-3388, OWE-3389, OWE-4546, OWE-4547, OWE-4548, DER-01",
    },
];

const PRIOR_OBL: [&str; 63] = [
    "1nf.set_semantics_and_domain_admissibility",
    "2nf.partial_dependency_elimination",
    "3nf.zaniolo_membership",
    "4nf.fagin_multivalued_dependency_theorem",
    "5nf.fagin_project_join_theorem",
    "6nf.trivial_jd_characterization",
    "bcnf.functional_dependency_superkey_condition",
    "dknf.fagin_ultimate_normal_form",
    "eknf.subsumption_of_3nf",
    "etnf.between_4nf_and_5nf",
    "nf2.nest_unnest_algebraic_isomorphism",
    "narnf.boxed_law_two",
    "aonf.two_rule_at_an_active_obstruction",
    "aonf.proposal_is_not_execution",
    "aonf.extension_resolves",
    "aonf.refusal_inert_terminal_absorbing",
    "aonf.station_order_is_supplied_not_derived",
    "apnf.indist_equivalence_theorem",
    "apnf.minimal_countermodel_exhaustion",
    "obnf.identification_always_collides",
    "obnf.collision_becomes_obstruction_under_irreflexivity",
    "pdnf.irreflexivity_forces_distinctness",
    "pdnf.no_witness_on_subsingleton",
    "pdnf.two_element_realization_classification",
    "pdnf.horn_axiom_lattice_classification",
    "pdnf.morphism_class_initiality",
    "pdnf.proof_relevant_witness_types",
    "rpnf.replay_is_deterministic",
    "rpnf.presentation_is_not_admission",
    "rpnf.reading_of_admission_unresolved",
    "scnf.first_separation_costs_two_items",
    "scnf.item_count_measure_admits_tied_minimizers",
    "scnf.lexicographic_measure_is_unique_up_to_isomorphism",
    "scnf.measures_are_declared_not_derived",
    "sernf.split_retraction_identity",
    "gbqnf.stokes_nilpotence_identity",
    "gbqnf.coboundary_repair_soundness",
    "mssn.bqnf.nilpotence",
    "mssn.bqnf.exactness_solvability",
    "mssn.bqnf.receipt_unverified_firewall",
    "eqnf.claim_hygiene_invariant",
    "efnf.permission_soundness_precondition",
    "efnf.typed_commutation_square",
    "sql_totality.semantic_nf4_nf5_nf6",
    "tsnf.boundary_nilpotence_identity",
    "tsnf.euler_poincare_invariance",
    "ascnf.sheaf_gluing_exactness",
    "bssnf.holonomy_soundness",
    "micnf.involution_cancellation_soundness",
    "mssn.split_extension_retraction",
    "mssn.rent_rule_diagonal_avoidance",
    "mssn.syntactic_firewall_soundness",
    "mssn.radical_void_container_refusal",
    "henf.exterior_authority_soundness",
    "lrbnf.finite_locality_bound",
    "zfnf.zero_float_optimality",
    "wdnf.support_size_floor",
    "pfnf.base_retraction_invariance",
    "bridge.lossless_relvar_encoding",
    "bqnf.boundary_exactness",
    "bqnf.boundary_repair_soundness",
    "bqnf.obligation.boundary_exactness",
    "bqnf.obligation.boundary_repair_soundness",
];

fn source_repo() -> PathBuf {
    if let Ok(p) = std::env::var("SNF_SOURCE") {
        let p = PathBuf::from(p);
        assert!(p.join(".git").exists(), "SNF_SOURCE is not a git checkout: {}", p.display());
        return p;
    }
    let sibling = Source::repo().root().parent().expect("parent").join("simplex-normal-forms");
    assert!(sibling.join(".git").exists(), "pinned source repo is not beside the worktree at {}", sibling.display());
    sibling
}

fn blob_at(commit: &str, path: &str) -> Vec<u8> {
    let repo = source_repo();
    let spec = format!("{commit}:{path}");
    let out = Command::new("git").args(["-C"]).arg(&repo).args(["cat-file", "blob", &spec]).output().unwrap_or_else(|err| panic!("git cat-file could not start: {err}"));
    assert!(out.status.success(), "git cat-file {spec} failed: {}", String::from_utf8_lossy(&out.stderr));
    out.stdout
}

fn git_lines(args: &[&str]) -> Vec<String> {
    let root = Source::repo().root().to_path_buf();
    let out = Command::new("git").arg("-C").arg(&root).args(args).output().unwrap_or_else(|err| panic!("git could not start: {err}"));
    assert!(out.status.success(), "git {} failed: {}", args.join(" "), String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("git output is utf-8").lines().map(str::trim).filter(|line| !line.is_empty()).map(str::to_string).collect()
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
        if !line.starts_with(prefix) { continue; }
        let cols: Vec<&str> = line.trim().trim_matches('|').split('|').map(str::trim).collect();
        assert_eq!(cols.len(), 6, "receipt row needs six columns: {line}");
        rows.push(Row { path: cols[0].to_string(), sha: cols[1].to_string(), commit: cols[2].to_string(), date: cols[3].to_string(), claim: cols[4].to_string(), node: cols[5].to_string() });
    }
    rows
}

fn inventory() -> std::collections::BTreeMap<String, (String, String)> {
    let text = Source::repo().read_text(INVENTORY).unwrap();
    let mut out = std::collections::BTreeMap::new();
    for line in text.lines() {
        let line = line.trim_end_matches('\r');
        if line.is_empty() || line.starts_with("path") { continue; }
        let cols: Vec<&str> = line.split('\t').collect();
        assert!(cols.len() >= 3, "inventory row {line}");
        out.insert(cols[0].to_string(), (cols[1].to_string(), cols[2].to_string()));
    }
    out
}

fn m7_paths() -> Vec<String> {
    let plan = Source::repo().read_text("dag/derivations/10_snf_retirement/PLAN.md").unwrap();
    let start = plan.find("## m7 ").expect("m7 heading");
    let rest = &plan[start..];
    let end = rest.find("## m8 ").expect("m8 heading");
    let section = &rest[..end];
    let mut paths = Vec::new();
    for token in section.split('`') {
        if token.starts_with("atlas/") { paths.push(token.to_string()); }
    }
    assert_eq!(paths.len(), 16, "m7 plan path count");
    paths
}

fn in_m7_block(id: &str) -> bool {
    id.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (7650..=7699).contains(&n))
}

fn restates(text: &str) -> Option<&'static str> {
    PRIOR_OBL.iter().copied().find(|obl| text.contains(obl))
}

fn claim_covers(path: &str, claim: &str, id: &str) -> bool {
    if claim.contains(id) { return true; }
    if path == "atlas/atlas_claim_ledger.md" && claim.contains("The node column lists") { return true; }
    let n = id.strip_prefix("OWE-").and_then(|s| s.parse::<u32>().ok());
    if let Some(n) = n {
        if (7100..=7122).contains(&n) && claim.contains("OWE-7100 through OWE-7122") { return true; }
        if (7309..=7317).contains(&n) && claim.contains("OWE-7309 through OWE-7317") { return true; }
    }
    false
}

fn needles(path: &str) -> &'static [&'static str] {
    match path {
        "atlas/archive/00-reading-note.md" => &["do not add theorems"],
        "atlas/archive/01-claim-discipline-and-five-regimes.md" => &["five regimes", "four-pillar"],
        "atlas/archive/02-classical-relational-normal-forms.md" => &["1nf.set_semantics_and_domain_admissibility"],
        "atlas/archive/03-change-boundary-quotient-and-evidence.md" => &["bqnf.boundary_exactness", "gbqnf.stokes_nilpotence_identity"],
        "atlas/archive/04-observation-authority-and-refusal.md" => &["narnf.boxed_law_two", "eqnf.claim_hygiene_invariant"],
        "atlas/archive/05-representation-compilation-and-derivation.md" => &["aonf.two_rule_at_an_active_obstruction", "bridge.lossless_relvar_encoding", "tsnf.boundary_nilpotence_identity", "RUST-01"],
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md" => &["d1_d0_cancellation", "henf.exterior_authority_soundness", "distinct_of_witnessed_difference"],
        "atlas/archive/07-studio-ir-and-recorded-evidence.md" => &["were not replayed", "not proof dependencies"],
        "atlas/archive/08-parity-across-implementations.md" => &["d1_d0_cancellation", "nf.classical.bcnf.yaml", "RUST-01", "Course is prime"],
        "atlas/archive/09-contract-register.md" => &["nf.classical.1nf"],
        "atlas/archive/10-wiki-merged.md" => &["does not add a theorem"],
        "atlas/atlas.md" => &["bqnf.boundary_exactness", "residual_zero_of_exact"],
        "atlas/atlas_change_log.md" => &["bqnf.boundary_exactness"],
        "atlas/atlas_claim_ledger.md" => &["obl.1nf.set_semantics_and_domain_admissibility", "ext.bqnf.witnessed_difference"],
        _ => &[],
    }
}

fn obl_suffixes(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i + 4 <= bytes.len() {
        if bytes[i..].starts_with(b"obl.") {
            let before_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if before_ok {
                let mut j = i + 4;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_' || bytes[j] == b'.') { j += 1; }
                let mut end = j;
                while end > i + 4 && bytes[end - 1] == b'.' { end -= 1; }
                if end > i + 4 { out.push(text[i + 4..end].to_string()); }
                i = j;
                continue;
            }
        }
        i += 1;
    }
    out
}

#[test]
fn test_m7_atlas_reading_adds_no_node() {
    let paths = m7_paths();
    let pins = inventory();
    let rows = receipt_rows("| atlas/");
    assert_eq!(rows.len(), 16, "m7 receipt must have one row for each atlas path");
    assert_eq!(receipt_rows("| normal_forms/nf.classical.").len(), 42);
    assert_eq!(receipt_rows("| normal_forms/nf.epistemic.").len(), 42);
    assert_eq!(receipt_rows("| normal_forms/nf.derivation.").len(), 30);
    assert_eq!(receipt_rows("| normal_forms/nf.physics.").len(), 63);
    let expect_paths: std::collections::BTreeSet<String> = paths.iter().cloned().collect();
    let got_paths: std::collections::BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got_paths, expect_paths, "m7 receipt paths");
    assert_eq!(pins.len(), 16, "atlas inventory");
    let mut seen = std::collections::BTreeSet::new();
    let dag = parsed("dag/derivation_dag.json");
    let dag_ids: std::collections::BTreeSet<&str> = dag.g("nodes").items().iter().filter_map(|n| n.g("id").as_str()).collect();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        let expect = EXPECT.iter().find(|e| e.path == row.path).unwrap_or_else(|| panic!("no expect for {}", row.path));
        let (sha, commit) = pins.get(&row.path).unwrap_or_else(|| panic!("inventory missing {}", row.path));
        assert_eq!(&row.sha, sha, "{}", row.path);
        assert_eq!(&row.commit, commit, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert_eq!(row.claim, expect.claim, "{}", row.path);
        assert_eq!(row.node, expect.node, "{}", row.path);
        assert!(row.claim.contains("does not pin an open obligation that m1 through m6 left unrecorded"), "{}", row.path);
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        assert!(restates(&row.claim).is_none(), "{} claim restates {}", row.path, restates(&row.claim).unwrap_or(""));
        for neighbour in ["DER-47", "DER-55", "DER-155", "DER-192", "TFQ-0546"] {
            assert!(!row.claim.contains(neighbour) && !row.node.contains(neighbour), "{} names {neighbour}", row.path);
        }
        assert!(!row.node.contains("OWE-3540") && !row.node.contains("OWE-3541"), "{}", row.path);
        assert!(!row.node.contains("DER-102"), "{} node column names DER-102", row.path);
        let bytes = blob_at(&row.commit, &row.path);
        assert_eq!(sha256_hex(&bytes), row.sha, "{} hash drifted from the receipt", row.path);
        if row.node == "none" {
            assert!(!row.node.contains(','), "{}", row.path);
        } else {
            for id in row.node.split(", ") {
                assert!(dag_ids.contains(id), "{id} on {} is not a live node", row.path);
                assert!(!in_m7_block(id), "{id} is inside the empty m7 block");
                assert!(claim_covers(&row.path, &row.claim, id), "{} claim misses {id}", row.path);
            }
        }
        if row.path.ends_with(".gitkeep") {
            assert!(bytes.is_empty(), "{}", row.path);
            assert!(row.claim.contains("The file is empty."), "{}", row.path);
        } else {
            let src = String::from_utf8(bytes.clone()).unwrap_or_else(|_| panic!("{} is not utf-8", row.path));
            for needle in needles(&row.path) { assert!(src.contains(needle), "{} missing {needle}", row.path); }
            for suffix in obl_suffixes(&src) {
                let known = PRIOR_OBL.contains(&suffix.as_str()) || suffix == KNOWN_EXTRA;
                assert!(known, "{} names an obligation token left unrecorded: {suffix}", row.path);
            }
        }
    }
    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py"]);
    assert!(added.is_empty(), "a Python file was added under the worktree: {added:?}");
    let untracked = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.is_empty(), "an untracked Python file was added under the worktree: {untracked:?}");
    let mut new_ids: Vec<&str> = dag.g("nodes").items().iter().filter_map(|n| n.g("id").as_str()).filter(|id| in_m7_block(id)).collect();
    new_ids.sort();
    for node in dag.g("nodes").items() {
        let id = node.g("id").as_str().unwrap_or("");
        if !in_m7_block(id) { continue; }
        let title = node.g("title").as_str().unwrap_or("");
        let statement = node.g("statement").as_str().unwrap_or("");
        assert!(restates(title).is_none() && restates(statement).is_none(), "{id} repeats an obligation already given an id in m1 through m6");
    }
    assert!(new_ids.is_empty(), "m7 block must stay empty when no paper pins an obligation left unrecorded: {new_ids:?}");
    let spine = parsed("dag/codex_spine.json");
    for (key, _) in spine.g("assignments").members() { assert!(!in_m7_block(key), "spine assignment {key}"); }
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(!ledger.contains("OWE-765"), "ledger must not gain an m7 claim row");
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let section = atlas.split("### Atlas reading record").nth(1).expect("atlas passage");
    let section = section.split("\n### ").next().unwrap();
    assert!(section.contains("adds no node"));
    assert!(section.contains("OWE-7650 through OWE-7699"));
    assert!(section.contains("does not pin an open obligation"));
    assert!(section.contains("preexisting/atlas.md"));
    assert!(section.contains("No Lean module is built on this branch."));
    assert!(section.contains("dag/derivations/10_snf_retirement/m7_atlas_reading.md"));
    assert!(forbidden_term(section).is_none(), "atlas passage hits {:?}", forbidden_term(section));
    let note = Source::repo().read_text(NOTE).unwrap();
    for phrase in [
        "adds no node",
        BASE,
        "OWE-7650 through OWE-7699",
        "DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours.",
        "None of these receipt rows names them.",
        "B-INTAKE",
        "B-GEO",
        "B-PHYS",
        "R1 through R7",
        "six headings in preexisting/atlas.md stay without a node",
        "No Lean module is built on this branch.",
        "were not copied",
        "DER-102 states pointed initiality",
        "links to DER-01",
        "RUST-01",
        "O4-01",
        "O6-1",
        "residual zero",
        "declared-face nilpotence as a separate checked theorem",
        "grouped integer sum agreement",
        "the checker row",
        "frozen comparison",
        "simulator replay",
        "no ledger row carries the earlier branch sentence",
    ] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for row in &rows { assert!(note.contains(&row.path), "note misses {}", row.path); }
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let header = Source::repo().read_text(RECEIPT).unwrap();
    assert!(header.contains("The package tooling is m6."));
    assert!(header.contains("The atlas reading record is m7."));
}
