//! Milestone m8: source derivation corpus and BQNF records.
//! Open records in these files are already owned by m1 through m7.
//! Checked-slice Lean records are owned by m9. The checker row is owned by m10.
//! Archived comparisons and wording notes stay at none.
//! This file fails when a corpus or receipt path lacks a row, or when this
//! milestone allocates an id for an obligation owned by m1 through m7, m9, or m10.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::path::PathBuf;
use std::process::Command;

const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const NOTE: &str = "dag/derivations/10_snf_retirement/m8_source_corpus.md";
const INVENTORY: &str = "dag/derivations/10_snf_retirement/inventory/dag.tsv";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";
const SENTENCE: &str = "does not pin an open obligation that m1 through m7 left unrecorded";

const LATER_OWNED: [&str; 14] = [
    "bqnf.repair_residual_zero",
    "bqnf.circulation_of_coboundary",
    "bqnf.nonzero_circulation_obstruction",
    "bqnf.d1_d0",
    "bqnf.sum_update_agrees_with_recompute",
    "bqnf.d1_d0_does_not_determine_group_sum",
    "residual_zero_of_exact",
    "circulation_of_coboundary",
    "nonzero_circulation_rules_out_potential",
    "d1_d0_of_declared_face",
    "insert_agrees_with_recomputed_group_sum",
    "d1_d0_does_not_determine_group_sum",
    "distinct_of_witnessed_difference",
    "bqnf.rust_exactness_checker",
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

fn parsed_text(text: &str, what: &str) -> J {
    J::parse(text).unwrap_or_else(|err| panic!("{what} json: {err}"))
}

fn parsed(rel: &str) -> J {
    parsed_text(&Source::repo().read_text(rel).expect(rel), rel)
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

fn m8_paths() -> Vec<String> {
    let plan = Source::repo().read_text("dag/derivations/10_snf_retirement/PLAN.md").unwrap();
    let start = plan.find("## m8 ").expect("m8 heading");
    let rest = &plan[start..];
    let end = rest.find("## m9 ").expect("m9 heading");
    let section = &rest[..end];
    let mut paths = Vec::new();
    for token in section.split('`') {
        if token.starts_with("dag/") { paths.push(token.to_string()); }
    }
    assert_eq!(paths.len(), 22, "m8 plan path count");
    paths
}

fn in_m8_block(id: &str) -> bool {
    id.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (7700..=7749).contains(&n))
}

fn owned_suffixes() -> Vec<&'static str> {
    let mut out = vec![
        "bqnf.boundary_exactness",
        "bqnf.boundary_repair_soundness",
        "bqnf.obligation.boundary_exactness",
        "bqnf.obligation.boundary_repair_soundness",
    ];
    for path in [
        "dag/derivations/corpus/01-classical/nodes.json",
        "dag/derivations/corpus/02-change/nodes.json",
        "dag/derivations/corpus/03-observation/nodes.json",
        "dag/derivations/corpus/04-evidence/nodes.json",
        "dag/derivations/corpus/05-adjunct/nodes.json",
        "dag/derivations/corpus/05-derivation/nodes.json",
        "dag/derivations/corpus/05-measure/nodes.json",
        "dag/derivations/corpus/06-representation/nodes.json",
        "dag/derivations/corpus/08-physics-rest/nodes.json",
    ] {
        for (obl, _) in opens(path) {
            out.push(obl.strip_prefix("obl.").unwrap());
        }
    }
    out
}

fn restates(text: &str) -> Option<&'static str> {
    owned_suffixes().into_iter().find(|obl| text.contains(obl))
}

fn later_owned(text: &str) -> Option<&'static str> {
    LATER_OWNED.iter().copied().find(|obl| token_at(text, obl))
}

fn token_at(text: &str, needle: &str) -> bool {
    let bytes = text.as_bytes();
    let needle = needle.as_bytes();
    let mut i = 0;
    while i + needle.len() <= bytes.len() {
        if bytes[i..].starts_with(needle) {
            let before_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_' || bytes[i - 1] == b'.');
            let end = i + needle.len();
            let after_ok = end == bytes.len() || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
            if before_ok && after_ok { return true; }
        }
        i += 1;
    }
    false
}
fn node_of(path: &str) -> &'static str {
    match path {
        "dag/derivation_dag.json" => "OWE-7325, OWE-7326, DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548",
        "dag/derivations/bqnf/counterexamples.json" => "OWE-4547, OWE-3389",
        "dag/derivations/bqnf/fixtures/cochain_cases.json" | "dag/derivations/bqnf/fixtures/simulator_cases.json" | "dag/derivations/bqnf/receipts/frozen_python_rust_v1.json" | "dag/derivations/bqnf/receipts/python_simulator.json" | "dag/derivations/bqnf/receipts/rust_checker.json" | "dag/derivations/corpus/07-physics-cdt/nodes.json" | "dag/derivations/corpus/09-docs/nodes.json" | "dag/derivations/corpus/10-web-overnight/nodes.json" => "none",
        "dag/derivations/bqnf/lean_signatures.json" | "dag/derivations/bqnf/receipts/lean_build.json" => "DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548",
        "dag/derivations/bqnf/obligation_map.json" => "OWE-7325, OWE-7326",
        "dag/derivations/corpus/01-classical/nodes.json" => "OWE-7000, OWE-7001, OWE-7002, OWE-7003, OWE-7004, OWE-7005, OWE-7006, OWE-7007, OWE-7008, OWE-7009, OWE-7010",
        "dag/derivations/corpus/02-change/nodes.json" => "OWE-7300, OWE-7301, OWE-7302, OWE-7303, OWE-7304",
        "dag/derivations/corpus/03-observation/nodes.json" => "OWE-7305, OWE-7050",
        "dag/derivations/corpus/04-evidence/nodes.json" => "OWE-7306, OWE-7307, OWE-7308",
        "dag/derivations/corpus/05-adjunct/nodes.json" => "OWE-7322, OWE-7323, OWE-7324",
        "dag/derivations/corpus/05-derivation/nodes.json" => "OWE-7100, OWE-7101, OWE-7102, OWE-7103, OWE-7104, OWE-7105, OWE-7106, OWE-7107, OWE-7108, OWE-7109, OWE-7110, OWE-7111, OWE-7112, OWE-7113, OWE-7114",
        "dag/derivations/corpus/05-measure/nodes.json" => "OWE-7115, OWE-7116, OWE-7117, OWE-7118, OWE-7119, OWE-7120, OWE-7121, OWE-7122",
        "dag/derivations/corpus/06-representation/nodes.json" => "OWE-7309, OWE-7310, OWE-7311, OWE-7312, OWE-7313, OWE-7314, OWE-7315, OWE-7316, OWE-7317",
        "dag/derivations/corpus/08-physics-rest/nodes.json" => "OWE-7318, OWE-7319, OWE-7320, OWE-7321",
        _ => panic!("no node column for {path}"),
    }
}

fn opens(path: &str) -> &'static [(&'static str, &'static str)] {
    match path {
        "dag/derivations/corpus/01-classical/nodes.json" => &[
            ("obl.1nf.set_semantics_and_domain_admissibility", "OWE-7000"),
            ("obl.2nf.partial_dependency_elimination", "OWE-7001"),
            ("obl.3nf.zaniolo_membership", "OWE-7002"),
            ("obl.4nf.fagin_multivalued_dependency_theorem", "OWE-7003"),
            ("obl.5nf.fagin_project_join_theorem", "OWE-7004"),
            ("obl.6nf.trivial_jd_characterization", "OWE-7005"),
            ("obl.bcnf.functional_dependency_superkey_condition", "OWE-7006"),
            ("obl.dknf.fagin_ultimate_normal_form", "OWE-7007"),
            ("obl.eknf.subsumption_of_3nf", "OWE-7008"),
            ("obl.etnf.between_4nf_and_5nf", "OWE-7009"),
            ("obl.nf2.nest_unnest_algebraic_isomorphism", "OWE-7010"),
        ],
        "dag/derivations/corpus/02-change/nodes.json" => &[
            ("obl.gbqnf.stokes_nilpotence_identity", "OWE-7300"),
            ("obl.gbqnf.coboundary_repair_soundness", "OWE-7301"),
            ("obl.mssn.bqnf.nilpotence", "OWE-7302"),
            ("obl.mssn.bqnf.exactness_solvability", "OWE-7303"),
            ("obl.mssn.bqnf.receipt_unverified_firewall", "OWE-7304"),
        ],
        "dag/derivations/corpus/03-observation/nodes.json" => &[
            ("obl.eqnf.claim_hygiene_invariant", "OWE-7305"),
            ("obl.narnf.boxed_law_two", "OWE-7050"),
        ],
        "dag/derivations/corpus/04-evidence/nodes.json" => &[
            ("obl.efnf.permission_soundness_precondition", "OWE-7306"),
            ("obl.efnf.typed_commutation_square", "OWE-7307"),
            ("obl.sql_totality.semantic_nf4_nf5_nf6", "OWE-7308"),
        ],
        "dag/derivations/corpus/05-adjunct/nodes.json" => &[
            ("obl.wdnf.support_size_floor", "OWE-7322"),
            ("obl.pfnf.base_retraction_invariance", "OWE-7323"),
            ("obl.bridge.lossless_relvar_encoding", "OWE-7324"),
        ],
        "dag/derivations/corpus/05-derivation/nodes.json" => &[
            ("obl.aonf.two_rule_at_an_active_obstruction", "OWE-7100"),
            ("obl.aonf.proposal_is_not_execution", "OWE-7101"),
            ("obl.aonf.extension_resolves", "OWE-7102"),
            ("obl.aonf.refusal_inert_terminal_absorbing", "OWE-7103"),
            ("obl.aonf.station_order_is_supplied_not_derived", "OWE-7104"),
            ("obl.apnf.indist_equivalence_theorem", "OWE-7105"),
            ("obl.apnf.minimal_countermodel_exhaustion", "OWE-7106"),
            ("obl.obnf.identification_always_collides", "OWE-7107"),
            ("obl.obnf.collision_becomes_obstruction_under_irreflexivity", "OWE-7108"),
            ("obl.pdnf.irreflexivity_forces_distinctness", "OWE-7109"),
            ("obl.pdnf.no_witness_on_subsingleton", "OWE-7110"),
            ("obl.pdnf.two_element_realization_classification", "OWE-7111"),
            ("obl.pdnf.horn_axiom_lattice_classification", "OWE-7112"),
            ("obl.pdnf.morphism_class_initiality", "OWE-7113"),
            ("obl.pdnf.proof_relevant_witness_types", "OWE-7114"),
        ],
        "dag/derivations/corpus/05-measure/nodes.json" => &[
            ("obl.rpnf.replay_is_deterministic", "OWE-7115"),
            ("obl.rpnf.presentation_is_not_admission", "OWE-7116"),
            ("obl.rpnf.reading_of_admission_unresolved", "OWE-7117"),
            ("obl.scnf.first_separation_costs_two_items", "OWE-7118"),
            ("obl.scnf.item_count_measure_admits_tied_minimizers", "OWE-7119"),
            ("obl.scnf.lexicographic_measure_is_unique_up_to_isomorphism", "OWE-7120"),
            ("obl.scnf.measures_are_declared_not_derived", "OWE-7121"),
            ("obl.sernf.split_retraction_identity", "OWE-7122"),
        ],
        "dag/derivations/corpus/06-representation/nodes.json" => &[
            ("obl.tsnf.boundary_nilpotence_identity", "OWE-7309"),
            ("obl.tsnf.euler_poincare_invariance", "OWE-7310"),
            ("obl.ascnf.sheaf_gluing_exactness", "OWE-7311"),
            ("obl.bssnf.holonomy_soundness", "OWE-7312"),
            ("obl.micnf.involution_cancellation_soundness", "OWE-7313"),
            ("obl.mssn.split_extension_retraction", "OWE-7314"),
            ("obl.mssn.rent_rule_diagonal_avoidance", "OWE-7315"),
            ("obl.mssn.syntactic_firewall_soundness", "OWE-7316"),
            ("obl.mssn.radical_void_container_refusal", "OWE-7317"),
        ],
        "dag/derivations/corpus/08-physics-rest/nodes.json" => &[
            ("obl.henf.exterior_authority_soundness", "OWE-7318"),
            ("obl.lrbnf.finite_locality_bound", "OWE-7319"),
            ("obl.zfnf.zero_float_optimality", "OWE-7320"),
            ("obl.nf.experimental.7nf", "OWE-7321"),
        ],
        _ => &[],
    }
}

fn index_home(id: &str) -> &'static str {
    match id {
        "bqnf.repair_residual_zero" | "bqnf.circulation_of_coboundary" | "bqnf.nonzero_circulation_obstruction" | "bqnf.d1_d0" | "bqnf.sum_update_agrees_with_recompute" | "bqnf.d1_d0_does_not_determine_group_sum" => "m9",
        "bqnf.rust_exactness_checker" => "m10",
        "bqnf.simulator_replay" | "evidence.frozen_python_rust_v1" | "src.disagreement.bigquery_wording" => "none",
        "bqnf.obligation.boundary_exactness" => "OWE-7325",
        "bqnf.obligation.boundary_repair_soundness" => "OWE-7326",
        "ext.bqnf.witnessed_difference" => "DER-01",
        "ext.bqnf.d1_d0_cancellation" | "ext.bqnf.repair_laws" => "OWE-4546",
        "ext.bqnf.circulation_obstruction" => "OWE-3387",
        "ext.bqnf.scalar_mean_insufficiency" => "OWE-3389",
        "ext.bqnf.sum_count_examples" => "OWE-3388",
        "ext.bqnf.route_examples" => "route",
        _ => "",
    }
}

fn expect_home(claim: &str, node: &str, id: &str) {
    let home = index_home(id);
    assert!(!home.is_empty(), "unclassified index record {id}");
    match home {
        "m9" => assert!(claim.contains("m9"), "{id} must stay with m9"),
        "m10" => assert!(claim.contains("m10") && claim.contains(id), "{id} must stay with m10"),
        "none" => {
            assert!(claim.contains(id), "claim misses {id}");
            assert!(claim.contains("none") || claim.contains("not a node") || claim.contains("wording"), "{id} needs a none reason");
        }
        "route" => assert!(node.contains("OWE-4547") || node.contains("OWE-4548"), "{id} links"),
        owe => assert!(node.split(", ").any(|part| part == owe), "{id} must link to {owe} in [{node}]"),
    }
}

fn prose_reason(claim: &str, id: &str) {
    assert!(claim.contains(id), "claim misses prose record {id}");
    assert!(claim.contains("none") || claim.contains("not a node") || claim.contains("wording"), "{id} needs a none reason");
}
#[test]
fn test_m8_source_corpus_adds_no_owned_id() {
    let paths = m8_paths();
    let pins = inventory();
    let rows = receipt_rows("| dag/");
    assert_eq!(rows.len(), 22, "m8 receipt must have one row for each corpus or receipt path");
    assert_eq!(receipt_rows("| normal_forms/nf.classical.").len(), 42);
    assert_eq!(receipt_rows("| normal_forms/nf.epistemic.").len(), 42);
    assert_eq!(receipt_rows("| normal_forms/nf.derivation.").len(), 30);
    assert_eq!(receipt_rows("| normal_forms/nf.physics.").len(), 63);
    assert_eq!(receipt_rows("| atlas/").len(), 16);
    let expect_paths: std::collections::BTreeSet<String> = paths.iter().cloned().collect();
    let got_paths: std::collections::BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got_paths, expect_paths, "m8 receipt paths");
    assert_eq!(pins.len(), 22, "dag inventory");
    let mut seen = std::collections::BTreeSet::new();
    let dag = parsed("dag/derivation_dag.json");
    let dag_ids: std::collections::BTreeSet<&str> = dag.g("nodes").items().iter().filter_map(|n| n.g("id").as_str()).collect();
    let owned = owned_suffixes();
    let mut open_seen = 0usize;
    let mut prose_seen = 0usize;
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        let (sha, commit) = pins.get(&row.path).unwrap_or_else(|| panic!("inventory missing {}", row.path));
        assert_eq!(&row.sha, sha, "{}", row.path);
        assert_eq!(&row.commit, commit, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert_eq!(row.node, node_of(&row.path), "{}", row.path);
        assert!(row.claim.contains(SENTENCE), "{}", row.path);
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        assert!(restates(&row.claim).is_none(), "{} claim restates {}", row.path, restates(&row.claim).unwrap_or(""));
        for neighbour in ["DER-47", "DER-55", "DER-155", "DER-192", "TFQ-0546"] {
            assert!(!row.claim.contains(neighbour) && !row.node.contains(neighbour), "{} names {neighbour}", row.path);
        }
        assert!(!row.node.contains("OWE-3540") && !row.node.contains("OWE-3541") && !row.node.contains("DER-102"), "{}", row.path);
        if row.node != "none" {
            for id in row.node.split(", ") {
                assert!(dag_ids.contains(id), "{id} on {} is not a live node", row.path);
                assert!(!in_m8_block(id), "{id} is inside the empty m8 block");
                assert!(row.claim.contains(id), "{} claim misses {id}", row.path);
            }
        }
        let bytes = blob_at(&row.commit, &row.path);
        assert_eq!(sha256_hex(&bytes), row.sha, "{} hash drifted from the receipt", row.path);
        let src = String::from_utf8(bytes).unwrap_or_else(|_| panic!("{} is not utf-8", row.path));
        let json = parsed_text(&src, &row.path);
        if row.path.contains("/corpus/") {
            let table = opens(&row.path);
            let mut expect_i = 0usize;
            for n in json.g("nodes").items() {
                let id = n.g("id").as_str().unwrap_or_else(|| panic!("id {}", row.path));
                match n.g("status").as_str().unwrap_or("") {
                    "OPEN" => {
                        assert!(expect_i < table.len(), "{} has an extra open record {id}", row.path);
                        assert_eq!(table[expect_i].0, id, "{}", row.path);
                        assert!(row.node.split(", ").any(|part| part == table[expect_i].1));
                        assert!(owned.iter().any(|obl| id.ends_with(obl)), "{id} is not an obligation already owned");
                        expect_i += 1;
                        open_seen += 1;
                    }
                    "PROSE_ONLY" => {
                        assert!(id.starts_with("src."), "{id}");
                        prose_reason(&row.claim, id);
                        prose_seen += 1;
                    }
                    other => panic!("{} record {id} has status {other}", row.path),
                }
            }
            assert_eq!(expect_i, table.len(), "{} did not list every indexed node", row.path);
        }
    }
    assert_eq!(open_seen, 60, "corpus open records");
    assert_eq!(prose_seen, 42, "corpus prose records");
    let by_path: std::collections::BTreeMap<&str, &Row> = rows.iter().map(|r| (r.path.as_str(), r)).collect();
    let index_row = by_path["dag/derivation_dag.json"];
    let index_json = parsed_text(&String::from_utf8(blob_at(&index_row.commit, &index_row.path)).unwrap(), "index");
    let mut index_ids = Vec::new();
    for n in index_json.g("nodes").items() {
        let id = n.g("id").as_str().unwrap();
        index_ids.push(id.to_string());
        expect_home(&index_row.claim, &index_row.node, id);
    }
    assert_eq!(index_ids.len(), 19, "index node count");
    assert_eq!(index_json.g("corpus_nodes").items().len(), 12, "twelve corpus slices");
    let map_row = by_path["dag/derivations/bqnf/obligation_map.json"];
    let map_json = parsed_text(&String::from_utf8(blob_at(&map_row.commit, &map_row.path)).unwrap(), "map");
    let mut map_ids = Vec::new();
    for item in map_json.g("obligations").items() {
        let id = item.g("claim_id").as_str().unwrap();
        map_ids.push(id.to_string());
        expect_home(&map_row.claim, &map_row.node, id);
        assert!(matches!(item.g("discharged"), J::Bool(false)), "{id} discharged flag");
    }
    assert_eq!(map_ids, vec!["bqnf.obligation.boundary_exactness".to_string(), "bqnf.obligation.boundary_repair_soundness".to_string()]);
    expect_home(&map_row.claim, &map_row.node, map_json.g("source_disagreement").g("claim_id").as_str().unwrap());
    let sig_row = by_path["dag/derivations/bqnf/lean_signatures.json"];
    let sig_json = parsed_text(&String::from_utf8(blob_at(&sig_row.commit, &sig_row.path)).unwrap(), "sig");
    let mut sig_claims = std::collections::BTreeSet::new();
    for module in sig_json.g("modules").items() {
        for decl in module.g("declarations").items() {
            sig_claims.insert(decl.g("claim").as_str().unwrap().to_string());
        }
    }
    for id in &sig_claims { expect_home(&sig_row.claim, &sig_row.node, id); }
    assert!(sig_json.g("toolchain").as_str().unwrap_or("").contains("v4.35.0"));
    let build_row = by_path["dag/derivations/bqnf/receipts/lean_build.json"];
    let build_json = parsed_text(&String::from_utf8(blob_at(&build_row.commit, &build_row.path)).unwrap(), "build");
    assert!(build_json.g("toolchain").as_str().unwrap_or("").contains("v4.35.0"));
    assert_eq!(build_json.g("result").as_str(), Some("pass"));
    for (name, _) in build_json.g("axioms").members() {
        assert!(name.starts_with("Atlas.Bqnf.") || name.starts_with("ResearchPrograms.NormalForms.BQNF."), "{name}");
    }
    assert!(build_row.claim.contains("m9") && build_row.claim.contains("worktree pin"));
    let cx_row = by_path["dag/derivations/bqnf/counterexamples.json"];
    let cx_json = parsed_text(&String::from_utf8(blob_at(&cx_row.commit, &cx_row.path)).unwrap(), "cx");
    assert_eq!(cx_json.g("items").items().len(), 6);
    for item in cx_json.g("items").items() { expect_home(&cx_row.claim, &cx_row.node, item.g("claim").as_str().unwrap()); }
    let co_row = by_path["dag/derivations/bqnf/fixtures/cochain_cases.json"];
    let co_json = parsed_text(&String::from_utf8(blob_at(&co_row.commit, &co_row.path)).unwrap(), "co");
    let case_ids: Vec<&str> = co_json.g("cases").items().iter().map(|c| c.g("id").as_str().unwrap()).collect();
    assert_eq!(case_ids, vec!["zero_defect", "nonzero_exact_defect", "unfilled_cycle_nonzero_circulation", "filled_triangle_closure_violation", "disconnected_exact_components"]);
    assert!(co_row.claim.contains("m10") && co_row.node == "none");
    let sim_row = by_path["dag/derivations/bqnf/fixtures/simulator_cases.json"];
    let sim_json = parsed_text(&String::from_utf8(blob_at(&sim_row.commit, &sim_row.path)).unwrap(), "sim");
    assert!(sim_json.g("cases").items().iter().any(|c| c.g("id").as_str() == Some("missing_before_image_absent")));
    assert!(sim_row.claim.contains("bqnf.simulator_replay") && sim_row.node == "none");
    let rust_row = by_path["dag/derivations/bqnf/receipts/rust_checker.json"];
    let rust_json = parsed_text(&String::from_utf8(blob_at(&rust_row.commit, &rust_row.path)).unwrap(), "rust");
    assert_eq!(rust_json.g("result").as_str(), Some("pass"));
    assert!(rust_row.claim.contains("bqnf.rust_exactness_checker") && rust_row.node == "none");
    let py_row = by_path["dag/derivations/bqnf/receipts/python_simulator.json"];
    let py_json = parsed_text(&String::from_utf8(blob_at(&py_row.commit, &py_row.path)).unwrap(), "py");
    assert_eq!(py_json.g("result").as_str(), Some("not_replayed"));
    assert_eq!(py_row.node, "none");
    let fr_row = by_path["dag/derivations/bqnf/receipts/frozen_python_rust_v1.json"];
    let fr_json = parsed_text(&String::from_utf8(blob_at(&fr_row.commit, &fr_row.path)).unwrap(), "frozen");
    assert_eq!(fr_json.g("result").as_str(), Some("not_replayed"));
    assert_eq!(fr_json.g("cases").g("total").as_i64(), Some(249));
    assert_eq!(fr_row.node, "none");
    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py"]);
    assert!(added.is_empty(), "a Python file was added under the worktree: {added:?}");
    let untracked = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.is_empty(), "an untracked Python file was added under the worktree: {untracked:?}");
    let mut new_ids: Vec<&str> = dag.g("nodes").items().iter().filter_map(|n| n.g("id").as_str()).filter(|id| in_m8_block(id)).collect();
    new_ids.sort();
    for node in dag.g("nodes").items() {
        let id = node.g("id").as_str().unwrap_or("");
        if !in_m8_block(id) { continue; }
        let title = node.g("title").as_str().unwrap_or("");
        let statement = node.g("statement").as_str().unwrap_or("");
        assert!(restates(title).is_none() && restates(statement).is_none(), "{id} repeats an obligation already given an id in m1 through m7");
        assert!(later_owned(title).is_none() && later_owned(statement).is_none(), "{id} repeats an obligation owned by m9 or m10");
    }
    assert!(new_ids.is_empty(), "m8 block must stay empty when every open record is already owned: {new_ids:?}");
    let spine = parsed("dag/codex_spine.json");
    for (key, _) in spine.g("assignments").members() { assert!(!in_m8_block(key), "spine assignment {key}"); }
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(!ledger.contains("OWE-770"), "ledger must not gain an m8 claim row");
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let section = atlas.split("### Source derivation corpus and BQNF records").nth(1).expect("atlas passage");
    let section = section.split("\n### ").next().unwrap();
    for phrase in ["adds no node", "OWE-7700 through OWE-7749", "does not pin an open obligation", "OWE-7325", "OWE-7326", "m9", "m10", "does not import Python", "B-INTAKE", "B-GEO", "B-PHYS", "No Lean module is built on this branch.", "m8_source_corpus.md"] {
        assert!(section.contains(phrase), "atlas passage misses {phrase}");
    }
    assert!(forbidden_term(section).is_none(), "atlas passage hits {:?}", forbidden_term(section));
    let note = Source::repo().read_text(NOTE).unwrap();
    for phrase in ["adds no node", BASE, "OWE-7700 through OWE-7749", "DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours.", "None of these receipt rows names them.", "B-INTAKE", "B-GEO", "B-PHYS", "R1 through R7", "No Lean module is built on this branch.", "were not copied", "DER-102 states pointed initiality", "links to DER-01", "owned by m5", "OWE-7325", "OWE-7326", "owned by m9", "owned by m10", "bqnf.rust_exactness_checker", "bqnf.simulator_replay", "evidence.frozen_python_rust_v1", "src.disagreement.bigquery_wording", "does not import as Python", "src.derivation.plan_01_wdp_obnf", "src.derivation.plan_02_subsumption", "paths outside this inventory", "The corpus receipt lists every node id the file indexes.", "no ledger row carries the earlier branch sentence", "runs no Python"] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for row in &rows { assert!(note.contains(&row.path), "note misses {}", row.path); }
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let header = Source::repo().read_text(RECEIPT).unwrap();
    assert!(header.contains("The atlas reading record is m7."));
    assert!(header.contains("The source derivation corpus and BQNF records are m8."));
}
