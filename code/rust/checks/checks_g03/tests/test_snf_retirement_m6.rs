//! Milestone m6: normal-form package tooling around the contract triples.
//! No module pins an open obligation that m1 through m5 left unrecorded, so
//! this file has no per-id test. It fails when a tooling receipt is missing,
//! when a new id restates an earlier obligation, or when a Python file was added.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::path::PathBuf;
use std::process::Command;

const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const NOTE: &str = "dag/derivations/10_snf_retirement/m6_package_tooling.md";
const INVENTORY: &str = "dag/derivations/10_snf_retirement/inventory/normal_forms.tsv";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";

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
    assert!(
        sibling.join(".git").exists(),
        "pinned source repo is not beside the worktree at {}",
        sibling.display()
    );
    sibling
}

fn blob_at(commit: &str, path: &str) -> Vec<u8> {
    let repo = source_repo();
    let spec = format!("{commit}:{path}");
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

fn git_lines(args: &[&str]) -> Vec<String> {
    let root = Source::repo().root().to_path_buf();
    let out = Command::new("git")
        .arg("-C")
        .arg(&root)
        .args(args)
        .output()
        .unwrap_or_else(|err| panic!("git could not start: {err}"));
    assert!(
        out.status.success(),
        "git {} failed: {}",
        args.join(" "),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .expect("git output is utf-8")
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(str::to_string)
        .collect()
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

fn receipt_rows() -> Vec<Row> {
    let text = Source::repo().read_text(RECEIPT).unwrap();
    let mut rows = Vec::new();
    for line in text.lines() {
        if !line.starts_with("| normal_forms/") {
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

fn m6_paths() -> Vec<String> {
    let plan = Source::repo().read_text("dag/derivations/10_snf_retirement/PLAN.md").unwrap();
    let start = plan.find("## m6 Normal-form package tooling").expect("m6 heading");
    let rest = &plan[start..];
    let end = rest.find("## m7 ").expect("m7 heading");
    let section = &rest[..end];
    let mut paths = Vec::new();
    for token in section.split('`') {
        if token.starts_with("normal_forms/") {
            paths.push(token.to_string());
        }
    }
    assert_eq!(paths.len(), 96, "m6 plan path count");
    paths
}

fn inventory() -> std::collections::BTreeMap<String, (String, String)> {
    let text = Source::repo().read_text(INVENTORY).unwrap();
    let mut out = std::collections::BTreeMap::new();
    for line in text.lines() {
        let line = line.trim_end_matches('\r');
        if line.is_empty() || line.starts_with("path") {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        assert!(cols.len() >= 3, "inventory row {line}");
        out.insert(cols[0].to_string(), (cols[1].to_string(), cols[2].to_string()));
    }
    out
}

fn kind_of(path: &str) -> &'static str {
    if path.ends_with(".svg") || path.ends_with(".jpg") {
        "diagram"
    } else if path.starts_with("normal_forms/data/") && path.ends_with(".json") {
        "fixture"
    } else if path.ends_with(".py") {
        "adapter"
    } else if path.ends_with(".yaml")
        || path.ends_with(".sql")
        || path == "normal_forms/llm_turn_v1.schema.json"
        || path == "normal_forms/loss_ledgers.md"
    {
        "schema"
    } else if path.ends_with(".md") {
        "adapter"
    } else {
        panic!("no kind for {path}");
    }
}

fn expected_claim(path: &str) -> String {
    match path {
        "normal_forms/bqnf/bqnf_fsign_contract.yaml" => "The file is a schema copy of nf.physics.bqnf_fsign. That contract has no proof_obligations key, so this file does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/loss_ledgers.md" => "The file is a schema note for an append-only loss record. The evidence loss-ledger contract has an empty proof_obligations list, so this file does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/ir_kernel.py" => "The file is an adapter for the witness micro-kernel. Its checks sit on obligations already recorded in m1 through m5, so this file does not pin an open obligation that those milestones left unrecorded.".to_string(),
        "normal_forms/ir_subsumption.py" => "The file is an adapter for a refinement order over contracts already recorded in m1 through m5. It does not pin an open obligation that those milestones left unrecorded.".to_string(),
        "normal_forms/bqnf_repair.py" | "normal_forms/bqnf_extrema.py" | "normal_forms/domain/bqnf_validator.py" => "The file is an adapter for boundary-quotient repair already recorded in m5. It does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/schema_totality.py" => "The file is an adapter for schema totality already recorded in m5. It does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/_golden_nfs/normal_form_definitions.yaml" | "normal_forms/_golden_nfs/standard.yaml" => "The file is a schema for the four-pillar profile. It does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/_golden_nfs/naming_rule.yaml" => "The file is a schema for the triple name pattern. It does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/contract_catalog.md" => "The file is an adapter index of contract pages. It does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/README.md" => "The file is an adapter note for the package layout. It does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/_golden_nfs/normal_form_contract_schema.yaml" => "The file is a schema. Its proof_obligations entry types a list and does not declare an open obligation that m1 through m5 left unrecorded.".to_string(),
        "normal_forms/_golden_nfs/normal_form_contract_schema.py"
        | "normal_forms/contract_model.py"
        | "normal_forms/domain/contracts.py"
        | "normal_forms/nf_contract_parser.py" => "The file is an adapter that names the proof_obligations field of the contract schema. It does not pin an open obligation that m1 through m5 left unrecorded.".to_string(),
        _ => {
            let kind = kind_of(path);
            let article = if kind == "adapter" { "an" } else { "a" };
            format!("The file is {article} {kind}. It does not pin an open obligation that m1 through m5 left unrecorded.")
        }
    }
}

fn in_m6_block(id: &str) -> bool {
    id.strip_prefix("OWE-")
        .and_then(|n| n.parse::<u32>().ok())
        .is_some_and(|n| (7600..=7649).contains(&n))
}

fn restates(text: &str) -> Option<&'static str> {
    PRIOR_OBL.iter().copied().find(|obl| text.contains(obl))
}

#[test]
fn test_m6_tooling_receipts_do_not_restate_or_add_python() {
    let paths = m6_paths();
    let pins = inventory();
    let rows = receipt_rows();
    let m6: Vec<&Row> = rows.iter().filter(|r| paths.iter().any(|p| p == &r.path)).collect();
    assert_eq!(m6.len(), 96, "m6 receipt must have one row for each tooling path");
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.classical.")).count(), 42);
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.epistemic.")).count(), 42);
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.derivation.")).count(), 30);
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.physics.")).count(), 63);
    let mut seen = std::collections::BTreeSet::new();
    for row in &m6 {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        let (sha, commit) = pins.get(&row.path).unwrap_or_else(|| panic!("inventory missing {}", row.path));
        assert_eq!(&row.sha, sha, "{}", row.path);
        assert_eq!(&row.commit, commit, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert_eq!(row.node, "none", "{} was given an id", row.path);
        assert_eq!(row.claim, expected_claim(&row.path), "{}", row.path);
        assert!(row.claim.contains(kind_of(&row.path)), "{}", row.path);
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        assert!(restates(&row.claim).is_none(), "{} claim restates {}", row.path, restates(&row.claim).unwrap_or(""));
        assert!(!row.claim.contains('|'), "{}", row.path);
        let bytes = blob_at(&row.commit, &row.path);
        assert_eq!(sha256_hex(&bytes), row.sha, "{} hash drifted from the receipt", row.path);
        let declares = bytes.split(|b| *b == b'\n').any(|line| {
            let line = line.strip_suffix(b"\r").unwrap_or(line);
            line == b"proof_obligations:" || line == b"proof_obligations: []"
        });
        assert!(!declares, "{} declares a top-level proof_obligations list; allocate the next id in OWE-7600 through OWE-7649", row.path);
        if row.path.ends_with(".py") {
            assert!(
                !Source::repo().root().join(&row.path).exists(),
                "Python source was copied into the worktree at {}",
                row.path
            );
        }
    }
    let got: std::collections::BTreeSet<String> = m6.iter().map(|r| r.path.clone()).collect();
    let expect: std::collections::BTreeSet<String> = paths.iter().cloned().collect();
    assert_eq!(got, expect, "m6 receipt paths");

    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", BASE, "--", "*.py"]);
    assert!(added.is_empty(), "a Python file was added under the worktree: {added:?}");
    let untracked = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.is_empty(), "an untracked Python file was added under the worktree: {untracked:?}");

    let dag = parsed("dag/derivation_dag.json");
    let new_ids: Vec<&str> = dag
        .g("nodes")
        .items()
        .iter()
        .filter_map(|n| n.g("id").as_str())
        .filter(|id| in_m6_block(id))
        .collect();
    assert!(
        new_ids.is_empty(),
        "m6 block must stay empty when no file pins an obligation m1 through m5 left unrecorded: {new_ids:?}"
    );
    for node in dag.g("nodes").items() {
        let id = node.g("id").as_str().unwrap_or("");
        if !in_m6_block(id) {
            continue;
        }
        let title = node.g("title").as_str().unwrap_or("");
        let statement = node.g("statement").as_str().unwrap_or("");
        assert!(restates(title).is_none() && restates(statement).is_none(), "{id} restates an m1 through m5 obligation");
    }
    let spine = parsed("dag/codex_spine.json");
    for (key, _) in spine.g("assignments").members() {
        assert!(!in_m6_block(key), "spine assignment {key}");
    }
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(!ledger.contains("OWE-76"), "ledger must not gain an m6 claim row when no obligation is pinned");
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let heading = "### Normal-form package tooling";
    let section = atlas.split(heading).nth(1).expect("atlas passage");
    let section = section.split("\n### ").next().unwrap();
    assert!(section.contains("does not pin an open obligation"));
    assert!(section.contains("OWE-7600 through OWE-7649"));
    assert!(section.contains("dag/derivations/10_snf_retirement/m6_package_tooling.md"));
    assert!(forbidden_term(section).is_none(), "atlas passage hits {:?}", forbidden_term(section));
    let note = Source::repo().read_text(NOTE).unwrap();
    assert!(note.contains("adds no node"));
    assert!(note.contains(BASE));
    assert!(note.contains("OWE-7600 through OWE-7649"));
    assert!(note.contains("schema, a diagram, a fixture, or an adapter"));
    assert!(note.contains("nf.physics.bqnf_fsign"));
    assert!(note.contains("empty proof_obligations list"));
    assert!(note.contains("refinement order"));
    assert!(note.contains("were not copied"));
    assert!(note.contains("DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours."));
    assert!(note.contains("B-INTAKE"));
    assert!(note.contains("B-GEO"));
    assert!(note.contains("B-PHYS"));
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let header = Source::repo().read_text(RECEIPT).unwrap();
    assert!(header.contains("The package tooling is m6."));
}
