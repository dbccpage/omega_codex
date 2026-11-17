//! Milestone m6: normal-form package tooling around the contract triples.
//! Three modules state open obligations that m1 through m5 do not record.
//! One test function per owed id. The receipt test fails when a tooling
//! receipt is missing, when a new id restates an earlier obligation, or
//! when a Python file was added.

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
const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";

const BRANCH_SENTENCE: &str = "A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.";

struct Spec {
    id: &'static str,
    code: &'static str,
    title: &'static str,
    statement: &'static str,
}

const SPECS: [Spec; 9] = [
    Spec {
        id: "OWE-7600",
        code: "SNF-M6-TOWER-ROUNDTRIP",
        title: "Open tower obligation on serialize after parse",
        statement: "The tower grammar module states Obligation #2: serialize composed after parse is the identity on the AST. The tower parser module states that serialize_packet(parse_packet(s)) == s for every valid wire string. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7601",
        code: "SNF-M6-TOWER-ONE-PACKET",
        title: "Open tower obligation on one outer packet",
        statement: "The tower grammar module states parsing law 1: a complete input is exactly one outer packet. The tower parser module states Parsing Law 1: exactly one complete outer packet, and trailing content after that packet is refused. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7602",
        code: "SNF-M6-TOWER-LAW5",
        title: "Open tower obligation on self-delimiting siblings",
        statement: "The tower grammar module states parsing law 5: siblings require no commas because every child is self-delimiting. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7603",
        code: "SNF-M6-TOWER-LAW6",
        title: "Open tower obligation on maximal prefix recognition",
        statement: "The tower grammar module states parsing law 6: the parser uses maximal recognition of the reserved prefix op<. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7604",
        code: "SNF-M6-WIRE-ASSOC",
        title: "Open wiring obligation on sequential associativity",
        statement: "The wiring module states sequential associativity: eval(seq(seq(A, B), C)) == eval(seq(A, seq(B, C))) == eval(seq(A, B, C)). The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7605",
        code: "SNF-M6-WIRE-JOIN",
        title: "Open wiring obligation on severity-join commutativity",
        statement: "The wiring module states commutativity of the terminal severity join and commutativity of counterexample and loss-chain merging in a parallel composition. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7606",
        code: "SNF-M6-WIRE-LOSS",
        title: "Open wiring obligation on loss-chain accumulation",
        statement: "The wiring module states Merkle loss-chain accumulation across multi-hop lossy projections, with each hop binding the previous head, the contract id, the erased attributes, and the ledger digest. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7607",
        code: "SNF-M6-WIRE-SHORT",
        title: "Open wiring obligation on fail-closed short-circuit",
        statement: "The wiring module states fail-closed short-circuiting in a sequential composition on the first blocking terminal among Recompute, Invalidate, Reject, and Refuse. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
    },
    Spec {
        id: "OWE-7608",
        code: "SNF-M6-WIRE-AUTH",
        title: "Open wiring obligation separating certification from authorization",
        statement: "The wiring module states that leaf, sequential, and parallel passes emit authorized false, and that only a guard pass whose verifier identity differs from the producer identity and whose outcome is authorized sets authorized true. certified_implies_authorized stays false. The declaration does not discharge the obligation. No Lean module on this branch states it. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.",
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

fn pinned_ids(path: &str) -> Option<&'static str> {
    match path {
        "normal_forms/tower/grammar.py" => Some("OWE-7600, OWE-7601, OWE-7602, OWE-7603"),
        "normal_forms/tower/parser.py" => Some("OWE-7600, OWE-7601"),
        "normal_forms/ir_wiring.py" => Some("OWE-7604, OWE-7605, OWE-7606, OWE-7607, OWE-7608"),
        _ => None,
    }
}

fn expected_claim(path: &str) -> String {
    match path {
        "normal_forms/tower/grammar.py" => "The tower grammar module states Obligation #2 and parsing laws 1, 5, and 6. Those open obligations are OWE-7600, OWE-7601, OWE-7602, and OWE-7603. They are not obligations already recorded in m1 through m5.".to_string(),
        "normal_forms/tower/parser.py" => "The tower parser module states Parsing Law 1, exactly one outer packet, and that serialize after parse equals the input on every valid wire string. Those open obligations are OWE-7600 and OWE-7601. They are not obligations already recorded in m1 through m5.".to_string(),
        "normal_forms/ir_wiring.py" => "The wiring module states sequential associativity, severity-join commutativity, Merkle loss-chain accumulation, fail-closed short-circuit, and that certification is not authorization. Those open obligations are OWE-7604, OWE-7605, OWE-7606, OWE-7607, and OWE-7608. They are not obligations already recorded in m1 through m5.".to_string(),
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
        let expect_node = pinned_ids(&row.path).unwrap_or("none");
        assert_eq!(row.node, expect_node, "{}", row.path);
        assert_eq!(row.claim, expected_claim(&row.path), "{}", row.path);
        if expect_node == "none" {
            assert!(row.claim.contains(kind_of(&row.path)), "{}", row.path);
        } else {
            for id in expect_node.split(", ") {
                assert!(row.claim.contains(id), "{} claim misses {id}", row.path);
            }
        }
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

    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py"]);
    assert!(added.is_empty(), "a Python file was added under the worktree: {added:?}");
    let untracked = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.is_empty(), "an untracked Python file was added under the worktree: {untracked:?}");

    let dag = parsed("dag/derivation_dag.json");
    let mut new_ids: Vec<&str> = dag
        .g("nodes")
        .items()
        .iter()
        .filter_map(|n| n.g("id").as_str())
        .filter(|id| in_m6_block(id))
        .collect();
    new_ids.sort();
    let expect_ids: Vec<&str> = SPECS.iter().map(|spec| spec.id).collect();
    assert_eq!(new_ids, expect_ids, "m6 ids");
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
    for (key, value) in spine.g("assignments").members() {
        if in_m6_block(key) {
            assert_eq!(value.as_str(), Some("B-INTAKE"), "{key}");
            assert!(SPECS.iter().any(|spec| spec.id == key), "unexpected spine id {key}");
        }
    }
    for spec in SPECS {
        assert_eq!(spine.g("assignments").g(spec.id).as_str(), Some("B-INTAKE"), "{}", spec.id);
    }
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    for spec in SPECS {
        let heading = format!("## {} · {}", spec.id, spec.title);
        assert!(ledger.contains(&heading), "ledger heading {}", spec.id);
    }
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let heading = "### Normal-form package tooling";
    let section = atlas.split(heading).nth(1).expect("atlas passage");
    let section = section.split("\n### ").next().unwrap();
    assert!(section.contains("does not pin an open obligation"));
    assert!(section.contains("OWE-7600 through OWE-7649"));
    assert!(section.contains("dag/derivations/10_snf_retirement/m6_package_tooling.md"));
    for spec in SPECS {
        assert!(section.contains(spec.id), "atlas misses {}", spec.id);
    }
    assert!(forbidden_term(section).is_none(), "atlas passage hits {:?}", forbidden_term(section));
    let note = Source::repo().read_text(NOTE).unwrap();
    assert!(note.contains("adds nine nodes"));
    assert!(!note.contains("adds no node"));
    assert!(note.contains(BASE));
    assert!(note.contains(BRANCH_SENTENCE));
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

fn source_needles(id: &str) -> &'static [(&'static str, &'static str)] {
    match id {
        "OWE-7600" => &[
            ("normal_forms/tower/grammar.py", "Obligation #2"),
            ("normal_forms/tower/grammar.py", "identity on the AST"),
            ("normal_forms/tower/parser.py", "serialize_packet(parse_packet(s)) == s"),
        ],
        "OWE-7601" => &[
            ("normal_forms/tower/grammar.py", "exactly one outer packet"),
            ("normal_forms/tower/parser.py", "Exactly one complete outer packet"),
        ],
        "OWE-7602" => &[
            ("normal_forms/tower/grammar.py", "siblings require no commas because every child is"),
            ("normal_forms/tower/grammar.py", "self-delimiting"),
        ],
        "OWE-7603" => &[("normal_forms/tower/grammar.py", "maximal recognition of the reserved prefix")],
        "OWE-7604" => &[(
            "normal_forms/ir_wiring.py",
            "eval(seq(seq(A, B), C)) == eval(seq(A, seq(B, C))) == eval(seq(A, B, C))",
        )],
        "OWE-7605" => &[("normal_forms/ir_wiring.py", "Commutativity of terminal severity join")],
        "OWE-7606" => &[("normal_forms/ir_wiring.py", "Merkle loss-chain accumulation")],
        "OWE-7607" => &[("normal_forms/ir_wiring.py", "Fail-closed short-circuiting")],
        "OWE-7608" => &[
            ("normal_forms/ir_wiring.py", "certified_implies_authorized: false"),
            ("normal_forms/ir_wiring.py", "authorized=False"),
        ],
        other => panic!("no needles for {other}"),
    }
}

fn paths_of(id: &str) -> &'static [&'static str] {
    match id {
        "OWE-7600" | "OWE-7601" => &["normal_forms/tower/grammar.py", "normal_forms/tower/parser.py"],
        "OWE-7602" | "OWE-7603" => &["normal_forms/tower/grammar.py"],
        "OWE-7604" | "OWE-7605" | "OWE-7606" | "OWE-7607" | "OWE-7608" => &["normal_forms/ir_wiring.py"],
        other => panic!("no paths for {other}"),
    }
}

fn check_spec(spec: &Spec) {
    let dag = parsed("dag/derivation_dag.json");
    let node = dag
        .g("nodes")
        .items()
        .iter()
        .find(|n| n.g("id").as_str() == Some(spec.id))
        .unwrap_or_else(|| panic!("missing {}", spec.id));
    assert_eq!(node.g("bucket").as_str(), Some("OWED"), "{}", spec.id);
    assert_eq!(node.g("status_detail").as_str(), Some("OPEN_PROOF_OBLIGATION"), "{}", spec.id);
    assert_eq!(node.g("code").as_str(), Some(spec.code), "{}", spec.id);
    assert_eq!(node.g("layer").as_str(), Some("6_OWED_BRIDGES"), "{}", spec.id);
    assert_eq!(node.g("title").as_str(), Some(spec.title), "{}", spec.id);
    let statement = node.g("statement").as_str().unwrap();
    assert_eq!(statement, spec.statement, "{}", spec.id);
    assert!(statement.contains(BRANCH_SENTENCE), "{}", spec.id);
    assert!(forbidden_term(spec.title).is_none(), "{} title", spec.id);
    assert!(forbidden_term(statement).is_none(), "{} statement", spec.id);
    let listed = node.g("artifacts").g("rust_checks").items();
    assert_eq!(listed.len(), 1, "{}", spec.id);
    assert_eq!(listed[0].as_str(), Some("code/rust/checks/checks_g03/tests/test_snf_retirement_m6.rs"));
    assert!(node.g("artifacts").g("lean_file").as_str().is_none(), "{}", spec.id);
    assert!(node.g("artifacts").g("lean_module").as_str().is_none(), "{}", spec.id);
    let admitted = node.g("unpriced_inputs_or_admissions").items();
    assert!(admitted.iter().any(|a| a.as_str() == Some("recovered_claim_intake_2026_11_16")));
    assert!(node.g("research_map_refs").items().iter().any(|r| r.as_str() == Some("INTAKE-2026-11-16")));
    let linked = dag.g("edges").items().iter().any(|e| {
        e.g("from").as_str() == Some("OWE-3000")
            && e.g("to").as_str() == Some(spec.id)
            && e.g("kind").as_str() == Some("requires_admission")
            && !e.g("note").as_str().unwrap_or("").trim().is_empty()
            && forbidden_term(e.g("note").as_str().unwrap_or("")).is_none()
    });
    assert!(linked, "{} admission edge", spec.id);
    let spine = parsed("dag/codex_spine.json");
    assert_eq!(spine.g("assignments").g(spec.id).as_str(), Some("B-INTAKE"), "{}", spec.id);
    let rows = receipt_rows();
    for path in paths_of(spec.id) {
        let row = rows.iter().find(|r| r.path == *path).unwrap_or_else(|| panic!("missing {path}"));
        assert!(row.node.split(", ").any(|id| id == spec.id), "{path} node {}", row.node);
        assert!(row.claim.contains(spec.id), "{path}");
        let bytes = blob_at(&row.commit, path);
        let src = String::from_utf8(bytes).unwrap_or_else(|_| panic!("{path} is not utf-8"));
        for (needle_path, needle) in source_needles(spec.id) {
            if *needle_path == *path {
                assert!(src.contains(needle), "{path} missing {needle}");
            }
        }
    }
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    let heading = format!("## {} · {}", spec.id, spec.title);
    assert!(ledger.contains(&heading), "{}", spec.id);
    let section = ledger.split(&heading).nth(1).unwrap();
    let section = section.split("\n## ").next().unwrap();
    assert!(section.contains(spec.statement), "ledger {}", spec.id);
    assert!(forbidden_term(section).is_none(), "ledger {}", spec.id);
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    assert!(atlas.contains(spec.id), "{}", spec.id);
    let note = Source::repo().read_text(NOTE).unwrap();
    assert!(note.contains(spec.id), "{}", spec.id);
    assert!(note.contains(BRANCH_SENTENCE));
    assert!(forbidden_term(&note).is_none(), "note");
}

#[test]
fn test_owe_7600_tower_roundtrip() { check_spec(&SPECS[0]); }
#[test]
fn test_owe_7601_one_outer_packet() { check_spec(&SPECS[1]); }
#[test]
fn test_owe_7602_self_delimiting_siblings() { check_spec(&SPECS[2]); }
#[test]
fn test_owe_7603_maximal_prefix() { check_spec(&SPECS[3]); }
#[test]
fn test_owe_7604_sequential_associativity() { check_spec(&SPECS[4]); }
#[test]
fn test_owe_7605_severity_join() { check_spec(&SPECS[5]); }
#[test]
fn test_owe_7606_loss_chain() { check_spec(&SPECS[6]); }
#[test]
fn test_owe_7607_fail_closed() { check_spec(&SPECS[7]); }
#[test]
fn test_owe_7608_certification_not_authorization() { check_spec(&SPECS[8]); }