//! Milestone m5: remaining contract families from the pinned source yaml.
//! One test function per owed id. A test fails when the receipt hash or the
//! obligation text does not match that yaml.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::path::PathBuf;
use std::process::Command;

const COMMIT: &str = "32cd93e9082e0e7b522d0b7183e3fa5b5d654625";
const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const CHECK: &str = "code/rust/checks/checks_g03/tests/test_snf_retirement_m5.rs";
const NOTE: &str = "dag/derivations/10_snf_retirement/m5_remaining_contracts.md";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const BRANCH_SENTENCE: &str = "A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.";

struct Spec {
    id: &'static str,
    obl: &'static str,
    contract: &'static str,
    code: &'static str,
    title: &'static str,
    index_record: &'static str,
}

const SPECS: [Spec; 27] = [
    Spec { id: "OWE-7300", obl: "gbqnf.stokes_nilpotence_identity", contract: "nf.coda.gbqnf", code: "SNF-M5-GBQNF-STOKES", title: "Open GBQNF obligation on the Stokes nilpotence identity", index_record: "" },
    Spec { id: "OWE-7301", obl: "gbqnf.coboundary_repair_soundness", contract: "nf.coda.gbqnf", code: "SNF-M5-GBQNF-REPAIR", title: "Open GBQNF obligation on coboundary repair soundness", index_record: "" },
    Spec { id: "OWE-7302", obl: "mssn.bqnf.nilpotence", contract: "nf.mssn.bqnf", code: "SNF-M5-MSSN-BQNF-NIL", title: "Open MSSN boundary-quotient obligation on nilpotence", index_record: "" },
    Spec { id: "OWE-7303", obl: "mssn.bqnf.exactness_solvability", contract: "nf.mssn.bqnf", code: "SNF-M5-MSSN-BQNF-EXACT", title: "Open MSSN boundary-quotient obligation on exactness solvability", index_record: "" },
    Spec { id: "OWE-7304", obl: "mssn.bqnf.receipt_unverified_firewall", contract: "nf.mssn.bqnf", code: "SNF-M5-MSSN-BQNF-FIREWALL", title: "Open MSSN boundary-quotient obligation on an unverified receipt firewall", index_record: "" },
    Spec { id: "OWE-7305", obl: "eqnf.claim_hygiene_invariant", contract: "nf.coda.eqnf", code: "SNF-M5-EQNF-HYGIENE", title: "Open EQNF obligation on the claim-hygiene invariant", index_record: "" },
    Spec { id: "OWE-7306", obl: "efnf.permission_soundness_precondition", contract: "nf.security.efnf", code: "SNF-M5-EFNF-PERMISSION", title: "Open EFNF obligation on a permission-soundness precondition", index_record: "" },
    Spec { id: "OWE-7307", obl: "efnf.typed_commutation_square", contract: "nf.security.efnf", code: "SNF-M5-EFNF-SQUARE", title: "Open EFNF obligation on a typed commutation square", index_record: "" },
    Spec { id: "OWE-7308", obl: "sql_totality.semantic_nf4_nf5_nf6", contract: "nf.operational.schema-totality", code: "SNF-M5-SQL-TOTALITY", title: "Open schema-totality obligation on semantic fourth through sixth forms", index_record: "" },
    Spec { id: "OWE-7309", obl: "tsnf.boundary_nilpotence_identity", contract: "nf.coda.tsnf", code: "SNF-M5-TSNF-NIL", title: "Open TSNF obligation on the boundary nilpotence identity", index_record: "" },
    Spec { id: "OWE-7310", obl: "tsnf.euler_poincare_invariance", contract: "nf.coda.tsnf", code: "SNF-M5-TSNF-EULER", title: "Open TSNF obligation on Euler-Poincare invariance", index_record: "" },
    Spec { id: "OWE-7311", obl: "ascnf.sheaf_gluing_exactness", contract: "nf.ai.ascnf", code: "SNF-M5-ASCNF-GLUING", title: "Open ASCNF obligation on sheaf-gluing exactness", index_record: "" },
    Spec { id: "OWE-7312", obl: "bssnf.holonomy_soundness", contract: "nf.fsp.bssnf", code: "SNF-M5-BSSNF-HOLONOMY", title: "Open BSSNF obligation on holonomy soundness", index_record: "" },
    Spec { id: "OWE-7313", obl: "micnf.involution_cancellation_soundness", contract: "nf.fsp.micnf", code: "SNF-M5-MICNF-INVOLUTION", title: "Open MICNF obligation on involution-cancellation soundness", index_record: "" },
    Spec { id: "OWE-7314", obl: "mssn.split_extension_retraction", contract: "nf.mssn.mssnf", code: "SNF-M5-MSSN-RETRACT", title: "Open MSSN obligation on split-extension retraction", index_record: "" },
    Spec { id: "OWE-7315", obl: "mssn.rent_rule_diagonal_avoidance", contract: "nf.mssn.mssnf", code: "SNF-M5-MSSN-RENT", title: "Open MSSN obligation on rent-rule diagonal avoidance", index_record: "" },
    Spec { id: "OWE-7316", obl: "mssn.syntactic_firewall_soundness", contract: "nf.mssn.mssnf", code: "SNF-M5-MSSN-FIREWALL", title: "Open MSSN obligation on syntactic firewall soundness", index_record: "" },
    Spec { id: "OWE-7317", obl: "mssn.radical_void_container_refusal", contract: "nf.mssn.mssnf", code: "SNF-M5-MSSN-VOID", title: "Open MSSN obligation on radical-void container refusal", index_record: "" },
    Spec { id: "OWE-7318", obl: "henf.exterior_authority_soundness", contract: "nf.motion.horizon_emission", code: "SNF-M5-HENF-EXTERIOR", title: "Open HENF obligation on exterior authority soundness", index_record: "" },
    Spec { id: "OWE-7319", obl: "lrbnf.finite_locality_bound", contract: "nf.motion.locality_lrb", code: "SNF-M5-LRBNF-LOCALITY", title: "Open LRBNF obligation on a finite locality bound", index_record: "" },
    Spec { id: "OWE-7320", obl: "zfnf.zero_float_optimality", contract: "nf.runtime.zfnf", code: "SNF-M5-ZFNF-OPTIMAL", title: "Open ZFNF obligation on zero-float optimality", index_record: "" },
    Spec { id: "OWE-7321", obl: "", contract: "nf.experimental.7nf", code: "SNF-M5-7NF-CONJECTURE", title: "Open seventh-form obligation with no declared id", index_record: "" },
    Spec { id: "OWE-7322", obl: "wdnf.support_size_floor", contract: "nf.wdp.wdnf", code: "SNF-M5-WDNF-FLOOR", title: "Open WDNF obligation on a support-size floor", index_record: "" },
    Spec { id: "OWE-7323", obl: "pfnf.base_retraction_invariance", contract: "nf.pfp.pfnf", code: "SNF-M5-PFNF-RETRACT", title: "Open PFNF obligation on base-retraction invariance", index_record: "" },
    Spec { id: "OWE-7324", obl: "bridge.lossless_relvar_encoding", contract: "nf.bridge.wir_relvar", code: "SNF-M5-BRIDGE-ENCODING", title: "Open bridge obligation on lossless relvar encoding", index_record: "" },
    Spec { id: "OWE-7325", obl: "bqnf.boundary_exactness", contract: "nf.change.bqnf", code: "SNF-M5-BQNF-EXACT", title: "Open BQNF obligation on boundary exactness", index_record: "bqnf.obligation.boundary_exactness" },
    Spec { id: "OWE-7326", obl: "bqnf.boundary_repair_soundness", contract: "nf.change.bqnf", code: "SNF-M5-BQNF-REPAIR", title: "Open BQNF obligation on boundary repair soundness", index_record: "bqnf.obligation.boundary_repair_soundness" },
];

enum Mode {
    Absent,
    Empty,
    Listed(Vec<Vec<(String, String)>>),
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

fn m5_paths() -> Vec<String> {
    let plan = Source::repo().read_text("dag/derivations/10_snf_retirement/PLAN.md").unwrap();
    let start = plan.find("## m5 Remaining contract families").expect("m5 heading");
    let rest = &plan[start..];
    let end = rest.find("## m6 ").expect("m6 heading");
    let section = &rest[..end];
    let mut paths = Vec::new();
    for token in section.split('`') {
        if token.starts_with("normal_forms/nf.") {
            paths.push(token.to_string());
        }
    }
    assert_eq!(paths.len(), 159, "m5 plan path count");
    paths
}

fn contract_of(path: &str) -> String {
    let name = path.trim_start_matches("normal_forms/");
    name.trim_end_matches(".yaml")
        .trim_end_matches(".svg")
        .trim_end_matches(".md")
        .to_string()
}

fn indent_of(line: &str) -> usize {
    line.chars().take_while(|c| *c == ' ').count()
}

fn key_val(text: &str) -> Option<(String, String)> {
    let mut chars = text.chars();
    let first = chars.next()?;
    if !(first.is_ascii_alphabetic() || first == '_') {
        return None;
    }
    let bytes = text.as_bytes();
    let mut i = 1;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b':' {
        return None;
    }
    let key = text[..i].to_string();
    let value = text[i + 1..].trim().to_string();
    Some((key, value))
}

fn finish_value(raw: &str) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.len() >= 2 && collapsed.starts_with('\'') && collapsed.ends_with('\'') {
        collapsed[1..collapsed.len() - 1].to_string()
    } else {
        collapsed
    }
}

fn obligations(yaml: &str) -> Mode {
    let lines: Vec<&str> = yaml.lines().map(|l| l.trim_end_matches('\r')).collect();
    let mut start = None;
    for (i, line) in lines.iter().enumerate() {
        if *line == "proof_obligations: []" {
            return Mode::Empty;
        }
        if *line == "proof_obligations:" {
            start = Some(i);
            break;
        }
    }
    let Some(start) = start else {
        return Mode::Absent;
    };
    let mut items: Vec<Vec<(String, String)>> = Vec::new();
    let mut cur: Option<Vec<(String, String)>> = None;
    let mut dash = 0usize;
    let mut i = start + 1;
    while i < lines.len() {
        let line = lines[i];
        if line.trim().is_empty() {
            i += 1;
            continue;
        }
        let ind = indent_of(line);
        if ind == 0 && !line.starts_with('-') {
            break;
        }
        if line[ind..].starts_with('-') {
            let rest = line[ind + 1..].trim_start();
            assert!(!rest.is_empty(), "empty obligation item: {line}");
            if let Some(done) = cur.take() {
                items.push(done);
            }
            dash = ind;
            let (k, v) = key_val(rest).unwrap_or_else(|| panic!("obligation item is not a field: {line}"));
            cur = Some(vec![(k, v)]);
            i += 1;
            continue;
        }
        let cur_ref = cur.as_mut().unwrap_or_else(|| panic!("field outside an obligation item: {line}"));
        if ind <= dash {
            break;
        }
        let trim = &line[ind..];
        if let Some((k, v)) = key_val(trim) {
            cur_ref.push((k, v));
        } else {
            let last = cur_ref.last_mut().expect("continuation without a field");
            last.1.push(' ');
            last.1.push_str(trim.trim());
        }
        i += 1;
    }
    if let Some(done) = cur.take() {
        items.push(done);
    }
    for item in &mut items {
        for (_, value) in item.iter_mut() {
            *value = finish_value(value);
        }
    }
    Mode::Listed(items)
}

fn field_map<'a>(item: &'a [(String, String)]) -> std::collections::BTreeMap<&'a str, &'a str> {
    item.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect()
}

fn descriptor(item: &[(String, String)]) -> String {
    item.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", ")
}

fn statement_for(spec: &Spec, item: &[(String, String)]) -> String {
    let mut extra = String::new();
    if !item.iter().any(|(k, _)| k == "id") {
        extra.push_str(" The entry has no id.");
    }
    if !spec.index_record.is_empty() {
        extra.push_str(&format!(" The index record is {}.", spec.index_record));
    }
    format!(
        "The contract {} declares this proof obligation, whitespace collapsed: {}.{} The declaration does not discharge the obligation. No Lean module on this branch states it. {BRANCH_SENTENCE}",
        spec.contract,
        descriptor(item),
        extra
    )
}

fn wording(contract: &str) -> &'static str {
    match contract {
        "nf.change.bqnf_fermion_sign" => " src.change.wiki_nonclaim_wording is a wording note and is not a node.",
        "nf.change.bqnf" => " src.change.wiki_nonclaim_wording is a wording note and is not a node. src.change.bqnf_example_complexity is a wording note and is not a node.",
        "nf.change.rational_quotient" => " src.change.wiki_nonclaim_wording is a wording note and is not a node.",
        "nf.change.sign_switching" => " src.change.wiki_nonclaim_wording is a wording note and is not a node.",
        "nf.coda.eqnf" => " src.observation.eqnf_sources_disagree is a wording note and is not a node.",
        "nf.coda.gbqnf" => " src.change.wiki_nonclaim_wording is a wording note and is not a node.",
        "nf.coda.mur_transport" => " src.representation.plan_completion_not_contract_proof is a wording note and is not a node.",
        "nf.compilation.cpnf" => " src.representation.plan_completion_not_contract_proof is a wording note and is not a node.",
        "nf.ddc.hodge_canonical" => " src.evidence.hodge_failure_wording is a wording note and is not a node.",
        "nf.ddc.lift_ledger" => " src.evidence.lnlf_treatise_reconstruction is a wording note and is not a node.",
        "nf.ddc.loss_ledger" => " src.evidence.llnf_treatise_reconstruction is a wording note and is not a node.",
        "nf.ddc.terminal_partition" => " src.evidence.tpnf_treatise_axes is a wording note and is not a node.",
        "nf.ddc.trace_merkle" => " src.evidence.trace_merkle_nonclaim is a wording note and is not a node.",
        "nf.evidence.cdc" => " src.change.wiki_nonclaim_wording is a wording note and is not a node. src.change.cdc_treatise_subject is a wording note and is not a node.",
        "nf.evidence.provenance" => " src.evidence.provenance_nonclaim is a wording note and is not a node.",
        "nf.mssn.bqnf" => " src.change.wiki_nonclaim_wording is a wording note and is not a node. src.change.mssn_treatise_subject is a wording note and is not a node.",
        "nf.operational.schema-totality" => " src.evidence.schema_totality_status is a wording note and is not a node.",
        "nf.security.efnf" => " src.evidence.efnf_leak_nonclaim is a wording note and is not a node.",
        _ => "",
    }
}

fn node_cell(contract: &str) -> String {
    if contract == "nf.change.rational_quotient" {
        return "OWE-3540".to_string();
    }
    if contract == "nf.change.sign_switching" {
        return "OWE-3541".to_string();
    }
    let ids: Vec<&str> = SPECS.iter().filter(|s| s.contract == contract).map(|s| s.id).collect();
    if ids.is_empty() {
        "none".to_string()
    } else {
        ids.join(", ")
    }
}

fn claim_for(contract: &str, ext: &str, mode: &Mode) -> String {
    let word = wording(contract);
    let body = if contract == "nf.change.rational_quotient" {
        format!("The nf.change.rational_quotient {ext} is already carried by OWE-3540. This milestone does not restate that node. The yaml has no proof_obligations key, so this file does not pin a new open obligation.")
    } else if contract == "nf.change.sign_switching" {
        format!("The nf.change.sign_switching {ext} is already carried by OWE-3541. This milestone does not restate that node. The yaml has no proof_obligations key, so this file does not pin a new open obligation.")
    } else if contract.ends_with(".ainf") {
        format!("The AINF contract {ext} belongs to a contract whose proof_obligations list is empty, so this file does not pin an open obligation. The family token in the path is on the claim-hygiene list and is not repeated in this claim.")
    } else if contract == "nf.experimental.7nf" {
        let Mode::Listed(items) = mode else {
            panic!("7nf yaml has no obligation list");
        };
        assert_eq!(items.len(), 1, "7nf obligation count");
        let item_text = field_map(&items[0]).get("item").copied().unwrap_or("");
        format!("The nf.experimental.7nf {ext} belongs to the contract whose open obligation has no id field and is OWE-7321. The declared item is {item_text}.")
    } else {
        match mode {
            Mode::Empty => format!("The {contract} {ext} belongs to a contract whose proof_obligations list is empty, so this file does not pin an open obligation."),
            Mode::Absent => format!("The {contract} {ext} belongs to a contract whose yaml has no proof_obligations key, so this file does not pin an open obligation."),
            Mode::Listed(items) => {
                let ids: Vec<&str> = items
                    .iter()
                    .map(|item| field_map(item).get("id").copied().expect("listed obligation has an id"))
                    .collect();
                let nodes = node_cell(contract);
                format!(
                    "The {contract} {ext} belongs to the contract whose open obligations {} are {nodes}.",
                    ids.join(", ")
                )
            }
        }
    };
    format!("{body}{word}")
}

fn item_for<'a>(spec: &Spec, items: &'a [Vec<(String, String)>]) -> &'a [(String, String)] {
    items
        .iter()
        .find(|item| {
            let id = field_map(item).get("id").copied();
            if spec.obl.is_empty() {
                id.is_none()
            } else {
                id == Some(spec.obl)
            }
        })
        .unwrap_or_else(|| panic!("{} missing in {}", spec.obl, spec.contract))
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
    let title = node.g("title").as_str().unwrap();
    let statement = node.g("statement").as_str().unwrap();
    assert!(forbidden_term(title).is_none(), "{} title hits {:?}", spec.id, forbidden_term(title));
    assert!(forbidden_term(statement).is_none(), "{} statement hits {:?}", spec.id, forbidden_term(statement));
    assert!(statement.contains(BASE), "{}", spec.id);
    assert!(statement.contains(BRANCH_SENTENCE), "{}", spec.id);
    let listed = node.g("artifacts").g("rust_checks").items();
    assert_eq!(listed.len(), 1, "{} rust check count", spec.id);
    assert_eq!(listed[0].as_str(), Some(CHECK), "{}", spec.id);
    assert!(node.g("artifacts").g("lean_file").as_str().is_none(), "{} must not name a Lean file", spec.id);
    let admitted = node.g("unpriced_inputs_or_admissions").items();
    assert!(admitted.iter().any(|a| a.as_str() == Some("recovered_claim_intake_2026_11_16")), "{}", spec.id);
    assert!(node.g("research_map_refs").items().iter().any(|r| r.as_str() == Some("INTAKE-2026-11-16")));
    let linked = dag.g("edges").items().iter().any(|e| {
        e.g("from").as_str() == Some("OWE-3000")
            && e.g("to").as_str() == Some(spec.id)
            && e.g("kind").as_str() == Some("requires_admission")
            && forbidden_term(e.g("note").as_str().unwrap_or("")).is_none()
            && !e.g("note").as_str().unwrap_or("").trim().is_empty()
    });
    assert!(linked, "{} admission edge", spec.id);
    let spine = parsed("dag/codex_spine.json");
    assert_eq!(spine.g("assignments").g(spec.id).as_str(), Some("B-INTAKE"), "{}", spec.id);

    let yaml_path = format!("normal_forms/{}.yaml", spec.contract);
    let yaml = String::from_utf8(blob(&yaml_path)).unwrap();
    let Mode::Listed(items) = obligations(&yaml) else {
        panic!("{} yaml does not list an obligation", spec.contract);
    };
    let item = item_for(spec, &items);
    let expected = statement_for(spec, item);
    assert_eq!(statement, expected, "{}", spec.id);
    assert!(forbidden_term(&expected).is_none(), "{} expected statement hits a banned term", spec.id);

    let rows = receipt_rows();
    let cell = node_cell(spec.contract);
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/{}.{ext}", spec.contract);
        let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing receipt {path}"));
        assert_eq!(row.commit, COMMIT, "{path}");
        assert_eq!(row.date, "2026-11-16", "{path}");
        assert_eq!(row.node, cell, "{path}");
        if !spec.obl.is_empty() {
            assert!(row.claim.contains(spec.obl), "{path} claim misses {}", spec.obl);
        } else {
            assert!(row.claim.contains("no id field"), "{path} claim: {}", row.claim);
        }
        assert!(row.claim.contains(spec.id), "{path} claim misses {}", spec.id);
        assert!(forbidden_term(&row.claim).is_none(), "{path} claim hits {:?}", forbidden_term(&row.claim));
        assert_eq!(sha256_hex(&blob(&path)), row.sha, "{path} hash drifted from the receipt");
    }

    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    let heading = format!("## {} · {}", spec.id, spec.title);
    assert!(ledger.contains(&heading), "ledger heading {}", spec.id);
    let section = ledger.split(&heading).nth(1).expect("section");
    let section = section.split("\n## ").next().unwrap();
    assert!(section.contains(&expected), "ledger obligation text {}", spec.id);
    assert!(forbidden_term(section).is_none(), "ledger section hits {:?}", forbidden_term(section));
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    assert!(atlas.contains(spec.id), "atlas does not cite {}", spec.id);
    let note = Source::repo().read_text(NOTE).unwrap();
    assert!(note.contains(spec.id));
    if !spec.obl.is_empty() {
        assert!(note.contains(spec.obl));
    }
    assert!(note.contains(BRANCH_SENTENCE));
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
}

#[test]
fn test_owe_7300_gbqnf_stokes() { check_spec(&SPECS[0]); }
#[test]
fn test_owe_7301_gbqnf_repair() { check_spec(&SPECS[1]); }
#[test]
fn test_owe_7302_mssn_bqnf_nilpotence() { check_spec(&SPECS[2]); }
#[test]
fn test_owe_7303_mssn_bqnf_exactness() { check_spec(&SPECS[3]); }
#[test]
fn test_owe_7304_mssn_bqnf_firewall() { check_spec(&SPECS[4]); }
#[test]
fn test_owe_7305_eqnf_hygiene() { check_spec(&SPECS[5]); }
#[test]
fn test_owe_7306_efnf_permission() { check_spec(&SPECS[6]); }
#[test]
fn test_owe_7307_efnf_square() { check_spec(&SPECS[7]); }
#[test]
fn test_owe_7308_sql_totality() { check_spec(&SPECS[8]); }
#[test]
fn test_owe_7309_tsnf_nilpotence() { check_spec(&SPECS[9]); }
#[test]
fn test_owe_7310_tsnf_euler() { check_spec(&SPECS[10]); }
#[test]
fn test_owe_7311_ascnf_gluing() { check_spec(&SPECS[11]); }
#[test]
fn test_owe_7312_bssnf_holonomy() { check_spec(&SPECS[12]); }
#[test]
fn test_owe_7313_micnf_involution() { check_spec(&SPECS[13]); }
#[test]
fn test_owe_7314_mssn_retraction() { check_spec(&SPECS[14]); }
#[test]
fn test_owe_7315_mssn_rent() { check_spec(&SPECS[15]); }
#[test]
fn test_owe_7316_mssn_firewall() { check_spec(&SPECS[16]); }
#[test]
fn test_owe_7317_mssn_void() { check_spec(&SPECS[17]); }
#[test]
fn test_owe_7318_henf_exterior() { check_spec(&SPECS[18]); }
#[test]
fn test_owe_7319_lrbnf_locality() { check_spec(&SPECS[19]); }
#[test]
fn test_owe_7320_zfnf_optimality() { check_spec(&SPECS[20]); }
#[test]
fn test_owe_7321_seventh_form() { check_spec(&SPECS[21]); }
#[test]
fn test_owe_7322_wdnf_floor() { check_spec(&SPECS[22]); }
#[test]
fn test_owe_7323_pfnf_retraction() { check_spec(&SPECS[23]); }
#[test]
fn test_owe_7324_bridge_encoding() { check_spec(&SPECS[24]); }
#[test]
fn test_owe_7325_bqnf_exactness() { check_spec(&SPECS[25]); }
#[test]
fn test_owe_7326_bqnf_repair() { check_spec(&SPECS[26]); }

#[test]
fn test_m5_receipts_cover_every_remaining_contract() {
    let paths = m5_paths();
    let rows = receipt_rows();
    let m5: Vec<&Row> = rows.iter().filter(|r| paths.iter().any(|p| p == &r.path)).collect();
    assert_eq!(m5.len(), 159, "m5 receipt must have one row for each remaining contract path");
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.classical.")).count(), 42);
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.epistemic.")).count(), 42);
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.derivation.")).count(), 30);
    assert_eq!(rows.iter().filter(|r| r.path.starts_with("normal_forms/nf.physics.")).count(), 63);
    let mut seen = std::collections::BTreeSet::new();
    for row in &m5 {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        assert_eq!(row.commit, COMMIT, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        assert!(!row.claim.contains('|'), "{} claim contains a table separator", row.path);
        assert_eq!(sha256_hex(&blob(&row.path)), row.sha, "{}", row.path);
    }
    let got: std::collections::BTreeSet<String> = m5.iter().map(|r| r.path.clone()).collect();
    let expect: std::collections::BTreeSet<String> = paths.iter().cloned().collect();
    assert_eq!(got, expect, "m5 receipt paths");

    let mut by_contract: std::collections::BTreeMap<String, Vec<String>> = std::collections::BTreeMap::new();
    for path in &paths {
        if !path.ends_with(".yaml") {
            continue;
        }
        let contract = contract_of(path);
        let yaml = String::from_utf8(blob(path)).unwrap();
        let mode = obligations(&yaml);
        let cell = node_cell(&contract);
        let linked_old = contract == "nf.change.rational_quotient" || contract == "nf.change.sign_switching";
        match &mode {
            Mode::Listed(items) => {
                if contract != "nf.experimental.7nf" {
                    let ids: Vec<&str> = items.iter().map(|item| field_map(item).get("id").copied().unwrap()).collect();
                    let owned: Vec<&str> = SPECS.iter().filter(|s| s.contract == contract).map(|s| s.obl).collect();
                    assert_eq!(ids, owned, "{contract} yaml obligation order");
                } else {
                    assert!(items.iter().all(|item| field_map(item).get("id").is_none()));
                    assert_eq!(SPECS.iter().filter(|s| s.contract == contract).count(), 1);
                }
                assert_ne!(cell, "none", "{contract}");
            }
            Mode::Empty | Mode::Absent => {
                if !linked_old {
                    assert_eq!(cell, "none", "{contract} must not take a new id");
                    assert!(SPECS.iter().all(|s| s.contract != contract), "{contract} allocated an id without an obligation");
                } else {
                    assert_ne!(cell, "none");
                }
            }
        }
        for ext in ["md", "svg", "yaml"] {
            let file = format!("normal_forms/{contract}.{ext}");
            let row = m5.iter().find(|r| r.path == file).unwrap_or_else(|| panic!("missing {file}"));
            assert_eq!(row.node, cell, "{file}");
            assert_eq!(row.claim, claim_for(&contract, ext, &mode), "{file} claim");
        }
        by_contract.insert(contract, Vec::new());
    }
    assert_eq!(by_contract.len(), 53, "m5 contract count");

    let dag = parsed("dag/derivation_dag.json");
    let got: Vec<&str> = dag
        .g("nodes")
        .items()
        .iter()
        .filter_map(|n| n.g("id").as_str())
        .filter(|id| id.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (7300..=7599).contains(&n)))
        .collect();
    let expect: Vec<&str> = SPECS.iter().map(|s| s.id).collect();
    assert_eq!(got, expect, "m5 block ids");
    let note = Source::repo().read_text(NOTE).unwrap();
    assert!(note.contains("B-INTAKE"));
    assert!(note.contains("B-GEO"));
    assert!(note.contains("OWE-3540"));
    assert!(note.contains("OWE-3541"));
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
}
