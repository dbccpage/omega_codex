//! Milestone m9: checked boundary-quotient slice.
//! One test function per node DER-10000 through DER-10012. Each requires the DAG
//! node, the Lean text, the receipt and the ledger to carry the claim, and runs the
//! executable twin `checks_g03::bqnf_slice` on the same statement over boxes of values.

use checks_g03::bqnf_slice::{
    apply_delete, apply_insert, apply_update, balanced_defect, circulation3, d0, d1, d1_d0_on_declared_face, d1_triangle,
    group_sum, is_declared_face, mean, potential_repairs_cycle, report, residual, route_transition, Arrow, BqnfError, MeanRatio,
    ReturnRoute, SumCount, Tri, BALANCED_POTENTIAL, CYCLE3,
};
use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, assert_clean_doc_quoting, assert_clean_prose, atlas_section, blob_at, git_out, in_block, ledger_section, node,
    parsed, read, receipt_rows, source_repo, strings, worktree_git_lines, ReceiptRow, RECEIPT, OUTSIDE_ARCHIVE, UPSTREAM,
};
use checks_g03::source::Source;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::OnceLock;

const NOTE: &str = "dag/derivations/10_snf_retirement/m9_bqnf_slice.md";
const TEST_RS: &str = "code/rust/checks/checks_g03/tests/test_snf_retirement_m9.rs";
const RUST_MODULE: &str = "code/rust/checks/checks_g03/bqnf_slice.rs";
const AXIOMS_REPORT: &str = "dag/derivations/10_snf_retirement/evidence/axioms_report.txt";
const SLICE_HASH: &str = "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341";
const SLICE_COMMIT: &str = "eae17dd09e441288aaea7ace9d5f1c1859abb0ee";
const EXT_HASH: &str = "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e";
const EXT_COMMIT: &str = "73d3df71801edd9119c75c4ff7b744254c79ec04";
const WORK_SLICE: &str = "fm/lean/Math/SnfRetirement/BqnfSlice.lean";
const WORK_EXT: &str = "fm/lean/Math/SnfRetirement/ExternalBqnf.lean";
const SLICE_RECEIPT: &str = "dag/derivations/10_snf_retirement/evidence/lean_receipts/bqnf_slice_verification.json";
const EXT_RECEIPT: &str = "dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json";

/// One m9 node: its theorems, and the historical obligation it discharges.
struct Spec {
    id: &'static str,
    theorems: &'static [&'static str],
    ext: bool,
    discharges: Option<&'static str>,
}

const SPECS: [Spec; 13] = [
    Spec { id: "DER-10000", theorems: &["residual_zero_of_exact"], ext: false, discharges: None },
    Spec { id: "DER-10001", theorems: &["circulation_of_coboundary"], ext: false, discharges: None },
    Spec { id: "DER-10002", theorems: &["nonzero_circulation_rules_out_potential"], ext: false, discharges: Some("OWE-3387") },
    Spec { id: "DER-10003", theorems: &["d1_d0_of_declared_face"], ext: false, discharges: None },
    Spec { id: "DER-10004", theorems: &["groupSum_append", "insert_agrees_with_recomputed_group_sum"], ext: false, discharges: None },
    Spec { id: "DER-10005", theorems: &["d1_d0_does_not_determine_group_sum"], ext: false, discharges: None },
    Spec { id: "DER-10006", theorems: &["zero_defect_preserves"], ext: true, discharges: None },
    Spec {
        id: "DER-10007",
        theorems: &["d1t_d0_cancellation", "repair_composition", "repair_identity", "repair_preserves_d1t"],
        ext: true,
        discharges: Some("OWE-4546"),
    },
    Spec { id: "DER-10008", theorems: &["circulation_invariant_under_repairs"], ext: true, discharges: Some("OWE-3387") },
    Spec {
        id: "DER-10009",
        theorems: &["histories_share_mean_three", "updated_means_distinct", "report_insufficiency_scalar_mean"],
        ext: true,
        discharges: Some("OWE-3389"),
    },
    Spec {
        id: "DER-10010",
        theorems: &[
            "listSum_append",
            "extended_representation_separates_fibers",
            "extended_insert_sound",
            "extended_update_sound",
            "extended_delete_sound",
            "empty_sum_count_delete_is_refused",
        ],
        ext: true,
        discharges: Some("OWE-3388"),
    },
    Spec {
        id: "DER-10011",
        theorems: &[
            "exact_zero_circulation_is_not_the_zero_potential",
            "balanced_defect_has_zero_circulation",
            "zero_potential_does_not_cancel_balanced_defect",
            "balanced_defect_is_exact",
        ],
        ext: true,
        discharges: Some("OWE-4547"),
    },
    Spec {
        id: "DER-10012",
        theorems: &["obstruction_routes_to_extension", "unextended_obstruction_retains_remainder"],
        ext: true,
        discharges: Some("OWE-4548"),
    },
];

/// Historical obligations and the nodes their statements now open with.
const DISCHARGED: [(&str, &str, &str); 6] = [
    ("OWE-3387", "Discharged by DER-10002 and DER-10008. ", "circulation_invariant_under_repairs"),
    ("OWE-3388", "Discharged by DER-10010. ", "empty_sum_count_delete_is_refused"),
    ("OWE-3389", "Discharged by DER-10009. ", "report_insufficiency_scalar_mean"),
    ("OWE-4546", "Discharged by DER-10007. ", "repair_preserves_d1"),
    ("OWE-4547", "Discharged by DER-10011. ", "zero_potential_does_not_cancel_balanced_defect"),
    ("OWE-4548", "Discharged by DER-10012. ", "unextended_obstruction_retains_remainder"),
];

/// Frozen obligations discharged after UPSTREAM by a node that later merged from main:
/// (obligation, node with the extends_to arrow, name after "Discharged by"). DER-704
/// (unordered pointings, #276) discharges the first three; DER-11020 (balanced residual
/// against least L1) and DER-11021 (observer census) one each; DER-705 (fixture citation,
/// #281) the next twenty, naming itself at the end of the statement; DER-706 through DER-709
/// discharge OWE-3976 through OWE-3980, OWE-3977 by citation of the fixture lemmas.
const LATER_DISCHARGED: [(&str, &str, &str); 42] = [
    ("OWE-6393", "DER-12601", "DER-12601"),
    ("OWE-3010", "DER-704", "DER-704"),
    ("OWE-3011", "DER-704", "DER-704"),
    ("OWE-3012", "DER-11514", "DER-11514"),
    ("OWE-3013", "DER-11514", "DER-11514"),
    ("OWE-3014", "DER-11514", "DER-11514"),
    ("OWE-3015", "DER-11514", "DER-11514"),
    ("OWE-3016", "DER-11514", "DER-11514"),
    ("OWE-3017", "DER-11514", "DER-11514"),
    ("OWE-3018", "DER-11514", "DER-11514"),
    ("OWE-3200", "DER-704", "DER-704"),
    ("OWE-3464", "DER-11020", "DER-11020"),
    ("OWE-3634", "DER-11021", "DER-11021"),
    ("OWE-3197", "DER-705", "DER-705"),
    ("OWE-3198", "DER-705", "DER-705"),
    ("OWE-3199", "DER-705", "DER-705"),
    ("OWE-3201", "DER-705", "DER-705"),
    ("OWE-3202", "DER-705", "DER-705"),
    ("OWE-3203", "DER-705", "DER-705"),
    ("OWE-3204", "DER-705", "DER-705"),
    ("OWE-3205", "DER-705", "DER-705"),
    ("OWE-3206", "DER-705", "DER-705"),
    ("OWE-3207", "DER-705", "DER-705"),
    ("OWE-3208", "DER-705", "DER-705"),
    ("OWE-3209", "DER-705", "DER-705"),
    ("OWE-3210", "DER-705", "DER-705"),
    ("OWE-3211", "DER-705", "DER-705"),
    ("OWE-3212", "DER-705", "DER-705"),
    ("OWE-3213", "DER-705", "DER-705"),
    ("OWE-3214", "DER-705", "DER-705"),
    ("OWE-3215", "DER-705", "DER-705"),
    ("OWE-3216", "DER-705", "DER-705"),
    ("OWE-3261", "DER-705", "DER-705"),
    ("OWE-3976", "DER-706", "DER-706"),
    ("OWE-3977", "DER-705", "citation"),
    ("OWE-3978", "DER-707", "DER-707"),
    ("OWE-3979", "DER-708", "DER-708"),
    ("OWE-3980", "DER-709", "DER-709"),
    ("OWE-4699", "DER-11507", "DER-11507"),
    ("OWE-4705", "DER-11507", "DER-11507 and DER-11508"),
    ("OWE-4809", "DER-11507", "DER-11507"),
    ("OWE-4944", "DER-11508", "DER-11508"),
];

/// Frozen nodes whose statement a later merge from main restated (including the 75 archive-path
/// renumbering restatements from #310); their title, bucket, code and status stay frozen.
const RESTATED: [&str; 80] = [
    "DER-9302", "DER-9324", "DER-9326", "OWE-3416", "OWE-3447", "OWE-3448", "OWE-3449", "OWE-3450",
    "OWE-3631", "OWE-3632", "OWE-3635", "OWE-3636", "OWE-3637", "OWE-3638", "OWE-3639", "OWE-3640",
    "OWE-4574", "OWE-4575", "OWE-4576", "OWE-4577", "OWE-4578", "OWE-4579", "OWE-4580", "OWE-4581",
    "OWE-4582", "OWE-4583", "OWE-4584", "OWE-4585", "OWE-4591", "OWE-4592", "OWE-4593", "OWE-4594",
    "OWE-4630", "OWE-4631", "OWE-4632", "OWE-4639", "OWE-4640", "OWE-4641", "OWE-4642", "OWE-4643",
    "OWE-4644", "OWE-4645", "OWE-4646", "OWE-4647", "OWE-4648", "OWE-4649", "OWE-4650", "OWE-4651",
    "OWE-4652", "OWE-4653", "OWE-4654", "OWE-4655", "OWE-4656", "OWE-4657", "OWE-4658", "OWE-4659",
    "OWE-4660", "OWE-4661", "OWE-4662", "OWE-4663", "OWE-4664", "OWE-4665", "OWE-4666", "OWE-4667",
    "OWE-4668", "OWE-4669", "OWE-4670", "OWE-4671", "OWE-4672", "OWE-5020", "OWE-5022", "OWE-6012",
    "OWE-6013", "OWE-6014", "OWE-6015", "OWE-6016", "OWE-6017", "OWE-6018", "OWE-6019", "OWE-6024",
];

/// Every link with an end in DER-10000 through DER-10012, besides the OWE-01 admissions.
const LINKS: [(&str, &str, &str); 13] = [
    ("DER-10000", "DER-10007", "derives"),
    ("DER-10001", "DER-10008", "derives"),
    ("DER-10001", "DER-10011", "derives"),
    ("DER-10002", "DER-10050", "derives"),
    ("DER-10002", "OWE-3387", "extends_to"),
    ("DER-10003", "OWE-7302", "extends_to"),
    ("DER-10006", "DER-10012", "derives"),
    ("DER-10007", "OWE-4546", "extends_to"),
    ("DER-10008", "OWE-3387", "extends_to"),
    ("DER-10009", "OWE-3389", "extends_to"),
    ("DER-10010", "OWE-3388", "extends_to"),
    ("DER-10011", "OWE-4547", "extends_to"),
    ("DER-10012", "OWE-4548", "extends_to"),
];

struct World {
    dag: J,
    spine: J,
    ledger: String,
}

fn world() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    W.get_or_init(|| {
        let w = World { dag: parsed("dag/derivation_dag.json"), spine: parsed("dag/codex_spine.json"), ledger: read("atlas/atlas_claim_ledger.md") };
        check_global(&w);
        w
    })
}

fn spec(id: &str) -> &'static Spec {
    SPECS.iter().find(|s| s.id == id).unwrap_or_else(|| panic!("no spec {id}"))
}

fn m9_id(id: &str) -> bool {
    in_block(id, "DER-", 10000, 10012)
}

fn expected_rows() -> Vec<(&'static str, &'static str, &'static str, &'static str, &'static str)> {
    vec![
        ("lean4/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim and is not registered as a module."),
        ("lean4/lake-manifest.json", "f95b867c6f5e01606e3b044a3cba611dfd8db4a2f7e5898cc1c6a802cd53ac01", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is Lake package metadata with an empty package list. It is not registered as a module. The source package pin is not the worktree pin."),
        ("lean4/lakefile.toml", "b86ecfccb364241535abe3fd5146080520b0718709870c0a8fa4851acd80f5d2", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file names package simplex-normal-forms and default target SimplexNf. It is package metadata and is not registered as a module."),
        ("lean4/lean-toolchain", "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file pins leanprover/lean4:v4.35.0. The worktree pin stays leanprover/lean4:v4.33.0. This file is not registered as a module."),
        ("lean4/SimplexNf.lean", "20afd352500956d1e0c2d9f7a3fdba3b756303e362d5839a9175d3b4704d2a66", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is an import barrel. It states no theorem."),
        ("lean4/SimplexNf/Axioms.lean", "44271aa4feb7e4aac750cf7cbefa6e197bb7e971f630bb4adc1dcf33654ff2bb", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is an axiom census and states no theorem of its own. The names it prints link to DER-10000 through DER-10012 and DER-01."),
        ("lean4/SimplexNf/BqnfSlice.lean", SLICE_HASH, SLICE_COMMIT, "DER-10000, DER-10001, DER-10002, DER-10003, DER-10004, DER-10005", "The file states residual_zero_of_exact, circulation_of_coboundary, nonzero_circulation_rules_out_potential, d1_d0_of_declared_face, groupSum_append, insert_agrees_with_recomputed_group_sum, and d1_d0_does_not_determine_group_sum. Those statements are DER-10000, DER-10001, DER-10002, DER-10003, DER-10004, and DER-10005. groupSum_append shares DER-10004 with the insert statement."),
        ("lean4/SimplexNf/ExternalBqnf.lean", EXT_HASH, EXT_COMMIT, "DER-01, DER-10000, DER-10001, DER-10002, DER-10006, DER-10007, DER-10008, DER-10009, DER-10010, DER-10011, DER-10012", "distinct_of_witnessed_difference matches irrefl_witness_ne and links to DER-01. DER-102 states pointed initiality, so it is not the node for that separation. exact_repair_vanishes is the residual cancellation on DER-10000. circulation_coboundary_zero is the 3-cycle cancellation on DER-10001. non_exact_circulation_unrepairable is DER-10002. zero_defect_preserves is DER-10006, stated for all arguments. The other theorems are ported to fm/lean/Math/SnfRetirement/ExternalBqnf.lean as DER-10007 (repair laws), DER-10008 (circulation invariance), DER-10009 (scalar mean), DER-10010 ((SUM, COUNT) report), DER-10011 (balanced defect) and DER-10012 (obstruction routes), which discharge OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547 and OWE-4548."),
    ]
}

/// Frozen ids that this milestone may not edit, apart from the six discharged obligations.
fn frozen_id(id: &str) -> bool {
    in_block(id, "DER-", 9161, 9166) || in_block(id, "DER-", 9300, 9699) || in_block(id, "DER-", 9700, 9799) || in_block(id, "OWE-", 3000, 6999)
}

/// Theorem names declared at the start of a line, exactly (`X` does not match `X_suffix`).
fn declared_theorems(lean: &str) -> Vec<String> {
    lean.lines()
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.split(|c: char| c.is_whitespace()).next().unwrap_or("").to_string())
        .collect()
}

fn declares(lean: &str, thm: &str) -> bool {
    lean.lines().any(|line| line.starts_with(&format!("theorem {thm} ")) || line == format!("theorem {thm}"))
}

fn check_rows(rows: &[ReceiptRow]) {
    let expect = expected_rows();
    assert_eq!(rows.len(), expect.len(), "lean4 receipt row count");
    for (row, exp) in rows.iter().zip(expect.iter()) {
        assert_eq!(row.path, exp.0);
        assert_eq!(row.sha, exp.1);
        assert_eq!(row.commit, exp.2);
        assert_eq!(row.date, "2026-11-16");
        assert_eq!(row.node, exp.3);
        assert_eq!(row.claim, exp.4);
        assert_clean_doc(&row.path, &row.claim);
    }
    if let Some(repo) = source_repo() {
        for row in rows {
            assert_eq!(sha256_hex(&blob_at(&repo, &row.commit, &row.path)), row.sha, "blob hash {}", row.path);
        }
    }
}

fn check_global(w: &World) {
    let dag = &w.dag;
    let header = read(RECEIPT);
    assert!(header.contains("The atlas reading record is m7."));
    assert!(header.contains("The source derivation corpus and BQNF records are m8."));
    assert!(header.contains("The Lean boundary-quotient slice is m9."));
    check_rows(&receipt_rows("| lean4/"));
    assert!(read("lean-toolchain").contains("leanprover/lean4:v4.33.0"), "worktree pin changed");

    let mut ids = BTreeSet::new();
    let mut codes = HashSet::new();
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        assert!(ids.insert(id.to_string()), "duplicate id {id}");
        assert!(codes.insert(n.g("code").as_str().unwrap_or("").to_string()), "duplicate code {}", n.g("code").repr());
    }
    let fresh: Vec<&str> = ids.iter().map(String::as_str).filter(|id| in_block(id, "DER-", 10000, 10049) || in_block(id, "OWE-", 7800, 7849)).collect();
    assert_eq!(fresh, SPECS.iter().map(|s| s.id).collect::<Vec<_>>(), "m9 ids");

    // Compare the two ends of m9 for its historical promise. Later work may
    // legitimately close a frozen row. Keep the live checks for named discharges.
    const M9_REVIEWED: &str = "66aa58bbe97a710697b9cf81a2d405c7efadf1ca";
    let snapshot = |rev: &str| {
        let bytes = git_out(Source::repo().root(), &["show", &format!("{rev}:dag/derivation_dag.json")]);
        J::parse(std::str::from_utf8(&bytes).unwrap()).expect("historical DAG")
    };
    let base = snapshot(UPSTREAM);
    let reviewed = snapshot(M9_REVIEWED);
    for old in base.g("nodes").items() {
        let id = old.g("id").as_str().unwrap_or("");
        if !frozen_id(id) { continue; }
        let recorded = node(&reviewed, id);
        let discharge = DISCHARGED.iter().find(|d| d.0 == id);
        for field in ["title", "bucket", "code"] {
            assert_eq!(recorded.g(field), old.g(field), "{id} m9 {field}");
        }
        if let Some((_, prefix, _)) = discharge {
            assert_eq!(recorded.g("status_detail").as_str(), Some("DISCHARGED_PROOF_OBLIGATION"));
            assert_eq!(recorded.g("statement").as_str().unwrap(), format!("{prefix}{}", old.g("statement").as_str().unwrap()));
        } else {
            for field in ["statement", "status_detail"] {
                assert_eq!(recorded.g(field), old.g(field), "{id} m9 {field}");
            }
        }
    }

    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        if !frozen_id(id) {
            continue;
        }
        let old = node(&base, id);
        for field in ["title", "bucket", "code"] {
            assert_eq!(n.g(field).as_str(), old.g(field).as_str(), "{id} {field} changed");
        }
        if let Some((_, prefix, phrase)) = DISCHARGED.iter().find(|d| d.0 == id) {
            assert_eq!(old.g("status_detail").as_str(), Some("OPEN_PROOF_OBLIGATION"), "{id} on main");
            assert_eq!(n.g("status_detail").as_str(), Some("DISCHARGED_PROOF_OBLIGATION"), "{id}");
            assert_eq!(n.g("statement").as_str().map(str::to_string), Some(format!("{prefix}{}", old.g("statement").as_str().unwrap())), "{id} statement");
            assert!(n.g("statement").as_str().unwrap().contains(phrase), "{id} statement lost {phrase}");
            assert!(n.g("artifacts").g("lean_file").is_null(), "{id} gained a lean file");
        } else if let Some((_, by, named)) = LATER_DISCHARGED.iter().find(|d| d.0 == id) {
            assert_eq!(old.g("status_detail").as_str(), Some("OPEN_PROOF_OBLIGATION"), "{id} on main");
            assert_eq!(n.g("status_detail").as_str(), Some("DISCHARGED_PROOF_OBLIGATION"), "{id}");
            let said = n.g("statement").as_str().unwrap_or("");
            assert!(
                said.starts_with(&format!("Discharged by {named}. ")) || said.ends_with(&format!(" Discharged by {named}.")),
                "{id} statement"
            );
            assert!(
                dag.g("edges").items().iter().any(|e| e.g("from").as_str() == Some(*by) && e.g("to").as_str() == Some(id) && e.g("kind").as_str() == Some("extends_to")),
                "{id} has no extends_to arrow from {by}"
            );
            assert_eq!(node(dag, by).g("bucket").as_str(), Some("DERIVED"), "{by}");
        } else if RESTATED.contains(&id) && n.g("status_detail") != old.g("status_detail") {
            assert_eq!(n.g("status_detail").as_str(), Some("DISCHARGED_PROOF_OBLIGATION"), "{id}");
            assert!(dag.g("edges").items().iter().any(|e| {
                e.g("to").as_str() == Some(id) && e.g("kind").as_str() == Some("extends_to")
                    && node(dag, e.g("from").as_str().unwrap()).g("bucket").as_str() == Some("DERIVED")
            }), "{id} restatement lacks a derived discharge");
        }
    }

    // Links: the OWE-01 admission on every node, and exactly the listed others.
    let mut got = BTreeSet::new();
    for e in dag.g("edges").items() {
        let (from, to, kind) = (e.g("from").as_str().unwrap_or(""), e.g("to").as_str().unwrap_or(""), e.g("kind").as_str().unwrap_or(""));
        if !m9_id(from) && !m9_id(to) {
            continue;
        }
        let note = e.g("note").as_str().unwrap_or("");
        assert!(!note.trim().is_empty(), "{from} -> {to} has no note");
        assert_clean_prose(&format!("{from} -> {to} note"), note);
        if from == "OWE-01" {
            assert_eq!(kind, "supplies_terms");
            assert!(note.contains("does not place the node on rungs R1 through R7"), "{to}");
            assert!(got.insert((from.to_string(), to.to_string(), kind.to_string())), "{to} has two admissions");
            continue;
        }
        assert!(got.insert((from.to_string(), to.to_string(), kind.to_string())), "duplicate link {from} -> {to}");
    }
    let mut expect: BTreeSet<(String, String, String)> =
        LINKS.iter().map(|(f, t, k)| (f.to_string(), t.to_string(), k.to_string())).collect();
    for s in &SPECS {
        expect.insert(("OWE-01".into(), s.id.into(), "supplies_terms".into()));
    }
    assert_eq!(got, expect, "m9 links");
    for (id, _, _) in DISCHARGED {
        let froms: Vec<&str> = SPECS.iter().filter(|s| s.discharges == Some(id)).map(|s| s.id).collect();
        let prefix = DISCHARGED.iter().find(|d| d.0 == id).unwrap().1;
        assert_eq!(prefix, format!("Discharged by {}. ", froms.join(" and ")), "{id}");
    }

    // Theorem census: 7 + 21 theorems, each on exactly one node, in the receipts and the axiom report.
    let slice = read(WORK_SLICE);
    let ext = read(WORK_EXT);
    let mut on_nodes: BTreeMap<&str, &str> = BTreeMap::new();
    for s in &SPECS {
        for thm in s.theorems {
            assert!(on_nodes.insert(thm, s.id).is_none(), "{thm} is on two nodes");
        }
    }
    assert_eq!(on_nodes.len(), 28, "m9 theorem count");
    for (lean, receipt, ext_flag, count) in [(&slice, SLICE_RECEIPT, false, 7usize), (&ext, EXT_RECEIPT, true, 21)] {
        let declared = declared_theorems(lean);
        assert_eq!(declared.len(), count, "{receipt} theorem count");
        let listed: Vec<String> = SPECS.iter().filter(|s| s.ext == ext_flag).flat_map(|s| s.theorems.iter().map(|t| t.to_string())).collect();
        assert_eq!(declared.iter().cloned().collect::<BTreeSet<_>>(), listed.into_iter().collect::<BTreeSet<_>>(), "{receipt} theorems");
        let rec = parsed(receipt);
        assert_eq!(rec.g("theorems_checked").as_i64(), Some(count as i64), "{receipt}");
        let deps: BTreeSet<String> = rec.g("dependencies").members().iter().map(|(k, _)| k.clone()).collect();
        assert_eq!(deps, declared.iter().cloned().collect::<BTreeSet<_>>(), "{receipt} dependency keys");
    }
    let report_text = read(AXIOMS_REPORT);
    let printed: Vec<&str> = report_text.lines().filter_map(|l| l.strip_prefix("#print axioms ")).collect();
    assert_eq!(printed.len(), 28, "axiom report theorem count");
    for name in &printed {
        let short = name.rsplit('.').next().unwrap();
        assert!(on_nodes.contains_key(short), "axiom report names {name}");
    }
    assert!(!report_text.contains("sorryAx") && !report_text.contains("Classical.choice"), "axiom report");
    let axiom_free = parsed(EXT_RECEIPT).g("dependencies").members().iter().chain(parsed(SLICE_RECEIPT).g("dependencies").members().iter()).filter(|(_, v)| v.items().is_empty()).count();
    assert_eq!(axiom_free, 4, "theorems with no axioms");

    // The port renames the source Edge to Arrow.
    for (path, lean) in [(WORK_SLICE, &slice), (WORK_EXT, &ext)] {
        assert!(!lean.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == "Edge" || w == "e01" || w == "e12" || w == "e20"), "{path} keeps the source Edge names");
        assert!(lean.contains("Arrow V"), "{path} does not use Arrow");
    }
    assert!(slice.contains("structure Arrow (V : Type) where"));
    assert!(ext.contains("import SnfRetirement.BqnfSlice"));

    let added = worktree_git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, M9_REVIEWED, "--", "*.py", OUTSIDE_ARCHIVE]);
    assert!(added.is_empty(), "a Python file was added outside atlas/archive/: {added:?}");
    let untracked = worktree_git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.is_empty(), "an untracked Python file is present: {untracked:?}");

    let note = read(NOTE);
    for phrase in [
        "B-GEO",
        "R1 through R7",
        "OWE-01",
        "not copied in bulk",
        "irrefl_witness_ne",
        "leanprover/lean4:v4.33.0",
        "leanprover/lean4:v4.35.0",
        UPSTREAM,
        "21 theorems",
        "28 theorems",
        "renames the source structure Edge to Arrow",
        "DISCHARGED_PROOF_OBLIGATION",
        RUST_MODULE,
    ] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for s in &SPECS {
        assert!(note.contains(s.id), "note misses {}", s.id);
    }
    for (path, _, _, _, _) in expected_rows() {
        assert!(note.contains(path), "note misses {path}");
    }
    assert_clean_doc_quoting("m9 note", &note, &["the source structure Edge", "e01, e12, e20"]);
    let atlas = read("atlas/atlas.md");
    let section = atlas_section(&atlas, "Lean BQNF slice");
    for phrase in ["B-GEO", "R1 through R7", "OWE-01", "OWE-3387", "OWE-3388", "OWE-3389", "OWE-4546", "OWE-4547", "OWE-4548", "DER-01", "DER-102", "pointed initiality", "m9_bqnf_slice.md", RUST_MODULE] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    for s in &SPECS {
        assert!(section.contains(s.id), "atlas misses {}", s.id);
    }
    assert_clean_doc("atlas m9 passage", section);
    let test_src = read(TEST_RS);
    for s in &SPECS {
        let name = format!("fn {}_", s.id.to_ascii_lowercase().replace('-', "_"));
        assert!(test_src.contains(&name), "missing test {name}");
    }
    let _ = &w.spine;
}

fn require_node(id: &str) {
    let w = world();
    let s = spec(id);
    let (lean_file, module, receipt, source_hash, commit) = if s.ext {
        (WORK_EXT, "SnfRetirement.ExternalBqnf", EXT_RECEIPT, EXT_HASH, EXT_COMMIT)
    } else {
        (WORK_SLICE, "SnfRetirement.BqnfSlice", SLICE_RECEIPT, SLICE_HASH, SLICE_COMMIT)
    };
    let n = node(&w.dag, id);
    assert_eq!(n.g("bucket").as_str(), Some("DERIVED"), "{id}");
    assert_eq!(n.g("status_detail").as_str(), Some("LEAN4_AND_RUST_VERIFIED"), "{id}");
    assert_eq!(n.g("layer").as_str(), Some("4_LOCAL_GLOBAL_AND_L1_GEOMETRY"), "{id}");
    assert!(n.g("code").as_str().unwrap_or("").starts_with("SNF-M9-"), "{id} code");
    assert_eq!(strings(n.g("research_map_refs")), vec!["INTAKE-2026-11-16".to_string()]);
    assert_eq!(strings(n.g("holds_on")), vec!["S0_lean_core_host".to_string()]);
    assert!(n.g("defines_terms").items().is_empty(), "{id} must not declare admissions");
    let art = n.g("artifacts");
    assert_eq!(art.g("lean_file").as_str(), Some(lean_file), "{id}");
    assert_eq!(art.g("lean_module").as_str(), Some(module), "{id}");
    assert_eq!(art.g("receipt_json").as_str(), Some(receipt), "{id}");
    assert_eq!(strings(art.g("lean_theorems")), s.theorems.iter().map(|t| t.to_string()).collect::<Vec<_>>(), "{id}");
    assert_eq!(strings(art.g("rust_checks")), vec![TEST_RS.to_string()], "{id}");
    assert_eq!(strings(art.g("rust_modules")), vec![RUST_MODULE.to_string()], "{id} rust_modules");
    let docs = strings(art.g("doc_refs"));
    assert!(docs.contains(&NOTE.to_string()) && docs.contains(&RECEIPT.to_string()), "{id} docs");
    let title = n.g("title").as_str().unwrap_or("");
    let statement = n.g("statement").as_str().unwrap_or("");
    assert_clean_prose(&format!("{id} title"), title);
    assert_clean_prose(&format!("{id} statement"), statement);
    assert!(statement.contains(lean_file), "{id} does not name {lean_file}");
    assert!(statement.contains(commit) && statement.contains(source_hash), "{id} does not bind the source file");
    for thm in s.theorems {
        assert!(statement.contains(thm), "{id} statement misses {thm}");
    }
    if let Some(owe) = s.discharges {
        assert!(statement.contains(&format!("discharge {owe}")) || statement.contains(&format!("discharges {owe}")), "{id} does not name {owe}");
    }
    assert_eq!(w.spine.g("assignments").g(id).as_str(), Some("B-GEO"), "{id} is not on B-GEO");
    let section = ledger_section(&w.ledger, id);
    assert!(section.starts_with(title), "{id} ledger heading");
    assert!(section.contains(statement), "ledger misses the {id} statement");
    assert!(section.contains("**DERIVED** · `LEAN4_AND_RUST_VERIFIED` · Obstruction geometry"), "{id} ledger status");
    assert!(section.contains(&format!("- Rust modules: [{RUST_MODULE}](../{RUST_MODULE})")), "{id} ledger rust module");
    assert_clean_prose(&format!("{id} ledger section"), section);
    let rec = parsed(receipt);
    assert!(matches!(rec.g("verified"), &J::Bool(true)));
    assert_eq!(rec.g("toolchain").as_str(), Some("leanprover/lean4:v4.33.0"));
    assert_eq!(rec.g("source").as_str(), Some(lean_file));
    let bytes = Source::repo().read(lean_file).unwrap();
    assert_eq!(rec.g("source_sha256").as_str(), Some(sha256_hex(&bytes).as_str()));
    let lean = String::from_utf8(bytes).unwrap();
    for thm in s.theorems {
        let axioms = rec.g("dependencies").get(thm).unwrap_or_else(|| panic!("{id} receipt misses {thm}"));
        for ax in strings(axioms) {
            assert!(ax == "propext" || ax == "Quot.sound", "{id} {thm} has axiom {ax}");
        }
        assert!(declares(&lean, thm), "{lean_file} misses theorem {thm}");
    }
}

/// Deterministic pseudo-random values in -range..=range.
fn values(seed: u64, count: usize, range: i64) -> Vec<i64> {
    let mut x = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    (0..count)
        .map(|_| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((x >> 11) % (2 * range as u64 + 1)) as i64 - range
        })
        .collect()
}

fn potentials(bound: i64) -> Vec<[i64; 3]> {
    let mut out = Vec::new();
    for a in -bound..=bound {
        for b in -bound..=bound {
            for c in -bound..=bound {
                out.push([a, b, c]);
            }
        }
    }
    out
}

fn arrows3() -> Vec<Arrow> {
    let mut out = Vec::new();
    for src in 0..3 {
        for tgt in 0..3 {
            out.push(Arrow { src, tgt });
        }
    }
    out
}

/// A cochain on the arrows of {0, 1, 2} given by nine values, indexed src * 3 + tgt.
fn cochain(w: &[i64]) -> impl Fn(Arrow) -> i64 + '_ {
    move |a: Arrow| w[a.src * 3 + a.tgt]
}

fn coboundary(alpha: &[i64; 3]) -> impl Fn(Arrow) -> i64 + '_ {
    move |a: Arrow| d0(alpha, a).unwrap()
}

#[test]
fn der_10000_residual_zero_of_exact() {
    require_node("DER-10000");
    for alpha in potentials(6) {
        for a in arrows3() {
            assert_eq!(residual(&alpha, d0(&alpha, a).unwrap(), a), Ok(0), "{alpha:?} {a:?}");
        }
    }
    let big = [i64::MAX / 4, -(i64::MAX / 4), 7];
    assert_eq!(residual(&big, d0(&big, CYCLE3[0]).unwrap(), CYCLE3[0]), Ok(0));
    assert_eq!(residual(&[0, 1, 4], 0, Arrow { src: 1, tgt: 2 }), Ok(-3));
    assert_eq!(d0(&[i64::MIN, 1], Arrow { src: 0, tgt: 1 }), Err(BqnfError::Overflow));
    assert_eq!(d0(&[0, 1], Arrow { src: 0, tgt: 2 }), Err(BqnfError::VertexOutOfRange));
    let lean = read(WORK_SLICE);
    assert!(lean.contains("residual α (d0 α) e = 0"));
}

#[test]
fn der_10001_circulation_of_coboundary() {
    require_node("DER-10001");
    for alpha in potentials(6) {
        assert_eq!(circulation3(coboundary(&alpha)), Ok(0), "{alpha:?}");
    }
    for seed in 0..200 {
        let v = values(seed, 3, 1 << 60);
        let alpha = [v[0], v[1], v[2]];
        assert_eq!(circulation3(coboundary(&alpha)), Ok(0), "{alpha:?}");
    }
    assert_eq!(circulation3(|_| 1), Ok(3));
    assert_eq!(circulation3(|_| i64::MAX), Err(BqnfError::Overflow));
    let lean = read(WORK_SLICE);
    assert!(lean.contains("theorem circulation_of_coboundary (α : V3 → Int) : circulation (d0 α) = 0"));
}

#[test]
fn der_10002_nonzero_circulation_rules_out_potential() {
    require_node("DER-10002");
    assert_eq!(potential_repairs_cycle([1, 1, 1], 3), Ok(false));
    for alpha in potentials(2) {
        let omega = [d0(&alpha, CYCLE3[0]).unwrap(), d0(&alpha, CYCLE3[1]).unwrap(), d0(&alpha, CYCLE3[2]).unwrap()];
        assert_eq!(potential_repairs_cycle(omega, 2), Ok(true), "coboundary of {alpha:?}");
    }
    // On a box of cochains, a potential repairs the cycle exactly when the circulation is zero.
    for omega in potentials(2) {
        let circ = circulation3(|a| omega[CYCLE3.iter().position(|c| *c == a).unwrap()]).unwrap();
        assert_eq!(potential_repairs_cycle(omega, 4), Ok(circ == 0), "{omega:?} circulation {circ}");
    }
    let lean = read(WORK_SLICE);
    assert!(lean.contains("circulation ω ≠ 0"));
    assert!(lean.contains("¬ (∀ e : Arrow V3, residual α ω e = 0)"));
}

#[test]
fn der_10003_d1_d0_of_declared_face() {
    require_node("DER-10003");
    let faces: Vec<Tri> = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 1, 0], [1, 0, 2]]
        .iter()
        .map(|&[x, y, z]| Tri { a01: Arrow { src: x, tgt: y }, a12: Arrow { src: y, tgt: z }, a20: Arrow { src: z, tgt: x } })
        .collect();
    for alpha in potentials(5) {
        for t in &faces {
            assert!(is_declared_face(t));
            assert_eq!(d1_d0_on_declared_face(&alpha, t), Ok(0), "{alpha:?} {t:?}");
            assert_eq!(d1(coboundary(&alpha), t), Ok(0));
        }
    }
    let open = Tri { a01: Arrow { src: 0, tgt: 1 }, a12: Arrow { src: 1, tgt: 2 }, a20: Arrow { src: 2, tgt: 1 } };
    assert!(!is_declared_face(&open));
    assert_eq!(d1_d0_on_declared_face(&[1, 4, 9], &open), Err(BqnfError::NotADeclaredFace));
    assert_eq!(d1(coboundary(&[1, 4, 9]), &open), Ok(3));
    let lean = read(WORK_SLICE);
    assert!(lean.contains("d1 (d0 α) t = 0"));
    assert!(lean.contains("t.a01.tgt = t.a12.src"));
}

fn rows_of(seed: u64, len: usize) -> Vec<(&'static str, i64)> {
    const REGIONS: [&str; 3] = ["North", "South", "East"];
    values(seed, 2 * len, 50).chunks(2).map(|p| (REGIONS[p[0].unsigned_abs() as usize % 3], p[1])).collect()
}

#[test]
fn der_10004_insert_agrees_with_recomputed_group_sum() {
    require_node("DER-10004");
    for seed in 0..60 {
        let xs = rows_of(seed, (seed % 7) as usize);
        let ys = rows_of(seed + 1000, (seed % 5) as usize);
        let both: Vec<_> = xs.iter().chain(ys.iter()).copied().collect();
        for region in ["North", "South", "East", "West"] {
            assert_eq!(group_sum(&both, region).unwrap(), group_sum(&xs, region).unwrap() + group_sum(&ys, region).unwrap());
            for amount in [-7, 0, 11] {
                let mut inserted = xs.clone();
                inserted.push((region, amount));
                assert_eq!(group_sum(&inserted, region).unwrap(), group_sum(&xs, region).unwrap() + amount);
            }
        }
    }
    assert_eq!(group_sum(&[], "North"), Ok(0));
    assert_eq!(group_sum(&[("North", i64::MAX), ("North", 1)], "North"), Err(BqnfError::Overflow));
    let lean = read(WORK_SLICE);
    assert!(lean.contains("groupSum (xs ++ ys) region = groupSum xs region + groupSum ys region"));
    assert!(lean.contains("groupSum rows region + amount"));
}

#[test]
fn der_10005_d1_d0_does_not_determine_group_sum() {
    require_node("DER-10005");
    let statement = node(&world().dag, "DER-10005").g("statement").as_str().unwrap();
    assert!(statement.contains("The theorem does not relate the two conjuncts"));
    let face = Tri { a01: Arrow { src: 0, tgt: 1 }, a12: Arrow { src: 1, tgt: 2 }, a20: Arrow { src: 2, tgt: 0 } };
    for alpha in potentials(3) {
        assert_eq!(d1_d0_on_declared_face(&alpha, &face), Ok(0));
    }
    assert_ne!(group_sum(&[("North", 0)], "North"), group_sum(&[("North", 1)], "North"));
    let lean = read(WORK_SLICE);
    assert!(lean.contains("groupSum [(\"North\", 0)] \"North\" ≠ groupSum [(\"North\", 1)] \"North\""));
}

#[test]
fn der_10006_zero_defect_preserves() {
    require_node("DER-10006");
    let statement = node(&world().dag, "DER-10006").g("statement").as_str().unwrap();
    assert!(statement.contains("stated for all arguments (the source states only the closed instance route_transition false 0 false)"));
    for circ in -6..=6 {
        for ext in [false, true] {
            assert_eq!(route_transition(false, circ, ext), ReturnRoute::Preserve, "{circ} {ext}");
        }
    }
    assert_eq!(route_transition(false, i64::MIN, true), ReturnRoute::Preserve);
    let lean = read(WORK_EXT);
    assert!(lean.contains("theorem zero_defect_preserves (circ : Int) (hasExtension : Bool) :"));
    assert!(lean.contains("route_transition false circ hasExtension = BQNFReturnRoute.Preserve"));
}

#[test]
fn der_10007_repair_action() {
    require_node("DER-10007");
    let triangles = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1)];
    for alpha in potentials(4) {
        for &(v0, v1, v2) in &triangles {
            assert_eq!(d1_triangle(coboundary(&alpha), v0, v1, v2), Ok(0), "{alpha:?}");
        }
    }
    for seed in 0..120 {
        let w = values(seed, 9, 40);
        let ab = values(seed + 5000, 6, 40);
        let (alpha, beta) = ([ab[0], ab[1], ab[2]], [ab[3], ab[4], ab[5]]);
        let sum = [alpha[0] + beta[0], alpha[1] + beta[1], alpha[2] + beta[2]];
        let omega = cochain(&w);
        for a in arrows3() {
            let once = residual(&beta, omega(a), a).unwrap();
            assert_eq!(residual(&alpha, once, a), residual(&sum, omega(a), a), "composition at {a:?}");
            assert_eq!(residual(&[0, 0, 0], omega(a), a), Ok(omega(a)), "identity at {a:?}");
        }
        let repaired = |a: Arrow| residual(&alpha, omega(a), a).unwrap();
        for &(v0, v1, v2) in &triangles {
            assert_eq!(d1_triangle(&repaired, v0, v1, v2), d1_triangle(&omega, v0, v1, v2), "d1 preserved");
        }
    }
    let lean = read(WORK_EXT);
    assert!(lean.contains("residual α (residual β ω) e = residual (fun v => α v + β v) ω e"));
    assert!(lean.contains("d1t (residual α ω) t = d1t ω t"));
}

#[test]
fn der_10008_circulation_invariant_under_repairs() {
    require_node("DER-10008");
    for seed in 0..80 {
        let w = values(seed, 9, 30);
        let omega = cochain(&w);
        let before = circulation3(&omega).unwrap();
        for alpha in potentials(2) {
            assert_eq!(circulation3(|a| residual(&alpha, omega(a), a).unwrap()), Ok(before), "{alpha:?}");
        }
    }
    let lean = read(WORK_EXT);
    assert!(lean.contains("circulation (residual α ω) = circulation ω"));
}

#[test]
fn der_10009_scalar_mean_is_not_sufficient() {
    require_node("DER-10009");
    let three = MeanRatio { num: 3, den: 1 };
    let (a, b) = ([1, 5], [2, 3, 4]);
    assert!(mean(&a).unwrap().unwrap().eqv(&three));
    assert!(mean(&b).unwrap().unwrap().eqv(&three));
    let a9 = mean(&[1, 5, 9]).unwrap().unwrap();
    let b9 = mean(&[2, 3, 4, 9]).unwrap().unwrap();
    assert_eq!((a9, b9), (MeanRatio { num: 15, den: 3 }, MeanRatio { num: 18, den: 4 }));
    assert!(!a9.eqv(&b9));
    // No ratio an update rule could return from (3, 9) equals both updated means.
    for den in 1..=24u64 {
        for num in -200..=200 {
            let r = MeanRatio { num, den };
            assert!(!(r.eqv(&a9) && r.eqv(&b9)), "{r:?}");
        }
    }
    assert_eq!(mean(&[]), Ok(None));
}

#[test]
fn der_10010_sum_count_report() {
    require_node("DER-10010");
    let statement = node(&world().dag, "DER-10010").g("statement").as_str().unwrap();
    assert!(statement.contains("stated for all histories (the source states closed instances)"));
    assert_ne!(report(&[1, 5]), report(&[2, 3, 4]));
    for seed in 0..150 {
        let xs = values(seed, (seed % 6) as usize, 1000);
        let ys = values(seed + 77, (seed % 4) as usize, 1000);
        let vs = values(seed + 999, 2, 1000);
        let (v, w) = (vs[0], vs[1]);
        let cat = |mid: &[i64]| -> Vec<i64> { xs.iter().chain(mid).chain(ys.iter()).copied().collect() };
        let with_v = cat(&[v]);
        let mut appended = xs.clone();
        appended.push(v);
        assert_eq!(apply_insert(report(&xs).unwrap(), v), report(&appended), "insert");
        assert_eq!(apply_update(report(&with_v).unwrap(), v, w), report(&cat(&[w])), "update");
        assert_eq!(apply_delete(report(&with_v).unwrap(), v), Ok(Some(report(&cat(&[])).unwrap())), "delete");
    }
    assert_eq!(apply_delete(report(&[]).unwrap(), 4), Ok(None));
    assert_eq!(apply_insert(SumCount { sum: i64::MAX, count: 1 }, 1), Err(BqnfError::Overflow));
    let lean = read(WORK_EXT);
    assert!(lean.contains("theorem extended_insert_sound (xs : List Int) (v : Int) :"));
    assert!(lean.contains("theorem extended_delete_sound (xs ys : List Int) (v : Int) :"));
}

#[test]
fn der_10011_balanced_defect() {
    require_node("DER-10011");
    for ext in [false, true] {
        assert_eq!(route_transition(true, 0, ext), ReturnRoute::UnresolvedResidual);
    }
    assert_eq!(circulation3(balanced_defect), Ok(0));
    assert_eq!(residual(&[0, 0, 0], balanced_defect(CYCLE3[0]), CYCLE3[0]), Ok(1));
    for a in CYCLE3 {
        assert_eq!(residual(&BALANCED_POTENTIAL, balanced_defect(a), a), Ok(0), "{a:?}");
    }
    let omega = [balanced_defect(CYCLE3[0]), balanced_defect(CYCLE3[1]), balanced_defect(CYCLE3[2])];
    assert_eq!(omega, [1, -1, 0]);
    assert_eq!(potential_repairs_cycle(omega, 1), Ok(true));
}

#[test]
fn der_10012_obstruction_routes() {
    require_node("DER-10012");
    for circ in (-6..=6).filter(|c| *c != 0).chain([i64::MIN, i64::MAX]) {
        assert_eq!(route_transition(true, circ, true), ReturnRoute::ExtendedRegime, "{circ}");
        assert_eq!(route_transition(true, circ, false), ReturnRoute::RetainRemainder(circ), "{circ}");
    }
    let lean = read(WORK_EXT);
    assert!(lean.contains("route_transition true circ false = BQNFReturnRoute.RetainRemainder circ"));
}
