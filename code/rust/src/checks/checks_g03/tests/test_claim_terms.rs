//! Milestone 10.1 (DER-13000): engine claims checked by the DAG validator.
//!
//! Each case builds claims, splices them into the canonical DAG and runs the full
//! validator (`checks_g03::validate::validate_dag_data`). The differential test compares
//! the one-claim terms check `local_terms_ok` (the Rust mirror of Lean `nodeOk` in
//! `lean4/Reasoning/ClaimTerms.lean`) with the validator on a family of mutations.

use checks_g03::claim_terms::{
    admit, admit_with_links, local_terms_ok, receipts_current, required_links, Bucket, Claim, Link, Receipt,
    Terms,
};
use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::validate::{validate_dag_data, Options};

const THIS_CHECK: &str = "code/rust/src/checks/checks_g03/tests/test_claim_terms.rs";
const IMAGINED_TERM: &str = "parseval_l2_pairing_terms";

fn canonical() -> J {
    J::parse(&Source::repo().read_text("dag/derivation_dag.json").unwrap()).unwrap()
}

fn receipt() -> Receipt {
    Receipt::record(&Source::repo(), THIS_CHECK).unwrap()
}

fn claim(id: &str, bucket: Bucket, terms: &[&str], with_receipt: bool) -> Claim {
    Claim {
        id: id.to_string(),
        code: format!("ENGINE-CLAIM-{id}"),
        title: "An engine claim held on its stated terms".to_string(),
        statement: "The engine reports that the replayed check returned the recorded verdict on the stated terms."
            .to_string(),
        bucket,
        holds_on: Terms::of(terms),
        receipt: if with_receipt { Some(receipt()) } else { None },
    }
}

fn derived(id: &str) -> Claim {
    claim(id, Bucket::Derived, &["S0_lean_core_host"], true)
}

fn refused(result: Result<checks_g03::validate::Summary, String>, expect: &str) {
    let err = result.expect_err("the claim was accepted");
    assert!(err.contains(expect), "refused, but not with {expect:?}: {err}");
}

#[test]
fn derived_claim_with_receipt_is_admitted_by_the_dag_validator() {
    let src = Source::repo();
    let dag = canonical();
    let before = validate_dag_data(&dag, &src, Options::default()).unwrap();
    let c = derived("DER-13090");
    let links = required_links(&dag, &c);
    assert_eq!(links, vec![Link { from: "OWE-01".into(), to: "DER-13090".into() }]);
    let after = admit(&src, &dag, &[c]).unwrap();
    assert_eq!(after.total_nodes, before.total_nodes + 1);
    assert_eq!(after.total_edges, before.total_edges + 1);
    assert_eq!(after.supplies_terms_edges, before.supplies_terms_edges + 1);
    assert_eq!(after.bucket_counts["DERIVED"], before.bucket_counts["DERIVED"] + 1);
}

#[test]
fn a_batch_of_claims_on_several_owed_terms_is_admitted() {
    let src = Source::repo();
    let dag = canonical();
    let claims = vec![
        derived("DER-13091"),
        claim("OWE-11090", Bucket::Owed, &["S0_lean_core_host", "S1_off_diagonal_pair_witness"], false),
        claim("IMG-13092", Bucket::Imagined, &[IMAGINED_TERM, "S0_lean_core_host"], false),
    ];
    let summary = admit(&src, &dag, &claims).unwrap();
    assert!(summary.valid);
}

#[test]
fn owed_claim_on_an_imagined_term_is_refused() {
    let src = Source::repo();
    refused(
        admit(&src, &canonical(), &[claim("OWE-11091", Bucket::Owed, &[IMAGINED_TERM], false)]),
        "cannot depend on admission",
    );
}

#[test]
fn unknown_term_is_refused() {
    let src = Source::repo();
    refused(
        admit(&src, &canonical(), &[claim("DER-13093", Bucket::Derived, &["S0_lean_core_host", "no_such_terms"], true)]),
        "unresolved admission identifier",
    );
}

#[test]
fn claim_with_no_terms_is_refused() {
    let src = Source::repo();
    refused(admit(&src, &canonical(), &[claim("OWE-11092", Bucket::Owed, &[], false)]), "holds_on");
}

#[test]
fn missing_and_extra_links_are_refused() {
    let src = Source::repo();
    let dag = canonical();
    let c = derived("DER-13094");
    refused(admit_with_links(&src, &dag, &[c.clone()], &[]), "missing required 'supplies_terms'");
    let extra = vec![
        Link { from: "OWE-01".into(), to: "DER-13094".into() },
        Link { from: "OWE-02".into(), to: "DER-13094".into() },
    ];
    refused(admit_with_links(&src, &dag, &[c], &extra), "not matching its declared holds_on");
}

#[test]
fn derived_claim_without_receipt_is_refused_twice() {
    let src = Source::repo();
    let dag = canonical();
    let c = claim("DER-13095", Bucket::Derived, &["S0_lean_core_host"], false);
    refused(admit(&src, &dag, &[c.clone()]), "has no receipt");
    // the validator alone also refuses it: a derived node must bind a check
    let nodes = vec![checks_g03::claim_terms::node_json(&c)];
    let spliced = checks_g03::claim_terms::splice(&dag, &nodes, &required_links(&dag, &c));
    refused(validate_dag_data(&spliced, &src, Options::default()), "must bind to verified Lean theorems or Rust checks");
}

#[test]
fn changed_or_transplanted_receipt_is_refused() {
    let src = Source::repo();
    let dag = canonical();
    let mut c = derived("DER-13096");
    c.receipt.as_mut().unwrap().sha256 = "0".repeat(64);
    refused(admit(&src, &dag, &[c.clone()]), "receipt digest does not match");
    // a digest recorded for one check, transplanted onto another check
    let mut t = derived("DER-13096");
    t.receipt.as_mut().unwrap().check = "code/rust/src/checks/checks_g03/tests/test_dag_mutations.rs".into();
    refused(admit(&src, &dag, &[t]), "receipt digest does not match");
    let mut m = derived("DER-13096");
    m.receipt.as_mut().unwrap().check = "code/rust/src/checks/checks_g03/tests/no_such_check.rs".into();
    refused(receipts_current(&src, &[m]).map(|_| unreachable!()), "receipt");
}

#[test]
fn hygiene_words_and_dangling_ids_in_a_claim_are_refused() {
    let src = Source::repo();
    let dag = canonical();
    let mut c = derived("DER-13097");
    c.statement = "This proves the engine is right.".into();
    refused(admit(&src, &dag, &[c]), "Claim Hygiene forbidden term");
    let mut d = derived("DER-13097");
    d.statement = "Follows from DER-99999 on the stated terms.".into();
    refused(admit(&src, &dag, &[d]), "Dangling node reference");
}

#[test]
fn the_same_claim_counted_twice_is_refused() {
    let src = Source::repo();
    refused(admit(&src, &canonical(), &[derived("DER-13098"), derived("DER-13098")]), "Duplicate node id");
}

/// Lean `edge_into_base_breaks`: a claim that passes on its own, with one more link that
/// ends at a base node, breaks that base node.
#[test]
fn a_link_into_a_base_node_breaks_the_base() {
    let src = Source::repo();
    let dag = canonical();
    let c = claim("OWE-11093", Bucket::Owed, &["S0_lean_core_host"], false);
    let mut links = required_links(&dag, &c);
    assert!(local_terms_ok(&dag, &[c.clone()], &links, &c));
    links.push(Link { from: "OWE-11093".into(), to: "DER-709".into() });
    refused(admit_with_links(&src, &dag, &[c], &links), "DER-709");
}

/// The one-claim terms check agrees with the full validator on every terms mutation.
#[test]
fn local_terms_check_agrees_with_the_validator() {
    let src = Source::repo();
    let dag = canonical();
    let id = "DER-13099";
    let good = derived(id);
    let host = Link { from: "OWE-01".into(), to: id.into() };
    let other = Link { from: "OWE-02".into(), to: id.into() };
    let cases: Vec<(&str, Claim, Vec<Link>)> = vec![
        ("good", good.clone(), vec![host.clone()]),
        ("no link", good.clone(), vec![]),
        ("extra link", good.clone(), vec![host.clone(), other.clone()]),
        ("wrong link", good.clone(), vec![other.clone()]),
        ("unknown term", claim(id, Bucket::Derived, &["S0_lean_core_host", "zz_terms"], true), vec![host.clone()]),
        ("no receipt", claim(id, Bucket::Derived, &["S0_lean_core_host"], false), vec![host.clone()]),
        ("owed on imagined", claim("OWE-11094", Bucket::Owed, &[IMAGINED_TERM], false), vec![]),
        ("imagined on imagined", claim("IMG-13099", Bucket::Imagined, &[IMAGINED_TERM], false), vec![]),
        (
            "imagined on imagined, with a link",
            claim("IMG-13099", Bucket::Imagined, &[IMAGINED_TERM], false),
            vec![Link { from: "IMG-03".into(), to: "IMG-13099".into() }],
        ),
        (
            "two owed terms",
            claim(id, Bucket::Derived, &["S0_lean_core_host", "S1_off_diagonal_pair_witness"], true),
            vec![host.clone(), other.clone()],
        ),
        (
            "two owed terms, one link",
            claim(id, Bucket::Derived, &["S0_lean_core_host", "S1_off_diagonal_pair_witness"], true),
            vec![host.clone()],
        ),
    ];
    let mut accepted = 0;
    for (label, c, links) in cases {
        let local = local_terms_ok(&dag, &[c.clone()], &links, &c);
        let full = admit_with_links(&src, &dag, &[c], &links);
        assert_eq!(local, full.is_ok(), "{label}: local={local}, validator={full:?}");
        accepted += local as usize;
    }
    assert_eq!(accepted, 3, "good, imagined on imagined, two owed terms");
}
