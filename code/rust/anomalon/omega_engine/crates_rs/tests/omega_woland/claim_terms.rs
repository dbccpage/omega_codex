//! Engine claims on their terms (port of omega_codex DER-13000).
//!
//! Defects each test exists to catch: a claim admitted on an unknown term, with a
//! missing or extra `supplies_terms` link, with a missing, changed or transplanted
//! receipt, an owed claim leaning on an imagined provider, an imagined provider
//! asked for a link, the same claim counted twice, and a link into an existing
//! node, which would make the one-claim check disagree with a whole-book recheck.
//! The fixtures and verdicts are those of `lean4/Reasoning/ClaimTerms.lean`.
//! The oracle in `whole_book_ok` is written here and shares no code with the module.
//! AuthorityEffect: None.

use omega_woland::claim_terms::{
    admit, check_claim, required_links, Bucket, Claim, ClaimReceipt, Link, Terms, TermsBook,
};
use omega_woland::receipt::ReceiptStatus;
use serde_json::json;
use std::collections::BTreeSet;

const CHECK: &str = "checks/claim_terms_check.rs";
const CHECK_BYTES: &[u8] = b"fn check() { assert_eq!(2 + 2, 4); }";

fn read(path: &str) -> Option<Vec<u8>> {
    match path {
        CHECK => Some(CHECK_BYTES.to_vec()),
        "checks/other.rs" => Some(b"fn other() {}".to_vec()),
        _ => None,
    }
}

fn receipt() -> ClaimReceipt {
    ClaimReceipt::record(CHECK, CHECK_BYTES)
}

fn claim(id: &str, bucket: Bucket, terms: &[&str], with_receipt: bool) -> Claim {
    Claim {
        id: id.into(),
        bucket,
        holds_on: Terms::new(terms),
        receipt: with_receipt.then(receipt),
    }
}

fn link(from: &str, to: &str) -> Link {
    Link {
        from: from.into(),
        to: to.into(),
    }
}

/// A book node with the terms it holds on, for the whole-book oracle.
struct Base {
    nodes: Vec<(&'static str, Bucket, Vec<&'static str>)>,
    catalog: Vec<(&'static str, &'static str)>,
    links: Vec<(&'static str, &'static str)>,
}

/// Lean `base` and `withImagined`: N1 owed supplies T100, N2 derived on T100,
/// T200 catalogued to the absent N9, N4 imagined on T100 supplies T400.
fn lean_base() -> Base {
    Base {
        nodes: vec![
            ("N1", Bucket::Owed, vec!["T100"]),
            ("N2", Bucket::Derived, vec!["T100"]),
            ("N4", Bucket::Imagined, vec!["T100"]),
        ],
        catalog: vec![("T100", "N1"), ("T200", "N9"), ("T400", "N4")],
        links: vec![("N1", "N2"), ("N1", "N4")],
    }
}

fn book_of(b: &Base) -> TermsBook {
    let mut book = TermsBook::new();
    for (id, bucket, _) in &b.nodes {
        book.add_node(id, *bucket).unwrap();
    }
    for (t, p) in &b.catalog {
        book.add_term(t, p).unwrap();
    }
    book
}

/// Independent oracle: Lean `bookOk` over every node, book and claims together.
fn whole_book_ok(b: &Base, claims: &[Claim], links: &[Link]) -> bool {
    let mut nodes: Vec<(String, Bucket, Vec<String>, bool)> = b
        .nodes
        .iter()
        .map(|(i, k, t)| {
            (
                i.to_string(),
                *k,
                t.iter().map(|s| s.to_string()).collect(),
                true,
            )
        })
        .collect();
    for c in claims {
        nodes.push((
            c.id.clone(),
            c.bucket,
            c.holds_on.ids().to_vec(),
            c.receipt.is_some(),
        ));
    }
    let mut all_links: Vec<(String, String)> = b
        .links
        .iter()
        .map(|(f, t)| (f.to_string(), t.to_string()))
        .collect();
    all_links.extend(links.iter().map(|l| (l.from.clone(), l.to.clone())));
    let bucket_of = |id: &str| nodes.iter().find(|n| n.0 == id).map(|n| n.1);
    let provider = |t: &str| {
        b.catalog
            .iter()
            .find(|(x, _)| *x == t)
            .map(|(_, p)| p.to_string())
    };
    let ids: Vec<&String> = nodes.iter().map(|n| &n.0).collect();
    if ids.iter().collect::<BTreeSet<_>>().len() != ids.len() {
        return false;
    }
    nodes.iter().all(|(id, k, terms, has_receipt)| {
        if terms.is_empty() || (*k == Bucket::Derived && !has_receipt) {
            return false;
        }
        let mut req = BTreeSet::new();
        for t in terms {
            let Some(p) = provider(t) else { return false };
            let Some(pk) = bucket_of(&p) else {
                return false;
            };
            if *k != Bucket::Imagined && pk != Bucket::Owed {
                return false;
            }
            if &p != id && pk == Bucket::Owed {
                req.insert(p);
            }
        }
        let inc: BTreeSet<String> = all_links
            .iter()
            .filter(|(_, to)| to == id)
            .map(|(f, _)| f.clone())
            .collect();
        req == inc
    })
}

fn verdict(claims: &[Claim], links: &[Link]) -> Result<(), &'static str> {
    let r = admit(&book_of(&lean_base()), claims, links, &read);
    match r.status {
        ReceiptStatus::Pass => Ok(()),
        _ => Err(r.code),
    }
}

#[test]
fn lean_fixtures_get_the_lean_verdicts() {
    let derived = claim("N3", Bucket::Derived, &["T100"], true);
    assert_eq!(
        verdict(std::slice::from_ref(&derived), &[link("N1", "N3")]),
        Ok(())
    );
    assert_eq!(
        verdict(
            &[claim("N3", Bucket::Derived, &["T100", "T300"], true)],
            &[link("N1", "N3")]
        ),
        Err("CLAIM_TERM_UNRESOLVED")
    );
    assert_eq!(
        verdict(std::slice::from_ref(&derived), &[]),
        Err("CLAIM_LINK_MISSING")
    );
    assert_eq!(
        verdict(
            std::slice::from_ref(&derived),
            &[link("N1", "N3"), link("N2", "N3")]
        ),
        Err("CLAIM_LINK_EXTRA")
    );
    assert_eq!(
        verdict(
            &[claim("N3", Bucket::Derived, &["T100"], false)],
            &[link("N1", "N3")]
        ),
        Err("CLAIM_DERIVED_WITHOUT_RECEIPT")
    );
    assert_eq!(
        verdict(&[claim("N3", Bucket::Owed, &[], false)], &[]),
        Err("CLAIM_NO_TERMS")
    );
    assert_eq!(
        verdict(
            &[claim("N3", Bucket::Owed, &["T400"], false)],
            &[link("N4", "N3")]
        ),
        Err("CLAIM_PROVIDER_BUCKET")
    );
    assert_eq!(
        verdict(&[claim("N3", Bucket::Imagined, &["T400"], false)], &[]),
        Ok(())
    );
    assert_eq!(
        verdict(
            &[claim("N3", Bucket::Imagined, &["T400"], false)],
            &[link("N4", "N3")]
        ),
        Err("CLAIM_LINK_EXTRA")
    );
    assert_eq!(
        verdict(
            &[claim("N3", Bucket::Owed, &["T200"], false)],
            &[link("N9", "N3")]
        ),
        Err("CLAIM_PROVIDER_ABSENT")
    );
    // Lean edge_into_base_breaks: the claim passes alone; one more link into N2 is refused.
    let book = {
        let mut b = book_of(&lean_base());
        b.add_node("N3", Bucket::Derived).unwrap();
        b
    };
    assert_eq!(check_claim(&book, &[link("N1", "N3")], &derived), Ok(()));
    assert_eq!(
        verdict(&[derived], &[link("N1", "N3"), link("N3", "N2")]),
        Err("CLAIM_LINK_INTO_BOOK")
    );
}

#[test]
fn receipts_are_reread() {
    let mut stale = claim("N3", Bucket::Derived, &["T100"], false);
    stale.receipt = Some(ClaimReceipt::record(
        CHECK,
        b"fn check() { assert_eq!(2 + 2, 5); }",
    ));
    assert_eq!(
        verdict(&[stale], &[link("N1", "N3")]),
        Err("CLAIM_RECEIPT_STALE")
    );
    let mut moved = claim("N3", Bucket::Derived, &["T100"], false);
    moved.receipt = Some(receipt().transplanted_to("checks/other.rs"));
    assert_eq!(
        verdict(&[moved], &[link("N1", "N3")]),
        Err("CLAIM_RECEIPT_STALE")
    );
    let mut gone = claim("N3", Bucket::Derived, &["T100"], false);
    gone.receipt = Some(receipt().transplanted_to("checks/missing.rs"));
    assert_eq!(
        verdict(&[gone], &[link("N1", "N3")]),
        Err("CLAIM_RECEIPT_UNREADABLE")
    );
}

#[test]
fn the_same_claim_counted_twice_is_refused() {
    let c = claim("N3", Bucket::Derived, &["T100"], true);
    assert_eq!(
        verdict(&[c.clone(), c], &[link("N1", "N3")]),
        Err("CLAIM_DUPLICATE_NODE")
    );
    assert_eq!(
        verdict(&[claim("N2", Bucket::Owed, &["T100"], false)], &[]),
        Err("CLAIM_DUPLICATE_NODE")
    );
}

#[test]
fn refused_duplicate_nodes_preserve_the_book_and_its_verdict() {
    let mut book = book_of(&lean_base());
    let before = book.clone();
    let c = claim("N3", Bucket::Owed, &["T400"], false);
    assert_eq!(
        admit(&book, std::slice::from_ref(&c), &[], &read).code,
        "CLAIM_PROVIDER_BUCKET"
    );

    for bucket in [Bucket::Owed, Bucket::Derived, Bucket::Imagined] {
        assert_eq!(
            book.add_node("N4", bucket).unwrap_err().code,
            "CLAIM_DUPLICATE_NODE"
        );
        assert_eq!(book, before);
        assert_eq!(
            admit(&book, std::slice::from_ref(&c), &[], &read).code,
            "CLAIM_PROVIDER_BUCKET"
        );
    }
}

#[test]
fn refused_duplicate_terms_preserve_the_book_and_its_verdict() {
    let mut book = book_of(&lean_base());
    let before = book.clone();
    let c = claim("N3", Bucket::Owed, &["T400"], false);
    assert_eq!(
        admit(&book, std::slice::from_ref(&c), &[], &read).code,
        "CLAIM_PROVIDER_BUCKET"
    );

    for provider in ["N1", "N2", "N4", "absent"] {
        assert_eq!(
            book.add_term("T400", provider).unwrap_err().code,
            "CLAIM_DUPLICATE_TERM"
        );
        assert_eq!(book, before);
        assert_eq!(
            admit(&book, std::slice::from_ref(&c), &[], &read).code,
            "CLAIM_PROVIDER_BUCKET"
        );
    }
}

/// Every claim over the terms {T100, T200, T300, T400}, every bucket, with and without
/// a receipt, and every set of links from {N1, N2, N4, N9} into the claim: the
/// engine verdict equals the whole-book recheck. 16 * 3 * 2 * 16 = 1536 cases.
#[test]
fn one_claim_check_agrees_with_whole_book_recheck() {
    let base = lean_base();
    let terms = ["T100", "T200", "T300", "T400"];
    let sources = ["N1", "N2", "N4", "N9"];
    let (mut cases, mut admitted) = (0usize, 0usize);
    for tmask in 0u32..16 {
        let ts: Vec<&str> = (0..4)
            .filter(|i| tmask >> i & 1 == 1)
            .map(|i| terms[i])
            .collect();
        for bucket in [Bucket::Derived, Bucket::Owed, Bucket::Imagined] {
            for with_receipt in [false, true] {
                for lmask in 0u32..16 {
                    let c = claim("N3", bucket, &ts, with_receipt);
                    let links: Vec<Link> = (0..4)
                        .filter(|i| lmask >> i & 1 == 1)
                        .map(|i| link(sources[i], "N3"))
                        .collect();
                    let engine = verdict(std::slice::from_ref(&c), &links).is_ok();
                    assert_eq!(
                        engine,
                        whole_book_ok(&base, &[c], &links),
                        "terms {ts:?} {bucket:?} links {lmask:04b}"
                    );
                    cases += 1;
                    admitted += engine as usize;
                }
            }
        }
    }
    assert_eq!(cases, 1536);
    // T100 alone with the link from N1: derived with a receipt, owed twice, imagined twice (5);
    // T400 alone, imagined, no link (2); T100 and T400, imagined, link from N1 (2).
    // No term set with T200 or T300 passes, nor the empty one.
    assert_eq!(admitted, 9);
}

#[test]
fn book_reads_the_omega_codex_dag_shape() {
    let dag = json!({
        "terms_catalog": {"S0_lean_core_host": "OWE-01", "S1_off_diagonal_pair_witness": "OWE-02",
                           "parseval_l2_pairing_terms": "IMG-03"},
        "nodes": [{"id": "OWE-01", "bucket": "OWED"}, {"id": "OWE-02", "bucket": "OWED"},
                  {"id": "IMG-03", "bucket": "IMAGINED"}, {"id": "DER-709", "bucket": "DERIVED"}]
    });
    let book = TermsBook::from_dag_json(&dag).unwrap();
    let c = claim(
        "DER-13001",
        Bucket::Derived,
        &["S0_lean_core_host", "S1_off_diagonal_pair_witness"],
        true,
    );
    let links = required_links(&book, &c);
    assert_eq!(
        links,
        vec![link("OWE-01", "DER-13001"), link("OWE-02", "DER-13001")]
    );
    assert_eq!(
        admit(&book, std::slice::from_ref(&c), &links, &read).status,
        ReceiptStatus::Pass
    );
    assert_eq!(
        admit(&book, &[c], &links[..1], &read).code,
        "CLAIM_LINK_MISSING"
    );
    let img = claim(
        "IMG-13002",
        Bucket::Imagined,
        &["parseval_l2_pairing_terms"],
        false,
    );
    assert!(required_links(&book, &img).is_empty());
    assert_eq!(admit(&book, &[img], &[], &read).status, ReceiptStatus::Pass);
    let bad = json!({"terms_catalog": {"x": 1}, "nodes": []});
    assert_eq!(
        TermsBook::from_dag_json(&bad).unwrap_err().code,
        "CLAIM_DAG_SHAPE"
    );
}
