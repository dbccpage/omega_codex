//! Engine claims with terms and a receipt, checked by the DAG terms rules.
//!
//! Port of omega_codex DER-13000 (`lean4/Reasoning/ClaimTerms.lean`,
//! `code/rust/checks/checks_g03/src/claim_terms.rs`). A claim the engine reports
//! has a bucket, the terms it holds on (`holds_on`) and, when it is derived, a
//! receipt: a check identifier and the SHA-256 of supplied check bytes. A
//! [`TermsBook`] holds the terms catalog (term to provider node) and the bucket
//! of every node, read from the omega_codex DAG JSON with
//! [`TermsBook::from_dag_json`].
//!
//! [`check_claim`] is the Lean `nodeOk` for one claim: non-empty terms, a
//! receipt on a derived claim, every term resolved, every provider a node and,
//! unless the claim is imagined, owed, and the `supplies_terms` links ending at
//! the claim coming from exactly its owed providers other than itself. An
//! imagined provider owes no link. [`admit`] also refuses a link that ends at a
//! node already in the book: that is the side condition of Lean
//! `splice_ok_iff`. That equivalence also requires an already-valid base book
//! and concerns only its terms rules. [`TermsBook::from_dag_json`] loads a
//! projection; it does not validate the base DAG or invoke the full DAG validator.
//! Each receipt is re-read through a caller-supplied reader, and changed bytes
//! are refused. Identical bytes under a different check identifier still match.
//!
//! A pass covers the submitted terms and check-content consistency. Recording
//! a receipt does not execute its check, attest a result, or bind the check to
//! the claim's statement or an issuer. Those obligations remain with the caller.
//! It is not acceptance of the claim's statement and not authorization.
//! AuthorityEffect: None.

use crate::receipt::Receipt;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bucket {
    Derived,
    Owed,
    Imagined,
}

impl Bucket {
    pub fn parse(text: &str) -> Option<Bucket> {
        match text {
            "DERIVED" => Some(Bucket::Derived),
            "OWED" => Some(Bucket::Owed),
            "IMAGINED" => Some(Bucket::Imagined),
            _ => None,
        }
    }
}

/// The terms a claim holds on, as identifiers of the terms catalog.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms(Vec<String>);

impl Terms {
    pub fn new<S: AsRef<str>>(ids: &[S]) -> Terms {
        Terms(ids.iter().map(|s| s.as_ref().to_string()).collect())
    }
    pub fn ids(&self) -> &[String] {
        &self.0
    }
}

/// A check identifier and the SHA-256 of supplied bytes.
/// [`ClaimReceipt::record`] hashes the bytes; it does not execute the check or
/// attest an execution result, a claim binding, or an issuer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimReceipt {
    check: String,
    sha256: String,
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

impl ClaimReceipt {
    pub fn record(check: &str, bytes: &[u8]) -> ClaimReceipt {
        ClaimReceipt {
            check: check.to_string(),
            sha256: sha256_hex(bytes),
        }
    }
    pub fn check(&self) -> &str {
        &self.check
    }
    pub fn sha256(&self) -> &str {
        &self.sha256
    }
    /// The same digest named against another check, for content-mismatch tests.
    /// A new identifier with identical bytes remains content-equivalent.
    pub fn transplanted_to(&self, other_check: &str) -> ClaimReceipt {
        ClaimReceipt {
            check: other_check.to_string(),
            sha256: self.sha256.clone(),
        }
    }
    /// Reconstruct a previously recorded `(check, sha256)` pair from wire inputs
    /// without hashing bytes; callers must still bind the slot and re-read raw bytes.
    pub fn from_recorded_digest(check: &str, sha256: &str) -> Result<ClaimReceipt, ClaimTermsRefusal> {
        if check.trim().is_empty() {
            return Err(refuse("CLAIM_RECEIPT_INVALID", "check path must be non-empty"));
        }
        let valid_hex = sha256.len() == 64
            && sha256
                .bytes()
                .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'));
        if !valid_hex {
            return Err(refuse(
                "CLAIM_RECEIPT_INVALID",
                format!("sha256 must be lowercase 64-hex, got {sha256}"),
            ));
        }
        Ok(ClaimReceipt {
            check: check.to_string(),
            sha256: sha256.to_string(),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub id: String,
    pub bucket: Bucket,
    pub holds_on: Terms,
    pub receipt: Option<ClaimReceipt>,
}

/// A `supplies_terms` link from a provider to the node that holds on its term.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Link {
    pub from: String,
    pub to: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimTermsRefusal {
    pub code: &'static str,
    pub detail: String,
}

fn refuse(code: &'static str, detail: impl Into<String>) -> ClaimTermsRefusal {
    ClaimTermsRefusal {
        code,
        detail: detail.into(),
    }
}

/// Terms catalog and node buckets.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TermsBook {
    catalog: BTreeMap<String, String>,
    buckets: BTreeMap<String, Bucket>,
}

impl TermsBook {
    pub fn new() -> TermsBook {
        TermsBook::default()
    }

    /// Add a node; a second node with the same id is refused without changing the book.
    pub fn add_node(&mut self, id: &str, bucket: Bucket) -> Result<(), ClaimTermsRefusal> {
        match self.buckets.entry(id.to_string()) {
            Entry::Vacant(entry) => {
                entry.insert(bucket);
                Ok(())
            }
            Entry::Occupied(_) => Err(refuse("CLAIM_DUPLICATE_NODE", id)),
        }
    }

    /// Catalogue a term to its provider; a duplicate is refused without changing the book.
    pub fn add_term(&mut self, term: &str, provider: &str) -> Result<(), ClaimTermsRefusal> {
        match self.catalog.entry(term.to_string()) {
            Entry::Vacant(entry) => {
                entry.insert(provider.to_string());
                Ok(())
            }
            Entry::Occupied(_) => Err(refuse("CLAIM_DUPLICATE_TERM", term)),
        }
    }

    pub fn provider(&self, term: &str) -> Option<&str> {
        self.catalog.get(term).map(String::as_str)
    }

    pub fn bucket(&self, id: &str) -> Option<Bucket> {
        self.buckets.get(id).copied()
    }

    /// Read `terms_catalog` and `nodes[].{id,bucket}` of an omega_codex DAG.
    /// This projection does not establish that the base DAG passes its validator.
    pub fn from_dag_json(dag: &Value) -> Result<TermsBook, ClaimTermsRefusal> {
        let mut book = TermsBook::new();
        let catalog = dag
            .get("terms_catalog")
            .and_then(Value::as_object)
            .ok_or_else(|| refuse("CLAIM_DAG_SHAPE", "terms_catalog is not an object"))?;
        for (term, provider) in catalog {
            let p = provider
                .as_str()
                .ok_or_else(|| refuse("CLAIM_DAG_SHAPE", format!("provider of {term}")))?;
            book.add_term(term, p)?;
        }
        let nodes = dag
            .get("nodes")
            .and_then(Value::as_array)
            .ok_or_else(|| refuse("CLAIM_DAG_SHAPE", "nodes is not a list"))?;
        for n in nodes {
            let id = n
                .get("id")
                .and_then(Value::as_str)
                .ok_or_else(|| refuse("CLAIM_DAG_SHAPE", "node id"))?;
            let b = n
                .get("bucket")
                .and_then(Value::as_str)
                .and_then(Bucket::parse)
                .ok_or_else(|| refuse("CLAIM_DAG_SHAPE", format!("bucket of {id}")))?;
            book.add_node(id, b)?;
        }
        Ok(book)
    }
}

/// The links a claim needs: one from each owed provider of its terms other than itself.
pub fn required_links(book: &TermsBook, claim: &Claim) -> Vec<Link> {
    let mut from: BTreeSet<&str> = BTreeSet::new();
    for t in claim.holds_on.ids() {
        if let Some(p) = book.provider(t) {
            if p != claim.id && book.bucket(p) == Some(Bucket::Owed) {
                from.insert(p);
            }
        }
    }
    from.into_iter()
        .map(|p| Link {
            from: p.to_string(),
            to: claim.id.clone(),
        })
        .collect()
}

/// Lean `nodeOk` for one claim, in a book that already holds the claim's own node.
pub fn check_claim(
    book: &TermsBook,
    links: &[Link],
    claim: &Claim,
) -> Result<(), ClaimTermsRefusal> {
    if claim.holds_on.ids().is_empty() {
        return Err(refuse("CLAIM_NO_TERMS", &claim.id));
    }
    if claim.bucket == Bucket::Derived && claim.receipt.is_none() {
        return Err(refuse("CLAIM_DERIVED_WITHOUT_RECEIPT", &claim.id));
    }
    let mut required: BTreeSet<&str> = BTreeSet::new();
    for t in claim.holds_on.ids() {
        let p = book.provider(t).ok_or_else(|| {
            refuse(
                "CLAIM_TERM_UNRESOLVED",
                format!("{} holds on {t}", claim.id),
            )
        })?;
        let pb = book
            .bucket(p)
            .ok_or_else(|| refuse("CLAIM_PROVIDER_ABSENT", format!("{t} from {p}")))?;
        if claim.bucket != Bucket::Imagined && pb != Bucket::Owed {
            return Err(refuse(
                "CLAIM_PROVIDER_BUCKET",
                format!("{} on {t} from {p}", claim.id),
            ));
        }
        if p != claim.id && pb == Bucket::Owed {
            required.insert(p);
        }
    }
    let incoming: BTreeSet<&str> = links
        .iter()
        .filter(|l| l.to == claim.id)
        .map(|l| l.from.as_str())
        .collect();
    if let Some(p) = required.difference(&incoming).next() {
        return Err(refuse("CLAIM_LINK_MISSING", format!("{p} -> {}", claim.id)));
    }
    if let Some(p) = incoming.difference(&required).next() {
        return Err(refuse("CLAIM_LINK_EXTRA", format!("{p} -> {}", claim.id)));
    }
    Ok(())
}

/// Re-read a receipt: the check must be readable and its bytes must hash to the digest.
pub fn check_receipt(
    claim: &Claim,
    read: &dyn Fn(&str) -> Option<Vec<u8>>,
) -> Result<(), ClaimTermsRefusal> {
    if let Some(r) = &claim.receipt {
        let bytes = read(r.check()).ok_or_else(|| refuse("CLAIM_RECEIPT_UNREADABLE", r.check()))?;
        if sha256_hex(&bytes) != r.sha256() {
            return Err(refuse(
                "CLAIM_RECEIPT_STALE",
                format!("{} on {}", claim.id, r.check()),
            ));
        }
    }
    Ok(())
}

/// Admit a batch of claims and their links into `book`. Refuses a claim id already
/// present, a link that ends at a book node, a stale receipt, or any claim failing
/// [`check_claim`]. On a pass the receipt body lists the admitted ids.
/// This checks only the submitted claims; whole-book terms equivalence requires
/// the caller to establish that the base book already passes.
pub fn admit(
    book: &TermsBook,
    claims: &[Claim],
    links: &[Link],
    read: &dyn Fn(&str) -> Option<Vec<u8>>,
) -> Receipt<Vec<String>> {
    match admit_inner(book, claims, links, read) {
        Ok(ids) => Receipt::pass("CLAIMS_ON_TERMS", ids),
        Err(r) => Receipt::refusal(r.code, r.detail, Vec::new()),
    }
}

fn admit_inner(
    book: &TermsBook,
    claims: &[Claim],
    links: &[Link],
    read: &dyn Fn(&str) -> Option<Vec<u8>>,
) -> Result<Vec<String>, ClaimTermsRefusal> {
    let mut spliced = book.clone();
    for c in claims {
        spliced
            .add_node(&c.id, c.bucket)
            .map_err(|_| refuse("CLAIM_DUPLICATE_NODE", &c.id))?;
    }
    if let Some(l) = links.iter().find(|l| book.bucket(&l.to).is_some()) {
        return Err(refuse(
            "CLAIM_LINK_INTO_BOOK",
            format!("{} -> {}", l.from, l.to),
        ));
    }
    if let Some(l) = links.iter().find(|l| !claims.iter().any(|c| c.id == l.to)) {
        return Err(refuse(
            "CLAIM_LINK_UNKNOWN_TARGET",
            format!("{} -> {}", l.from, l.to),
        ));
    }
    for c in claims {
        check_receipt(c, read)?;
        check_claim(&spliced, links, c)?;
    }
    Ok(claims.iter().map(|c| c.id.clone()).collect())
}
