//! A claim is a node with terms and a receipt (Milestone 10.1, DER-13000).
//!
//! The engine states a result as a [`Claim`]: a bucket, the [`Terms`] it holds on, and,
//! for a derived claim, a [`Receipt`] naming the Rust check that was run and the SHA-256 of
//! that check's bytes. [`fragment`] turns claims into nodes and `supplies_terms` links of the
//! same shape as `dag/derivation_dag.json`, [`splice`] adds them to a DAG, and [`admit`]
//! runs the full DAG validator (`validate::validate_dag_data`) on the result. So an engine
//! claim is checked by the same validator as the DAG, with no second rule set.
//!
//! [`local_terms_ok`] is the terms part of that validator for one claim, as stated in
//! `lean4/Reasoning/ClaimTerms.lean` (`nodeOk`). `splice_ok_iff` there says that when the
//! base passes and no new link ends at a base node, the spliced DAG passes the terms rules
//! exactly when each new claim does. The tests compare the two verdicts on a family of
//! mutations. The receipt is also re-read here: a receipt whose digest no longer matches
//! the check's bytes is refused before the validator runs.
//!
//! Not claimed: that a claim's statement is true, or that the local check covers the
//! validator's other rules (Lean receipts, theorem coverage, hygiene, acyclicity).

use crate::pyjson::J;
use crate::source::Source;
use crate::validate::{validate_dag_data, Options, Summary};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bucket {
    Derived,
    Owed,
    Imagined,
}

impl Bucket {
    pub fn as_str(self) -> &'static str {
        match self {
            Bucket::Derived => "DERIVED",
            Bucket::Owed => "OWED",
            Bucket::Imagined => "IMAGINED",
        }
    }
    pub fn parse(s: &str) -> Option<Bucket> {
        match s {
            "DERIVED" => Some(Bucket::Derived),
            "OWED" => Some(Bucket::Owed),
            "IMAGINED" => Some(Bucket::Imagined),
            _ => None,
        }
    }
}

/// The terms a claim holds on: identifiers of the DAG's `terms_catalog`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms(pub Vec<String>);

impl Terms {
    pub fn of(ids: &[&str]) -> Terms {
        Terms(ids.iter().map(|s| s.to_string()).collect())
    }
}

/// What was checked: a Rust check under `code/rust` and the SHA-256 of its bytes when run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub check: String,
    pub sha256: String,
}

impl Receipt {
    /// Record a receipt for `check` as it is now on disk.
    pub fn record(src: &Source, check: &str) -> Result<Receipt, String> {
        let bytes = std::fs::read(src.path(check)).map_err(|e| format!("{check}: {e}"))?;
        Ok(Receipt { check: check.to_string(), sha256: crate::sha256_hex(&bytes) })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub id: String,
    pub code: String,
    pub title: String,
    pub statement: String,
    pub bucket: Bucket,
    pub holds_on: Terms,
    pub receipt: Option<Receipt>,
}

/// Whether a link `from -> to` is to be emitted. Kept as data so tests can drop or add one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Link {
    pub from: String,
    pub to: String,
}

fn catalog_provider<'a>(dag: &'a J, term: &str) -> Option<&'a str> {
    dag.g("terms_catalog").get(term).and_then(J::as_str)
}

fn bucket_of(dag: &J, extra: &[Claim], id: &str) -> Option<Bucket> {
    if let Some(n) = dag.g("nodes").items().iter().find(|n| n.g("id").as_str() == Some(id)) {
        return n.g("bucket").as_str().and_then(Bucket::parse);
    }
    extra.iter().find(|c| c.id == id).map(|c| c.bucket)
}

/// The `supplies_terms` links a claim needs: one from each owed provider of its terms,
/// other than itself (the validator's `required_providers`).
pub fn required_links(dag: &J, claim: &Claim) -> Vec<Link> {
    let mut out: Vec<Link> = Vec::new();
    for t in &claim.holds_on.0 {
        if let Some(p) = catalog_provider(dag, t) {
            if p != claim.id
                && bucket_of(dag, &[], p) == Some(Bucket::Owed)
                && !out.iter().any(|l| l.from == p)
            {
                out.push(Link { from: p.to_string(), to: claim.id.clone() });
            }
        }
    }
    out
}

/// One claim as a DAG node.
pub fn node_json(claim: &Claim) -> J {
    let mut artifacts: Vec<(&str, J)> = Vec::new();
    if let Some(r) = &claim.receipt {
        artifacts.push(("rust_checks", J::strs(&[r.check.as_str()])));
        artifacts.push(("rust_modules", J::strs(&["code/rust/src/checks/checks_g03/src/claim_terms.rs"])));
    }
    let status = match (claim.bucket, &claim.receipt) {
        (Bucket::Derived, _) => "RUST_VERIFIED",
        (Bucket::Owed, _) => "OPEN_PROOF_OBLIGATION",
        (Bucket::Imagined, _) => "PLANNED_STAGE",
    };
    J::obj(vec![
        ("id", J::s(&claim.id)),
        ("code", J::s(&claim.code)),
        ("bucket", J::s(claim.bucket.as_str())),
        ("status_detail", J::s(status)),
        ("layer", J::s("5_INTERNAL_METATHEORY")),
        ("title", J::s(&claim.title)),
        ("statement", J::s(&claim.statement)),
        ("research_map_refs", J::strs(&["N28"])),
        ("holds_on", J::strs(&claim.holds_on.0)),
        ("defines_terms", J::Arr(Vec::new())),
        ("artifacts", J::obj(artifacts)),
    ])
}

pub fn link_json(l: &Link) -> J {
    J::obj(vec![
        ("from", J::s(&l.from)),
        ("to", J::s(&l.to)),
        ("kind", J::s("supplies_terms")),
        ("note", J::s("The engine claim holds on a term this node supplies.")),
    ])
}

/// Nodes and the required links for a batch of claims.
pub fn fragment(dag: &J, claims: &[Claim]) -> (Vec<J>, Vec<Link>) {
    let nodes = claims.iter().map(node_json).collect();
    let links = claims.iter().flat_map(|c| required_links(dag, c)).collect();
    (nodes, links)
}

/// Add nodes and links to a copy of `dag` and move the declared bucket counts with them.
pub fn splice(dag: &J, nodes: &[J], links: &[Link]) -> J {
    let mut out = dag.clone();
    for n in nodes {
        if let Some(b) = n.g("bucket").as_str() {
            if let Some(count) = out.get_mut("buckets").and_then(|bs| bs.get_mut(b)) {
                let c = count.g("count").as_i64().unwrap_or(0);
                count.set("count", J::int(c + 1));
            }
        }
    }
    out.get_mut("nodes").and_then(J::as_arr_mut).expect("nodes").extend(nodes.iter().cloned());
    out.get_mut("edges").and_then(J::as_arr_mut).expect("edges").extend(links.iter().map(link_json));
    out
}

/// Re-read each receipt: the check must exist and its bytes must still hash to the digest.
pub fn receipts_current(src: &Source, claims: &[Claim]) -> Result<(), String> {
    for c in claims {
        match (&c.receipt, c.bucket) {
            (None, Bucket::Derived) => return Err(format!("Derived claim {} has no receipt", c.id)),
            (None, _) => {}
            (Some(r), _) => {
                let now = Receipt::record(src, &r.check).map_err(|e| format!("Claim {} receipt: {e}", c.id))?;
                if now.sha256 != r.sha256 {
                    return Err(format!("Claim {} receipt digest does not match {} as it is now", c.id, r.check));
                }
            }
        }
    }
    Ok(())
}

/// Check claims with their emitted links: receipts first, then the full DAG validator.
pub fn admit_with_links(src: &Source, dag: &J, claims: &[Claim], links: &[Link]) -> Result<Summary, String> {
    receipts_current(src, claims)?;
    let nodes: Vec<J> = claims.iter().map(node_json).collect();
    validate_dag_data(&splice(dag, &nodes, links), src, Options::default())
}

/// Check claims with the links the engine derives from the catalog.
pub fn admit(src: &Source, dag: &J, claims: &[Claim]) -> Result<Summary, String> {
    let (_, links) = fragment(dag, claims);
    admit_with_links(src, dag, claims, links.as_slice())
}

/// The terms rules for one claim (Lean `nodeOk`): terms non-empty, a derived claim has a
/// receipt, every term resolves, every provider is a node and, unless the claim is
/// imagined, owed; the links ending at the claim come from exactly its owed providers
/// other than itself (an imagined provider owes no link).
pub fn local_terms_ok(dag: &J, claims: &[Claim], links: &[Link], claim: &Claim) -> bool {
    if claim.holds_on.0.is_empty() {
        return false;
    }
    if claim.bucket == Bucket::Derived && claim.receipt.is_none() {
        return false;
    }
    let mut required: Vec<&str> = Vec::new();
    for t in &claim.holds_on.0 {
        let Some(p) = catalog_provider(dag, t) else { return false };
        let Some(pb) = bucket_of(dag, claims, p) else { return false };
        if claim.bucket != Bucket::Imagined && pb != Bucket::Owed {
            return false;
        }
        if p != claim.id && pb == Bucket::Owed {
            required.push(p);
        }
    }
    let incoming: Vec<&str> = links.iter().filter(|l| l.to == claim.id).map(|l| l.from.as_str()).collect();
    required.iter().all(|p| incoming.contains(p)) && incoming.iter().all(|p| required.contains(p))
}
