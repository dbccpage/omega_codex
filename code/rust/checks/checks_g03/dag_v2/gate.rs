//! Fail-closed 9-check evaluator for DAG v2 stores and staged proposals.

use crate::dag_v2::hash::{compute_doc_sha256, compute_receipt_sha256, is_hex64, sha256_hex, utc_now_iso};
use crate::dag_v2::locators::{verify_lean_locator, verify_locator_hash, verify_rust_locator, CheckMemo};
use crate::dag_v2::model::{
    ArtifactLocator, Bucket, DocApprovalStatus, EdgeGateStatus, EdgeTermsDoc,
    EdgeTermsDocEntry, EdgeTransitionV2, GateCheck, GateCheckId, GateReceipt, GateStatus,
    NodeGateStatus, ProposalV2, TargetKind, VerifyMode, VerifyOptions, ALLOWED_STATUS_DETAILS,
    DAG_V2_SCHEMA_VERSION, GATE_RECEIPT_SCHEMA_VERSION,
};
use crate::dag_v2::store::{load_store, LoadedStore, StoreReader};
use crate::textscan::forbidden_term;
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub fn verify_store(reader: &dyn StoreReader, opts: &VerifyOptions) -> GateReceipt {
    let target_id = if let Some(n) = &opts.target_node {
        n.clone()
    } else if let Some(e) = &opts.target_edge {
        e.clone()
    } else {
        opts.dag_v2_root.to_string_lossy().replace('\\', "/")
    };
    let target_kind = if opts.target_node.is_some() {
        TargetKind::Node
    } else if opts.target_edge.is_some() {
        TargetKind::Edge
    } else {
        TargetKind::Subgraph
    };

    let store = match load_store(reader, opts) {
        Ok(s) => s,
        Err(e) => {
            return quarantined_load_failure(&target_id, target_kind, opts.mode, e.to_string());
        }
    };
    evaluate_loaded(
        reader,
        &store,
        opts,
        &target_id,
        target_kind,
        None,
        None,
        None,
    )
}

pub fn verify_proposal(
    reader: &dyn StoreReader,
    proposal: &ProposalV2,
    opts: &VerifyOptions,
) -> GateReceipt {
    let mut store = match load_store(reader, opts) {
        Ok(s) => s,
        Err(e) => {
            return quarantined_load_failure(
                &proposal.proposal_id,
                TargetKind::Proposal,
                VerifyMode::Strict,
                e.to_string(),
            );
        }
    };

    let mut pre_failures = Vec::new();
    if proposal.schema_version != DAG_V2_SCHEMA_VERSION {
        pre_failures.push(format!(
            "Proposal {} schema_version must be '{}', got '{}'",
            proposal.proposal_id, DAG_V2_SCHEMA_VERSION, proposal.schema_version
        ));
    }
    if proposal.snapshot_revision != store.manifest.snapshot_seq {
        pre_failures.push(format!(
            "OPTIMISTIC_CONCURRENCY_MISMATCH: proposal snapshot_revision {} != manifest.snapshot_seq {}",
            proposal.snapshot_revision, store.manifest.snapshot_seq
        ));
    }
    if proposal.nodes.is_empty() && proposal.edges.is_empty() {
        pre_failures.push(format!(
            "Proposal {} contains neither nodes nor edges",
            proposal.proposal_id
        ));
    }

    for doc in &proposal.terms_docs {
        if store.terms_docs.insert(doc.doc_id.clone(), doc.clone()).is_some() {
            pre_failures.push(format!(
                "Proposal {} duplicates existing doc_id '{}'",
                proposal.proposal_id, doc.doc_id
            ));
        }
    }

    let mut proposal_nodes = BTreeSet::new();
    let mut proposal_edges = BTreeSet::new();
    for node in &proposal.nodes {
        proposal_nodes.insert(node.id.clone());
        if !matches!(node.bucket, Bucket::Derived) {
            for term in &node.defines_terms {
                if let Some(existing_provider) = store.terms_catalog.get(term) {
                    if existing_provider != &node.id {
                        pre_failures.push(format!(
                            "Term '{term}' already provided by '{existing_provider}', cannot reassign to '{}'",
                            node.id
                        ));
                    }
                } else {
                    store.terms_catalog.insert(term.clone(), node.id.clone());
                }
            }
        }
        store
            .nodes
            .insert(node.id.clone(), (format!("proposal:{}", node.id), node.clone()));
    }
    for edge in &proposal.edges {
        proposal_edges.insert(edge.edge_id.clone());
        store
            .edges
            .insert(edge.edge_id.clone(), (format!("proposal:{}", edge.edge_id), edge.clone()));
    }

    let mut strict_opts = opts.clone();
    strict_opts.mode = VerifyMode::Strict;
    evaluate_loaded(
        reader,
        &store,
        &strict_opts,
        &proposal.proposal_id,
        TargetKind::Proposal,
        Some((proposal_nodes, proposal_edges)),
        Some(pre_failures),
        None,
    )
}

pub fn quarantined_load_failure(
    target_id: &str,
    target_kind: TargetKind,
    mode: VerifyMode,
    err: String,
) -> GateReceipt {
    let checks: Vec<GateCheck> = GateCheckId::ALL
        .iter()
        .map(|&id| {
            if id == GateCheckId::SchemaValid {
                GateCheck {
                    id,
                    passed: false,
                    status: "FAIL".to_string(),
                    failures: vec![err.clone()],
                    warnings: Vec::new(),
                }
            } else {
                GateCheck {
                    id,
                    passed: false,
                    status: "SKIP".to_string(),
                    failures: Vec::new(),
                    warnings: vec!["Skipped because store failed to load".to_string()],
                }
            }
        })
        .collect();
    let mut receipt = GateReceipt {
        schema_version: GATE_RECEIPT_SCHEMA_VERSION.to_string(),
        target_id: target_id.to_string(),
        target_kind,
        mode,
        status: GateStatus::Quarantined,
        checks,
        summary: BTreeMap::new(),
        receipt_sha256: String::new(),
        evaluated_at_utc: utc_now_iso(),
    };
    receipt.receipt_sha256 = compute_receipt_sha256(&receipt).unwrap_or_default();
    receipt
}

#[allow(clippy::too_many_arguments)]
fn evaluate_loaded(
    reader: &dyn StoreReader,
    store: &LoadedStore,
    opts: &VerifyOptions,
    target_id: &str,
    target_kind: TargetKind,
    proposal_scope: Option<(BTreeSet<String>, BTreeSet<String>)>,
    pre_schema_failures: Option<Vec<String>>,
    _extra: Option<()>,
) -> GateReceipt {
    let mut memo = CheckMemo::default();
    let mut checks = Vec::with_capacity(9);
    let mut summary = BTreeMap::new();

    let scope_nodes: Option<BTreeSet<String>> = if let Some((ref pn, _)) = proposal_scope {
        Some(pn.clone())
    } else {
        opts.target_node
            .as_ref()
            .map(|id| BTreeSet::from([id.clone()]))
    };
    let scope_edges: Option<BTreeSet<String>> = if let Some((_, ref pe)) = proposal_scope {
        Some(pe.clone())
    } else {
        opts.target_edge
            .as_ref()
            .map(|id| BTreeSet::from([id.clone()]))
    };

    // Count summary metrics
    let mut approved_nodes = 0usize;
    let mut legacy_nodes = 0usize;
    let mut owed_nodes = 0usize;
    for (_, node) in store.nodes.values() {
        match node.gate_status {
            NodeGateStatus::Approved => approved_nodes += 1,
            NodeGateStatus::LegacyUnattested => legacy_nodes += 1,
            NodeGateStatus::Owed => owed_nodes += 1,
            _ => {}
        }
    }
    let mut approved_edges = 0usize;
    let mut legacy_edges = 0usize;
    for (_, edge) in store.edges.values() {
        match edge.gate_status {
            EdgeGateStatus::Approved => approved_edges += 1,
            EdgeGateStatus::LegacyUnattested => legacy_edges += 1,
            _ => {}
        }
    }
    summary.insert("nodes_total".to_string(), store.nodes.len());
    summary.insert("edges_total".to_string(), store.edges.len());
    summary.insert("approved_nodes".to_string(), approved_nodes);
    summary.insert("legacy_unattested_nodes".to_string(), legacy_nodes);
    summary.insert("owed_nodes".to_string(), owed_nodes);
    summary.insert("approved_edges".to_string(), approved_edges);
    summary.insert("legacy_unattested_edges".to_string(), legacy_edges);

    // 1. SCHEMA_VALID
    let mut schema_fail = pre_schema_failures.unwrap_or_default();
    schema_fail.extend(store.load_errors.clone());
    if store.manifest.schema_version != DAG_V2_SCHEMA_VERSION {
        schema_fail.push(format!(
            "manifest.schema_version must be '{}', got '{}'",
            DAG_V2_SCHEMA_VERSION, store.manifest.schema_version
        ));
    }
    if store.nodes.is_empty() {
        schema_fail.push("Store contains 0 nodes".to_string());
    }
    if let Some(ref tid) = opts.target_node {
        if !store.nodes.contains_key(tid) {
            schema_fail.push(format!("Target node '{tid}' not found in store"));
        }
    }
    if let Some(ref eid) = opts.target_edge {
        if !store.edges.contains_key(eid) {
            schema_fail.push(format!("Target edge '{eid}' not found in store"));
        }
    }

    let mut seen_codes = BTreeSet::new();
    for (nid, (_, node)) in &store.nodes {
        if node.schema_version != DAG_V2_SCHEMA_VERSION {
            schema_fail.push(format!("Node {nid}: invalid schema_version '{}'", node.schema_version));
        }
        if !is_valid_domain_id(&node.id) {
            schema_fail.push(format!("Node {nid}: invalid domain-agnostic identifier"));
        }
        if node.code.trim().is_empty() {
            schema_fail.push(format!("Node {nid}: empty code"));
        } else if !seen_codes.insert(node.code.clone()) {
            schema_fail.push(format!("Duplicate node code '{}'", node.code));
        }
        if node.title.trim().is_empty() || node.statement.trim().is_empty() {
            schema_fail.push(format!("Node {nid}: empty title or statement"));
        }
        if let Some(term) = forbidden_term(&node.title) {
            schema_fail.push(format!("Node {nid}: Claim Hygiene forbidden term '{term}' in title"));
        }
        if let Some(term) = forbidden_term(&node.statement) {
            schema_fail.push(format!(
                "Node {nid}: Claim Hygiene forbidden term '{term}' in statement"
            ));
        }
        let actual_stmt_sha = sha256_hex(node.statement.as_bytes());
        if node.statement_sha256 != actual_stmt_sha {
            schema_fail.push(format!(
                "Node {nid}: statement_sha256 mismatch (recorded {}, actual {actual_stmt_sha})",
                node.statement_sha256
            ));
        }
        if node.revision < 1 {
            schema_fail.push(format!("Node {nid}: revision must be >= 1"));
        }
        if !ALLOWED_STATUS_DETAILS.contains(&node.status_detail.as_str()) {
            schema_fail.push(format!(
                "Node {nid}: invalid status_detail '{}'",
                node.status_detail
            ));
        }
        if !matches!(node.bucket, Bucket::Derived)
            && matches!(node.gate_status, NodeGateStatus::Approved)
        {
            schema_fail.push(format!(
                "Node {nid}: {:?} node cannot claim gate_status APPROVED",
                node.bucket
            ));
        }
        if matches!(node.bucket, Bucket::Derived) && !node.defines_terms.is_empty() {
            schema_fail.push(format!(
                "Node {nid}: DERIVED nodes must not declare defines_terms"
            ));
        }
    }

    for (eid, (_, edge)) in &store.edges {
        if edge.schema_version != DAG_V2_SCHEMA_VERSION {
            schema_fail.push(format!(
                "Edge {eid}: invalid schema_version '{}'",
                edge.schema_version
            ));
        }
        let std_eid = format!(
            "EDGE::{}::{}::{}",
            edge.from_id,
            edge.kind.as_str(),
            edge.to_id
        );
        let matches_group = !edge.premise_group_ids.is_empty()
            && edge.premise_group_ids.iter().any(|g| {
                edge.edge_id == format!("EDGE::{g}::{}::{}", edge.kind.as_str(), edge.to_id)
            });
        if edge.edge_id != std_eid && !matches_group {
            schema_fail.push(format!(
                "Edge {eid}: non-canonical edge_id (expected '{std_eid}')"
            ));
        }
        if edge.from_id == edge.to_id {
            schema_fail.push(format!("Edge {eid}: self-loop forbidden"));
        }
        if !store.nodes.contains_key(&edge.from_id) {
            schema_fail.push(format!("Edge {eid}: missing from_id '{}'", edge.from_id));
        }
        if !store.nodes.contains_key(&edge.to_id) {
            schema_fail.push(format!("Edge {eid}: missing to_id '{}'", edge.to_id));
        }
        let expected_ded = edge.kind.expected_is_deductive();
        if edge.is_deductive != expected_ded {
            schema_fail.push(format!(
                "Edge {eid}: is_deductive={} invalid for kind '{}'",
                edge.is_deductive,
                edge.kind.as_str()
            ));
        }
        if edge.note.trim().is_empty() {
            schema_fail.push(format!("Edge {eid}: empty note"));
        } else if let Some(term) = forbidden_term(&edge.note) {
            schema_fail.push(format!("Edge {eid}: Claim Hygiene forbidden term '{term}' in note"));
        }
        if let Some(ref nsha) = edge.note_sha256 {
            let actual = sha256_hex(edge.note.as_bytes());
            if nsha != &actual {
                schema_fail.push(format!("Edge {eid}: note_sha256 mismatch"));
            }
        }
        for entry in &edge.edge_terms_docs {
            match resolve_doc_entry(entry, &store.terms_docs) {
                Ok(doc) => validate_doc_schema(doc, &format!("Edge {eid}"), &mut schema_fail),
                Err(msg) => schema_fail.push(format!("Edge {eid}: {msg}")),
            }
        }
    }
    let mut compiled_patterns: BTreeMap<String, Regex> = BTreeMap::new();
    for (sys_name, sys_def) in &store.subject_systems {
        if sys_def.code_pattern.trim().is_empty() {
            schema_fail.push(format!("SubjectSystem '{sys_name}': empty code_pattern"));
            continue;
        }
        let anchored = format!("^(?:{})$", sys_def.code_pattern);
        match Regex::new(&anchored) {
            Ok(re) => {
                compiled_patterns.insert(sys_name.clone(), re);
            }
            Err(e) => {
                schema_fail.push(format!(
                    "SubjectSystem '{sys_name}': invalid code_pattern '{}': {e}",
                    sys_def.code_pattern
                ));
            }
        }
    }
    checks.push(make_check(GateCheckId::SchemaValid, schema_fail, Vec::new()));

    // 2. BIDIRECTIONAL_LINK_INTACT
    let mut link_fail = Vec::new();
    for (eid, (_, edge)) in &store.edges {
        if let Some((_, from_node)) = store.nodes.get(&edge.from_id) {
            if !from_node.outgoing_edge_ids.iter().any(|x| x == eid) {
                link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{}' outgoing_edge_ids missing '{eid}'",
                    edge.from_id
                ));
            }
        }
        if let Some((_, to_node)) = store.nodes.get(&edge.to_id) {
            if !to_node.incoming_edge_ids.iter().any(|x| x == eid) {
                link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{}' incoming_edge_ids missing '{eid}'",
                    edge.to_id
                ));
            }
        }
    }
    for (nid, (_, node)) in &store.nodes {
        let mut seen_out = BTreeSet::new();
        for eid in &node.outgoing_edge_ids {
            if !seen_out.insert(eid.as_str()) {
                link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{nid}' has duplicate outgoing_edge_id '{eid}'"
                ));
            }
            match store.edges.get(eid) {
                Some((_, edge)) if edge.from_id == *nid => {}
                Some((_, edge)) => link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{nid}' lists outgoing '{eid}' whose from_id is '{}'",
                    edge.from_id
                )),
                None => link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{nid}' lists non-existent outgoing '{eid}'"
                )),
            }
        }
        let mut seen_in = BTreeSet::new();
        for eid in &node.incoming_edge_ids {
            if !seen_in.insert(eid.as_str()) {
                link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{nid}' has duplicate incoming_edge_id '{eid}'"
                ));
            }
            match store.edges.get(eid) {
                Some((_, edge)) if edge.to_id == *nid => {}
                Some((_, edge)) => link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{nid}' lists incoming '{eid}' whose to_id is '{}'",
                    edge.to_id
                )),
                None => link_fail.push(format!(
                    "ASYMMETRIC_EDGE_LINK: node '{nid}' lists non-existent incoming '{eid}'"
                )),
            }
        }
    }
    checks.push(make_check(
        GateCheckId::BidirectionalLinkIntact,
        link_fail,
        Vec::new(),
    ));

    // 3. ACYCLIC_DEDUCTIVE (Kahn's over is_deductive == true; motivates_bridge excluded)
    let mut cycle_fail = Vec::new();
    let mut in_deg: BTreeMap<&str, usize> = store.nodes.keys().map(|k| (k.as_str(), 0)).collect();
    let mut adj: BTreeMap<&str, Vec<&str>> = store.nodes.keys().map(|k| (k.as_str(), Vec::new())).collect();
    for (_, edge) in store.edges.values() {
        if !edge.is_deductive {
            continue;
        }
        if let (Some((_, fn_node)), Some((_, tn_node))) = (
            store.nodes.get(&edge.from_id),
            store.nodes.get(&edge.to_id),
        ) {
            if matches!(fn_node.bucket, Bucket::Imagined)
                && !matches!(tn_node.bucket, Bucket::Imagined)
            {
                cycle_fail.push(format!(
                    "EPISTEMIC_ORDER_VIOLATION: IMAGINED node '{}' cannot deductively feed non-IMAGINED '{}'",
                    edge.from_id, edge.to_id
                ));
            }
            if let Some(d) = in_deg.get_mut(edge.to_id.as_str()) {
                *d += 1;
            }
            if let Some(list) = adj.get_mut(edge.from_id.as_str()) {
                list.push(edge.to_id.as_str());
            }
        }
    }
    let mut queue: VecDeque<&str> = in_deg
        .iter()
        .filter_map(|(k, d)| (*d == 0).then_some(*k))
        .collect();
    let mut visited = BTreeSet::new();
    while let Some(u) = queue.pop_front() {
        visited.insert(u);
        if let Some(nbrs) = adj.get(u) {
            for &v in nbrs {
                if let Some(d) = in_deg.get_mut(v) {
                    *d -= 1;
                    if *d == 0 {
                        queue.push_back(v);
                    }
                }
            }
        }
    }
    if visited.len() != store.nodes.len() {
        let cycle_nodes: Vec<String> = store
            .nodes
            .keys()
            .filter(|k| !visited.contains(k.as_str()))
            .take(10)
            .cloned()
            .collect();
        cycle_fail.push(format!(
            "DEDUCTIVE_CYCLE_DETECTED involving nodes: {}",
            cycle_nodes.join(", ")
        ));
    }
    checks.push(make_check(GateCheckId::AcyclicDeductive, cycle_fail, Vec::new()));

    // 4. TERMS_SUPPLIED (catalog bijection + per-route premise_group_ids & discharged_terms, no catalog bypass)
    let mut terms_fail = Vec::new();
    for (term, provider_id) in &store.terms_catalog {
        if term.trim().is_empty() {
            terms_fail.push("terms_catalog contains empty term identifier".to_string());
            continue;
        }
        let Some((_, provider)) = store.nodes.get(provider_id) else {
            terms_fail.push(format!(
                "terms_catalog term '{term}' maps to missing provider '{provider_id}'"
            ));
            continue;
        };
        if matches!(provider.bucket, Bucket::Derived) {
            terms_fail.push(format!(
                "terms_catalog term '{term}' provider '{provider_id}' must be OWED or IMAGINED, got DERIVED"
            ));
        }
        if !provider.defines_terms.iter().any(|t| t == term) {
            terms_fail.push(format!(
                "terms_catalog term '{term}' mapped to '{provider_id}' is missing from {provider_id}.defines_terms"
            ));
        }
    }
    for (nid, (_, node)) in &store.nodes {
        let mut seen_defs = BTreeSet::new();
        for term in &node.defines_terms {
            if term.trim().is_empty() || !seen_defs.insert(term.as_str()) {
                terms_fail.push(format!(
                    "Node {nid}: empty or duplicate defines_terms entry '{term}'"
                ));
                continue;
            }
            if store.terms_catalog.get(term).map(String::as_str) != Some(nid.as_str()) {
                terms_fail.push(format!(
                    "Node {nid}: defines_terms entry '{term}' not mapped to '{nid}' in terms_catalog"
                ));
            }
        }
    }
    for (nid, (_, node)) in &store.nodes {
        if node.holds_on.is_empty() {
            terms_fail.push(format!("Node {nid}: holds_on must be non-empty"));
            continue;
        }
        let mut seen_terms = BTreeSet::new();
        for term in &node.holds_on {
            if term.trim().is_empty() || !seen_terms.insert(term.as_str()) {
                terms_fail.push(format!("Node {nid}: empty or duplicate holds_on term '{term}'"));
                continue;
            }
            let Some(provider_id) = store.terms_catalog.get(term) else {
                terms_fail.push(format!("Node {nid}: unknown holds_on term '{term}'"));
                continue;
            };
            let Some((_, provider)) = store.nodes.get(provider_id) else {
                terms_fail.push(format!(
                    "terms_catalog term '{term}' maps to missing provider '{provider_id}'"
                ));
                continue;
            };
            if matches!(provider.bucket, Bucket::Imagined) && !matches!(node.bucket, Bucket::Imagined)
            {
                terms_fail.push(format!(
                    "Node {nid}: non-IMAGINED node cannot hold on IMAGINED term '{term}' from '{provider_id}'"
                ));
            }
        }
    }
    for (eid, (_, edge)) in &store.edges {
        for term in &edge.terms_applied {
            if term.trim().is_empty() || !store.terms_catalog.contains_key(term) {
                terms_fail.push(format!(
                    "Edge {eid}: terms_applied references unknown or empty term '{term}'"
                ));
            }
        }
        for term in &edge.discharged_terms {
            if term.trim().is_empty() || !store.terms_catalog.contains_key(term) {
                terms_fail.push(format!(
                    "Edge {eid}: discharged_terms references unknown or empty term '{term}'"
                ));
            }
        }
    }
    evaluate_terms_supplied_per_route(store, &mut terms_fail);
    checks.push(make_check(GateCheckId::TermsSupplied, terms_fail, Vec::new()));

    // 5. EDGE_DOCS_COMPLETE
    let mut docs_fail = Vec::new();
    let mut docs_warn = Vec::new();
    for (eid, (_, edge)) in &store.edges {
        let in_scope = is_edge_in_scope(eid, edge, &scope_nodes, &scope_edges);
        if !in_scope {
            continue;
        }
        let target_is_derived = store
            .nodes
            .get(&edge.to_id)
            .is_some_and(|(_, n)| matches!(n.bucket, Bucket::Derived));
        if !edge.is_deductive && !target_is_derived {
            continue;
        }

        let strict_edge = opts.mode == VerifyMode::Strict
            || matches!(edge.gate_status, EdgeGateStatus::Approved)
            || proposal_scope.is_some();

        if strict_edge {
            if !matches!(edge.gate_status, EdgeGateStatus::Approved) {
                docs_fail.push(format!(
                    "UNAPPROVED_EDGE: edge '{eid}' has gate_status {:?}, requires APPROVED",
                    edge.gate_status
                ));
            }
            if edge.edge_terms_docs.is_empty() {
                docs_fail.push(format!(
                    "MISSING_EDGE_DOCS: deductive/DERIVED-target edge '{eid}' has empty edge_terms_docs[]"
                ));
                continue;
            }
            let mut seen_doc_ids = BTreeSet::new();
            for entry in &edge.edge_terms_docs {
                let Ok(doc) = resolve_doc_entry(entry, &store.terms_docs) else {
                    continue; // already flagged in SCHEMA_VALID
                };
                if !seen_doc_ids.insert(doc.doc_id.as_str()) {
                    docs_fail.push(format!(
                        "Edge {eid}: duplicate doc_id '{}'",
                        doc.doc_id
                    ));
                }
                if !matches!(doc.approval_status, DocApprovalStatus::Approved) {
                    docs_fail.push(format!(
                        "UNAPPROVED_EDGE_DOC: edge '{eid}' doc '{}' has approval_status {:?}",
                        doc.doc_id, doc.approval_status
                    ));
                }
                if doc
                    .reviewer_ref
                    .as_deref()
                    .map_or(true, |r| r.trim().is_empty())
                {
                    docs_fail.push(format!(
                        "Edge {eid} doc '{}' missing non-empty reviewer_ref",
                        doc.doc_id
                    ));
                }
            }
        } else {
            // MigratedBaseline on non-proposal store
            match edge.gate_status {
                EdgeGateStatus::Blocked | EdgeGateStatus::QuarantinedUnverified => {
                    docs_fail.push(format!(
                        "Edge '{eid}' has failing gate_status {:?}",
                        edge.gate_status
                    ));
                }
                EdgeGateStatus::LegacyUnattested => {
                    // Tracked in summary below
                }
                EdgeGateStatus::Approved => {
                    docs_fail.push(format!("Edge '{eid}' APPROVED state unexpected in baseline branch"));
                }
            }
        }
    }
    if opts.mode == VerifyMode::Strict || proposal_scope.is_some() {
        for (nid, (_, node)) in &store.nodes {
            if !is_node_in_scope(nid, &scope_nodes, &scope_edges, &store.edges) {
                continue;
            }
            if matches!(node.bucket, Bucket::Derived)
                && !matches!(node.gate_status, NodeGateStatus::Approved)
            {
                docs_fail.push(format!(
                    "UNAPPROVED_NODE: DERIVED node '{nid}' has gate_status {:?}",
                    node.gate_status
                ));
            }
            if matches!(
                node.gate_status,
                NodeGateStatus::Blocked | NodeGateStatus::QuarantinedUnverified | NodeGateStatus::NeedsReReview
            ) {
                docs_fail.push(format!(
                    "Node '{nid}' has blocking gate_status {:?}",
                    node.gate_status
                ));
            }
        }
    }
    if opts.mode == VerifyMode::MigratedBaseline && legacy_edges > 0 {
        docs_warn.push(format!(
            "{legacy_edges} migrated v1 edges remain LEGACY_UNATTESTED with empty edge_terms_docs[]"
        ));
    }
    checks.push(make_check(
        GateCheckId::EdgeDocsComplete,
        docs_fail,
        docs_warn,
    ));

    // 6. LOCATOR_HASH_VALID
    let mut loc_fail = Vec::new();
    let mut loc_warn = Vec::new();
    for (nid, (_, node)) in &store.nodes {
        if !is_node_in_scope(nid, &scope_nodes, &scope_edges, &store.edges) {
            continue;
        }
        let req_digest = opts.mode == VerifyMode::Strict
            || matches!(node.gate_status, NodeGateStatus::Approved);
        for (i, loc) in node.artifacts.iter().enumerate() {
            verify_locator_hash(
                reader,
                &mut memo,
                loc,
                &format!("Node {nid} artifacts[{i}]"),
                req_digest,
                &mut loc_fail,
                &mut loc_warn,
            );
        }
    }
    for (eid, (_, edge)) in &store.edges {
        if !is_edge_in_scope(eid, edge, &scope_nodes, &scope_edges) {
            continue;
        }
        for entry in &edge.edge_terms_docs {
            if let Ok(doc) = resolve_doc_entry(entry, &store.terms_docs) {
                let req_digest = opts.mode == VerifyMode::Strict
                    || matches!(doc.approval_status, DocApprovalStatus::Approved);
                for (i, loc) in doc.witness_locators.iter().enumerate() {
                    verify_locator_hash(
                        reader,
                        &mut memo,
                        loc,
                        &format!("Edge {eid} doc {} witness[{i}]", doc.doc_id),
                        req_digest,
                        &mut loc_fail,
                        &mut loc_warn,
                    );
                }
            }
        }
    }
    checks.push(make_check(
        GateCheckId::LocatorHashValid,
        loc_fail,
        loc_warn,
    ));

    // 7. LEAN_AXIOM_AND_RECEIPT_VALID
    let mut lean_fail = Vec::new();
    for (nid, (_, node)) in &store.nodes {
        if !is_node_in_scope(nid, &scope_nodes, &scope_edges, &store.edges) {
            continue;
        }
        let check_lean = matches!(node.gate_status, NodeGateStatus::Approved)
            || opts.mode == VerifyMode::Strict
            || proposal_scope.is_some();
        let mut has_lean_or_rust = false;
        for (i, loc) in node.artifacts.iter().enumerate() {
            match loc {
                ArtifactLocator::LeanDecl {
                    module,
                    file,
                    theorems,
                    receipt_path,
                    allowed_axioms,
                    source_sha256,
                    ..
                } => {
                    has_lean_or_rust = true;
                    if check_lean || receipt_path.is_some() {
                        verify_lean_locator(
                            reader,
                            &mut memo,
                            module,
                            file,
                            theorems,
                            receipt_path.as_deref(),
                            allowed_axioms.as_deref(),
                            source_sha256.as_deref(),
                            &format!("Node {nid} artifacts[{i}]"),
                            &mut lean_fail,
                        );
                    }
                }
                ArtifactLocator::RustCheck { .. } => {
                    has_lean_or_rust = true;
                }
                _ => {}
            }
        }
        if (opts.mode == VerifyMode::Strict || proposal_scope.is_some())
            && matches!(node.bucket, Bucket::Derived)
            && !has_lean_or_rust
        {
            lean_fail.push(format!(
                "Node {nid}: DERIVED node in strict mode must carry >= 1 lean_decl or rust_check locator"
            ));
        }
    }
    for (eid, (_, edge)) in &store.edges {
        if !is_edge_in_scope(eid, edge, &scope_nodes, &scope_edges) {
            continue;
        }
        for entry in &edge.edge_terms_docs {
            if let Ok(doc) = resolve_doc_entry(entry, &store.terms_docs) {
                for (i, loc) in doc.witness_locators.iter().enumerate() {
                    if let ArtifactLocator::LeanDecl {
                        module,
                        file,
                        theorems,
                        receipt_path,
                        allowed_axioms,
                        source_sha256,
                        ..
                    } = loc
                    {
                        if receipt_path.is_some()
                            || matches!(doc.approval_status, DocApprovalStatus::Approved)
                        {
                            verify_lean_locator(
                                reader,
                                &mut memo,
                                module,
                                file,
                                theorems,
                                receipt_path.as_deref(),
                                allowed_axioms.as_deref(),
                                source_sha256.as_deref(),
                                &format!("Edge {eid} doc {} witness[{i}]", doc.doc_id),
                                &mut lean_fail,
                            );
                        }
                    }
                }
            }
        }
    }
    checks.push(make_check(
        GateCheckId::LeanAxiomAndReceiptValid,
        lean_fail,
        Vec::new(),
    ));

    // 8. RUST_RECEIPT_VALID
    let mut rust_fail = Vec::new();
    let mut rust_warn = Vec::new();
    let mut stale_rust_receipts = 0usize;
    let mut python_v1_receipts = 0usize;
    for (nid, (_, node)) in &store.nodes {
        if !is_node_in_scope(nid, &scope_nodes, &scope_edges, &store.edges) {
            continue;
        }
        let strict_node = matches!(node.gate_status, NodeGateStatus::Approved)
            || opts.mode == VerifyMode::Strict
            || proposal_scope.is_some();
        for (i, loc) in node.artifacts.iter().enumerate() {
            if let ArtifactLocator::RustCheck {
                crate_name,
                target,
                file,
                receipt_path,
                ..
            } = loc
            {
                verify_rust_locator(
                    reader,
                    &mut memo,
                    &store.relocations,
                    crate_name,
                    target,
                    file.as_deref(),
                    receipt_path.as_deref(),
                    strict_node,
                    opts.mode,
                    opts.run_checks,
                    opts.fail_on_skips,
                    &format!("Node {nid} artifacts[{i}]"),
                    &mut rust_fail,
                    &mut rust_warn,
                    &mut stale_rust_receipts,
                    &mut python_v1_receipts,
                );
            }
        }
    }
    for (eid, (_, edge)) in &store.edges {
        if !is_edge_in_scope(eid, edge, &scope_nodes, &scope_edges) {
            continue;
        }
        for entry in &edge.edge_terms_docs {
            if let Ok(doc) = resolve_doc_entry(entry, &store.terms_docs) {
                let strict_doc = matches!(doc.approval_status, DocApprovalStatus::Approved)
                    || opts.mode == VerifyMode::Strict
                    || proposal_scope.is_some();
                for (i, loc) in doc.witness_locators.iter().enumerate() {
                    if let ArtifactLocator::RustCheck {
                        crate_name,
                        target,
                        file,
                        receipt_path,
                        ..
                    } = loc
                    {
                        verify_rust_locator(
                            reader,
                            &mut memo,
                            &store.relocations,
                            crate_name,
                            target,
                            file.as_deref(),
                            receipt_path.as_deref(),
                            strict_doc,
                            opts.mode,
                            opts.run_checks,
                            opts.fail_on_skips,
                            &format!("Edge {eid} doc {} witness[{i}]", doc.doc_id),
                            &mut rust_fail,
                            &mut rust_warn,
                            &mut stale_rust_receipts,
                            &mut python_v1_receipts,
                        );
                    }
                }
            }
        }
    }
    summary.insert("stale_rust_receipts".to_string(), stale_rust_receipts);
    summary.insert("python_v1_rust_receipts".to_string(), python_v1_receipts);
    checks.push(make_check(
        GateCheckId::RustReceiptValid,
        rust_fail,
        rust_warn,
    ));

    // 9. TAXONOMY_REVIEW_CURRENT (includes G1 claim/evidence correspondence checks)
    let mut tax_fail = Vec::new();
    let mut tax_warn = Vec::new();
    let mut claim_alignment_mismatches = 0usize;
    let mut unresolved_discrepancy_records = 0usize;
    for (nid, (_, node)) in &store.nodes {
        if !is_node_in_scope(nid, &scope_nodes, &scope_edges, &store.edges) {
            continue;
        }
        let strict_corr = opts.mode == VerifyMode::Strict
            || matches!(node.gate_status, NodeGateStatus::Approved)
            || proposal_scope.is_some();
        let mut alignment_matched = false;
        if let Some(ref ca) = node.claim_alignment {
            let st = ca.status.trim();
            if st != "MATCHED" {
                claim_alignment_mismatches += 1;
                let msg = format!(
                    "CLAIM_CORRESPONDENCE_MISMATCH: node '{nid}' claim_alignment.status is '{st}' (requires MATCHED)"
                );
                if strict_corr {
                    tax_fail.push(msg);
                } else {
                    tax_warn.push(msg);
                }
            } else {
                let stale_or_missing_sha = !matches!(
                    ca.reviewed_statement_sha256.as_deref().map(str::trim),
                    Some(rsha) if !rsha.is_empty() && rsha == node.statement_sha256.as_str()
                );
                if stale_or_missing_sha {
                    claim_alignment_mismatches += 1;
                    tax_fail.push(format!(
                        "STALE_CLAIM_ALIGNMENT: node '{nid}' claim_alignment.reviewed_statement_sha256 is missing or != statement_sha256 ({})",
                        node.statement_sha256
                    ));
                } else {
                    alignment_matched = true;
                }
            }
        }
        if node.discrepancy_record.is_some() && !alignment_matched {
            unresolved_discrepancy_records += 1;
            let msg = format!(
                "UNRESOLVED_DISCREPANCY_RECORD: node '{nid}' carries unresolved discrepancy_record without current MATCHED claim_alignment"
            );
            if strict_corr {
                tax_fail.push(msg);
            } else {
                tax_warn.push(msg);
            }
        }
        if opts.require_explicit_correspondence
            && matches!(node.bucket, Bucket::Derived)
            && node.artifacts.iter().any(|a| {
                matches!(
                    a,
                    ArtifactLocator::LeanDecl { .. } | ArtifactLocator::RustCheck { .. }
                )
            })
            && !alignment_matched
        {
            tax_fail.push(format!(
                "CLAIM_CORRESPONDENCE_UNREVIEWED: DERIVED node '{nid}' has formal/check artifacts without explicit MATCHED claim_alignment"
            ));
        }
        if let Some(ref rev) = node.taxonomy_review {
            if let Some(ref rsha) = rev.reviewed_statement_sha256 {
                if rsha != &node.statement_sha256 {
                    tax_fail.push(format!(
                        "STALE_TAXONOMY_REVIEW: node '{nid}' reviewed_statement_sha256 ({rsha}) != statement_sha256 ({})",
                        node.statement_sha256
                    ));
                }
            }
        }
        for subj in &node.subjects {
            if let Some(ref ssha) = subj.statement_sha256 {
                if ssha != &node.statement_sha256 {
                    tax_fail.push(format!(
                        "STALE_TAXONOMY_REVIEW: node '{nid}' subject '{}' statement_sha256 stale",
                        subj.code
                    ));
                }
            }
            if !store.subject_systems.contains_key(&subj.system) {
                tax_fail.push(format!(
                    "Node '{nid}': unregistered subject system '{}'",
                    subj.system
                ));
                continue;
            }
            if let Some(re) = compiled_patterns.get(&subj.system) {
                if !re.is_match(&subj.code) {
                    tax_fail.push(format!(
                        "Node '{nid}': subject code '{}' invalid for system '{}'",
                        subj.code, subj.system
                    ));
                }
            }
            if let Some(ref key) = subj.key {
                match store.vocabulary.get(key) {
                    Some(v) if v.system == subj.system && v.code == subj.code => {}
                    Some(v) => tax_fail.push(format!(
                        "Node '{nid}': subject key '{key}' maps to {}:{} instead of {}:{}",
                        v.system, v.code, subj.system, subj.code
                    )),
                    None => tax_fail.push(format!(
                        "Node '{nid}': unknown vocabulary key '{key}'"
                    )),
                }
            }
        }
    }
    for (eid, (_, edge)) in &store.edges {
        if !is_edge_in_scope(eid, edge, &scope_nodes, &scope_edges) || !edge.is_deductive {
            continue;
        }
        if let (Some((_, fn_node)), Some((_, tn_node))) = (
            store.nodes.get(&edge.from_id),
            store.nodes.get(&edge.to_id),
        ) {
            if let (Some(fs), Some(ts)) = (fn_node.subjects.first(), tn_node.subjects.first()) {
                if fs.system != ts.system {
                    let has_approved_doc = !edge.edge_terms_docs.is_empty()
                        && matches!(edge.gate_status, EdgeGateStatus::Approved)
                        && edge.edge_terms_docs.iter().all(|e| {
                            resolve_doc_entry(e, &store.terms_docs)
                                .is_ok_and(|d| matches!(d.approval_status, DocApprovalStatus::Approved))
                        });
                    if !has_approved_doc {
                        let msg = format!(
                            "CROSS_DOMAIN_DEDUCTIVE_EDGE: edge '{eid}' crosses {} -> {} without APPROVED EdgeTermsDoc (default bridge is motivates_bridge)",
                            fs.system, ts.system
                        );
                        if opts.mode == VerifyMode::Strict || proposal_scope.is_some() {
                            tax_fail.push(msg);
                        } else {
                            tax_warn.push(msg);
                        }
                    }
                }
            }
        }
    }
    summary.insert(
        "claim_alignment_mismatches".to_string(),
        claim_alignment_mismatches,
    );
    summary.insert(
        "unresolved_discrepancy_records".to_string(),
        unresolved_discrepancy_records,
    );
    checks.push(make_check(
        GateCheckId::TaxonomyReviewCurrent,
        tax_fail,
        tax_warn,
    ));

    let all_passed = checks.iter().all(|c| c.passed);
    let status = if all_passed {
        GateStatus::Pass
    } else if checks
        .first()
        .is_some_and(|c| !c.passed && !store.load_errors.is_empty())
    {
        GateStatus::Quarantined
    } else {
        GateStatus::Blocked
    };

    let mut receipt = GateReceipt {
        schema_version: GATE_RECEIPT_SCHEMA_VERSION.to_string(),
        target_id: target_id.to_string(),
        target_kind,
        mode: opts.mode,
        status,
        checks,
        summary,
        receipt_sha256: String::new(),
        evaluated_at_utc: utc_now_iso(),
    };
    receipt.receipt_sha256 = compute_receipt_sha256(&receipt).unwrap_or_default();
    receipt
}

fn group_incoming_routes<'a>(edges: &[&'a EdgeTransitionV2]) -> Vec<Vec<&'a EdgeTransitionV2>> {
    let mut grouped: BTreeMap<String, Vec<&'a EdgeTransitionV2>> = BTreeMap::new();
    let mut ungrouped: Vec<&'a EdgeTransitionV2> = Vec::new();
    for &edge in edges {
        let clean_groups: Vec<String> = edge
            .premise_group_ids
            .iter()
            .map(|g| g.trim())
            .filter(|g| !g.is_empty())
            .map(str::to_string)
            .collect();
        if clean_groups.is_empty() {
            ungrouped.push(edge);
        } else {
            for gid in clean_groups {
                grouped.entry(gid).or_default().push(edge);
            }
        }
    }
    if grouped.is_empty() {
        return if ungrouped.is_empty() {
            Vec::new()
        } else {
            vec![ungrouped]
        };
    }
    grouped
        .into_values()
        .map(|mut g_edges| {
            g_edges.extend(ungrouped.iter().copied());
            g_edges
        })
        .collect()
}

fn bounded_term_product_with_relevance(
    choices: &[&[BTreeSet<String>]],
    relevant: &BTreeSet<String>,
    limit: usize,
) -> (Vec<BTreeSet<String>>, bool) {
    let mut exact_est: usize = 1;
    let mut exceeds_limit = false;
    for group in choices {
        if !group.is_empty() {
            match exact_est.checked_mul(group.len()) {
                Some(prod) if prod <= limit => exact_est = prod,
                _ => {
                    exceeds_limit = true;
                    break;
                }
            }
        }
    }

    let pruned_owned: Vec<Vec<BTreeSet<String>>> = if exceeds_limit {
        choices
            .iter()
            .map(|group| {
                let mut seen_proj: BTreeSet<BTreeSet<String>> = BTreeSet::new();
                let mut kept: Vec<BTreeSet<String>> = Vec::new();
                for item in *group {
                    let proj: BTreeSet<String> = item.intersection(relevant).cloned().collect();
                    if seen_proj.insert(proj) {
                        kept.push(item.clone());
                    }
                }
                kept
            })
            .collect()
    } else {
        Vec::new()
    };

    let active_groups: Vec<&[BTreeSet<String>]> = if exceeds_limit {
        pruned_owned.iter().map(Vec::as_slice).collect()
    } else {
        choices.to_vec()
    };

    let mut rows: Vec<BTreeSet<String>> = vec![BTreeSet::new()];
    let mut truncated = false;
    for group in active_groups {
        if group.is_empty() {
            continue;
        }
        let mut next_rows: Vec<BTreeSet<String>> = Vec::new();
        'outer: for prefix in &rows {
            for item in group {
                let mut merged = prefix.clone();
                merged.extend(item.iter().cloned());
                if !next_rows.contains(&merged) {
                    if next_rows.len() >= limit {
                        truncated = true;
                        break 'outer;
                    }
                    next_rows.push(merged);
                }
            }
        }
        rows = next_rows;
    }
    (rows, truncated)
}

fn evaluate_terms_supplied_per_route(store: &LoadedStore, terms_fail: &mut Vec<String>) {
    let mut incoming_ded: BTreeMap<&str, Vec<&EdgeTransitionV2>> = store
        .nodes
        .keys()
        .map(|k| (k.as_str(), Vec::new()))
        .collect();
    let mut in_deg: BTreeMap<&str, usize> = store.nodes.keys().map(|k| (k.as_str(), 0)).collect();
    let mut adj: BTreeMap<&str, Vec<&str>> = store
        .nodes
        .keys()
        .map(|k| (k.as_str(), Vec::new()))
        .collect();

    for (_, edge) in store.edges.values() {
        if !edge.is_deductive {
            continue;
        }
        if store.nodes.contains_key(&edge.from_id) && store.nodes.contains_key(&edge.to_id) {
            if let Some(list) = incoming_ded.get_mut(edge.to_id.as_str()) {
                list.push(edge);
            }
            if let Some(d) = in_deg.get_mut(edge.to_id.as_str()) {
                *d += 1;
            }
            if let Some(list) = adj.get_mut(edge.from_id.as_str()) {
                list.push(edge.to_id.as_str());
            }
        }
    }

    let mut queue: VecDeque<&str> = in_deg
        .iter()
        .filter_map(|(k, d)| (*d == 0).then_some(*k))
        .collect();
    let mut topo: Vec<&str> = Vec::with_capacity(store.nodes.len());
    let mut in_topo: BTreeSet<&str> = BTreeSet::new();
    while let Some(u) = queue.pop_front() {
        topo.push(u);
        in_topo.insert(u);
        if let Some(nbrs) = adj.get(u) {
            for &v in nbrs {
                if let Some(d) = in_deg.get_mut(v) {
                    *d -= 1;
                    if *d == 0 {
                        queue.push_back(v);
                    }
                }
            }
        }
    }
    for k in store.nodes.keys() {
        if !in_topo.contains(k.as_str()) {
            topo.push(k.as_str());
        }
    }

    let mut supplied_by_node: BTreeMap<&str, Vec<BTreeSet<String>>> = BTreeMap::new();
    for nid in topo {
        let Some((_, node)) = store.nodes.get(nid) else {
            continue;
        };
        let local_defs: BTreeSet<String> = node
            .defines_terms
            .iter()
            .map(|t| t.trim())
            .filter(|t| !t.is_empty())
            .map(str::to_string)
            .collect();
        let local_holds: BTreeSet<String> = node
            .holds_on
            .iter()
            .map(|t| t.trim())
            .filter(|t| !t.is_empty())
            .map(str::to_string)
            .collect();
        let inc_edges = incoming_ded.get(nid).map(Vec::as_slice).unwrap_or(&[]);
        let routes = group_incoming_routes(inc_edges);

        if !matches!(node.bucket, Bucket::Derived) {
            let external_holds: BTreeSet<String> =
                local_holds.difference(&local_defs).cloned().collect();
            if routes.is_empty() {
                if !external_holds.is_empty() {
                    let missing: Vec<String> = external_holds.iter().cloned().collect();
                    terms_fail.push(format!(
                        "MISSING_SUPPLIES_TERMS_EDGE: node '{nid}' holds on unsupplied external term(s) [{}] without incoming deductive route",
                        missing.join(", ")
                    ));
                }
                supplied_by_node.insert(nid, vec![local_defs]);
                continue;
            }
            let mut satisfied_sets: Vec<BTreeSet<String>> = Vec::new();
            let mut best_missing: Option<Vec<String>> = None;
            let mut route_truncated = false;
            for route in &routes {
                let mut discharged: BTreeSet<String> = BTreeSet::new();
                let mut applied: BTreeSet<String> = BTreeSet::new();
                let mut parent_ids: Vec<&str> = Vec::new();
                for edge in route {
                    for dt in &edge.discharged_terms {
                        let clean = dt.trim();
                        if !clean.is_empty() {
                            discharged.insert(clean.to_string());
                        }
                    }
                    for ta in &edge.terms_applied {
                        let clean = ta.trim();
                        if !clean.is_empty() {
                            applied.insert(clean.to_string());
                        }
                    }
                    let pid = edge.from_id.as_str();
                    if supplied_by_node.contains_key(pid) && !parent_ids.contains(&pid) {
                        parent_ids.push(pid);
                    }
                }
                let parent_choices: Vec<&[BTreeSet<String>]> = parent_ids
                    .iter()
                    .filter_map(|p| supplied_by_node.get(p).map(Vec::as_slice))
                    .collect();
                let mut relevant: BTreeSet<String> = applied.clone();
                relevant.extend(external_holds.iter().cloned());
                let (combos, was_truncated) =
                    bounded_term_product_with_relevance(&parent_choices, &relevant, 4096);
                route_truncated = route_truncated || was_truncated;
                for combo in combos {
                    let mut avail = local_defs.clone();
                    avail.extend(combo);
                    let remaining: BTreeSet<String> =
                        avail.difference(&discharged).cloned().collect();
                    let mut missing: Vec<String> = Vec::new();
                    for t in &applied {
                        if !avail.contains(t) {
                            missing.push(t.clone());
                        }
                    }
                    for t in &external_holds {
                        if !remaining.contains(t) && !missing.contains(t) {
                            missing.push(t.clone());
                        }
                    }
                    if missing.is_empty() {
                        let mut propagated = remaining;
                        propagated.extend(local_defs.iter().cloned());
                        if !satisfied_sets.contains(&propagated) {
                            satisfied_sets.push(propagated);
                        }
                    } else if best_missing
                        .as_ref()
                        .map_or(true, |b| missing.len() < b.len())
                    {
                        best_missing = Some(missing);
                    }
                }
            }
            if !satisfied_sets.is_empty() {
                supplied_by_node.insert(nid, satisfied_sets);
            } else if route_truncated {
                terms_fail.push(format!(
                    "TERMS_SEARCH_BUDGET_EXHAUSTED: node '{nid}' term-route search exhausted cap (4096) without finding a valid witness or exhaustive refutation"
                ));
                supplied_by_node.insert(nid, vec![local_defs]);
            } else {
                let missing = best_missing
                    .unwrap_or_else(|| external_holds.iter().cloned().collect());
                terms_fail.push(format!(
                    "TERMS_SUPPLIED_VIOLATION: node '{nid}' lacks a deductive route supplying required term(s) [{}]",
                    missing.join(", ")
                ));
                supplied_by_node.insert(nid, vec![local_defs]);
            }
            continue;
        }

        // Bucket::Derived: every required term must be supplied by >= 1 deductive route (no catalog bypass)
        if routes.is_empty() {
            if !local_holds.is_empty() {
                let missing: Vec<String> = local_holds.iter().cloned().collect();
                terms_fail.push(format!(
                    "TERMS_SUPPLIED_VIOLATION: DERIVED node '{nid}' uses unsupplied term(s) [{}] without incoming deductive route (terms_catalog membership does not supply terms)",
                    missing.join(", ")
                ));
            }
            supplied_by_node.insert(nid, vec![BTreeSet::new()]);
            continue;
        }

        let mut satisfied_sets: Vec<BTreeSet<String>> = Vec::new();
        let mut best_missing: Option<Vec<String>> = None;
        let mut route_truncated = false;
        for route in &routes {
            let mut discharged: BTreeSet<String> = BTreeSet::new();
            let mut applied: BTreeSet<String> = BTreeSet::new();
            let mut parent_ids: Vec<&str> = Vec::new();
            for edge in route {
                for dt in &edge.discharged_terms {
                    let clean = dt.trim();
                    if !clean.is_empty() {
                        discharged.insert(clean.to_string());
                    }
                }
                for ta in &edge.terms_applied {
                    let clean = ta.trim();
                    if !clean.is_empty() {
                        applied.insert(clean.to_string());
                    }
                }
                let pid = edge.from_id.as_str();
                if supplied_by_node.contains_key(pid) && !parent_ids.contains(&pid) {
                    parent_ids.push(pid);
                }
            }
            let parent_choices: Vec<&[BTreeSet<String>]> = parent_ids
                .iter()
                .filter_map(|p| supplied_by_node.get(p).map(Vec::as_slice))
                .collect();
            let mut relevant: BTreeSet<String> = applied.clone();
            relevant.extend(local_holds.iter().cloned());
            let (combos, was_truncated) =
                bounded_term_product_with_relevance(&parent_choices, &relevant, 4096);
            route_truncated = route_truncated || was_truncated;
            for combo in combos {
                let mut avail = local_defs.clone();
                avail.extend(combo);
                let remaining: BTreeSet<String> = avail.difference(&discharged).cloned().collect();
                let mut missing: Vec<String> = Vec::new();
                for t in &applied {
                    if !avail.contains(t) {
                        missing.push(t.clone());
                    }
                }
                for t in &local_holds {
                    if !remaining.contains(t) && !missing.contains(t) {
                        missing.push(t.clone());
                    }
                }
                if missing.is_empty() {
                    let mut propagated = remaining;
                    propagated.extend(local_defs.iter().cloned());
                    if !satisfied_sets.contains(&propagated) {
                        satisfied_sets.push(propagated);
                    }
                } else if best_missing
                    .as_ref()
                    .map_or(true, |b| missing.len() < b.len())
                {
                    best_missing = Some(missing);
                }
            }
        }
        if !satisfied_sets.is_empty() {
            supplied_by_node.insert(nid, satisfied_sets);
        } else if route_truncated {
            terms_fail.push(format!(
                "TERMS_SEARCH_BUDGET_EXHAUSTED: DERIVED node '{nid}' term-route search exhausted cap (4096) without finding a valid witness or exhaustive refutation"
            ));
            supplied_by_node.insert(nid, vec![BTreeSet::new()]);
        } else {
            let missing =
                best_missing.unwrap_or_else(|| local_holds.iter().cloned().collect());
            terms_fail.push(format!(
                "TERMS_SUPPLIED_VIOLATION: DERIVED node '{nid}' lacks a deductive route supplying required term(s) [{}] (cross-group borrowing and catalog bypass forbidden)",
                missing.join(", ")
            ));
            supplied_by_node.insert(nid, vec![BTreeSet::new()]);
        }
    }

    // Validate supplies_terms edges do not claim terms not provided by from_id
    for (eid, (_, edge)) in &store.edges {
        if !matches!(edge.kind, crate::dag_v2::model::EdgeKind::SuppliesTerms) {
            continue;
        }
        let Some((_, from_node)) = store.nodes.get(&edge.from_id) else {
            continue;
        };
        let mut from_terms: BTreeSet<String> = from_node
            .defines_terms
            .iter()
            .map(|t| t.trim().to_string())
            .filter(|t| !t.is_empty())
            .collect();
        if let Some(sets) = supplied_by_node.get(edge.from_id.as_str()) {
            for s in sets {
                from_terms.extend(s.iter().cloned());
            }
        }
        if from_terms.is_empty() {
            terms_fail.push(format!(
                "SPURIOUS_SUPPLIES_TERMS_EDGE: edge '{eid}' source '{}' defines or supplies no terms",
                edge.from_id
            ));
            continue;
        }
        if !edge.terms_applied.is_empty() {
            for t in &edge.terms_applied {
                if !from_terms.contains(t) {
                    terms_fail.push(format!(
                        "SPURIOUS_SUPPLIES_TERMS_EDGE: edge '{eid}' claims terms_applied '{t}' not provided by '{}'",
                        edge.from_id
                    ));
                }
            }
        } else if edge.premise_group_ids.is_empty() && edge.discharged_terms.is_empty() {
            if let Some((_, to_node)) = store.nodes.get(&edge.to_id) {
                let to_holds: BTreeSet<String> = to_node
                    .holds_on
                    .iter()
                    .map(|t| t.trim().to_string())
                    .collect();
                if from_terms.is_disjoint(&to_holds) {
                    terms_fail.push(format!(
                        "SPURIOUS_SUPPLIES_TERMS_EDGE: '{} -> {}' has supplies_terms edge not matched by holds_on",
                        edge.from_id, edge.to_id
                    ));
                }
            }
        }
    }
}

fn make_check(id: GateCheckId, failures: Vec<String>, warnings: Vec<String>) -> GateCheck {
    let passed = failures.is_empty();
    GateCheck {
        id,
        passed,
        status: if passed {
            "PASS".to_string()
        } else {
            "FAIL".to_string()
        },
        failures,
        warnings,
    }
}

fn resolve_doc_entry<'a>(
    entry: &'a EdgeTermsDocEntry,
    docs_map: &'a BTreeMap<String, EdgeTermsDoc>,
) -> Result<&'a EdgeTermsDoc, String> {
    match entry {
        EdgeTermsDocEntry::Inline(doc) => Ok(doc),
        EdgeTermsDocEntry::Ref(doc_id) => docs_map
            .get(doc_id)
            .ok_or_else(|| format!("missing referenced EdgeTermsDoc '{doc_id}' in terms_docs/")),
    }
}

fn validate_doc_schema(doc: &EdgeTermsDoc, ctx: &str, failures: &mut Vec<String>) {
    if doc.doc_id.trim().is_empty() || doc.title.trim().is_empty() || doc.rationale.trim().is_empty() {
        failures.push(format!("{ctx}: EdgeTermsDoc '{}' has empty doc_id/title/rationale", doc.doc_id));
    }
    if doc.rule_ids.is_empty() || doc.terms_applied.is_empty() || doc.witness_locators.is_empty() {
        failures.push(format!(
            "{ctx}: EdgeTermsDoc '{}' requires non-empty rule_ids, terms_applied, and witness_locators",
            doc.doc_id
        ));
    }
    if let Some(term) = forbidden_term(&doc.title) {
        failures.push(format!(
            "{ctx}: EdgeTermsDoc '{}' Claim Hygiene forbidden term '{term}' in title",
            doc.doc_id
        ));
    }
    if let Some(term) = forbidden_term(&doc.rationale) {
        failures.push(format!(
            "{ctx}: EdgeTermsDoc '{}' Claim Hygiene forbidden term '{term}' in rationale",
            doc.doc_id
        ));
    }
    if !is_hex64(&doc.doc_sha256) {
        failures.push(format!(
            "{ctx}: EdgeTermsDoc '{}' invalid 64-hex doc_sha256",
            doc.doc_id
        ));
    } else {
        match compute_doc_sha256(doc) {
            Ok(actual) if actual == doc.doc_sha256 => {}
            Ok(actual) => failures.push(format!(
                "{ctx}: EdgeTermsDoc '{}' doc_sha256 mismatch (recorded {}, actual {actual})",
                doc.doc_id, doc.doc_sha256
            )),
            Err(e) => failures.push(format!("{ctx}: cannot hash EdgeTermsDoc '{}': {e}", doc.doc_id)),
        }
    }
}

fn is_valid_domain_id(id: &str) -> bool {
    let Some((prefix, suffix)) = id.split_once('-') else {
        return false;
    };
    let mut pbytes = prefix.bytes();
    let Some(first) = pbytes.next() else {
        return false;
    };
    if !first.is_ascii_uppercase() {
        return false;
    }
    if !pbytes.all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') {
        return false;
    }
    !suffix.is_empty()
        && suffix
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn is_node_in_scope(
    nid: &str,
    scope_nodes: &Option<BTreeSet<String>>,
    scope_edges: &Option<BTreeSet<String>>,
    edges: &BTreeMap<String, (String, EdgeTransitionV2)>,
) -> bool {
    match (scope_nodes, scope_edges) {
        (None, None) => true,
        (Some(ns), _) if ns.contains(nid) => true,
        (_, Some(es)) => es.iter().any(|eid| {
            edges
                .get(eid)
                .is_some_and(|(_, e)| e.from_id == nid || e.to_id == nid)
        }),
        _ => false,
    }
}

fn is_edge_in_scope(
    eid: &str,
    edge: &EdgeTransitionV2,
    scope_nodes: &Option<BTreeSet<String>>,
    scope_edges: &Option<BTreeSet<String>>,
) -> bool {
    match (scope_nodes, scope_edges) {
        (None, None) => true,
        (Some(_), Some(es)) => es.contains(eid),
        (None, Some(es)) => es.contains(eid),
        (Some(ns), None) => ns.contains(&edge.from_id) || ns.contains(&edge.to_id),
    }
}
