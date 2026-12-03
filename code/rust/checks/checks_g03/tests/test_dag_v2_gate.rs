//! Comprehensive unit and integration tests for `checks_g03::dag_v2` (all 9 fail-closed checks).

use checks_g03::dag_v2::hash::{compute_doc_sha256, fs_stem, shard_prefix};
use checks_g03::dag_v2::{
    sha256_hex, verify_proposal, verify_store, ArtifactLocator, Bucket, ClaimAlignment,
    ClaimHygieneScope, DagNodeV2, DiscrepancyRecord, DocApprovalStatus, EdgeGateStatus, EdgeKind,
    EdgeTermsDoc, EdgeTermsDocEntry, EdgeTransitionV2, ExternalScheme, GateCheckId, GateStatus,
    ManifestCounts, ManifestV2, MemoryStoreReader, NodeGateStatus, ProposalV2, ShardingSpec,
    SubjectRef, SubjectRole, SubjectSystemDef, TargetKind, TaxonomyReview, VerifyMode,
    VerifyOptions, VocabularyEntry, DAG_V2_SCHEMA_VERSION,
};
use std::collections::BTreeMap;
use std::path::PathBuf;

fn make_doc(
    doc_id: &str,
    status: DocApprovalStatus,
    reviewer: Option<&str>,
    witness_locators: Vec<ArtifactLocator>,
) -> EdgeTermsDoc {
    let mut doc = EdgeTermsDoc {
        doc_id: doc_id.to_string(),
        title: "Finite carrier transfer".to_string(),
        rule_ids: vec!["RULE-01".to_string()],
        terms_applied: vec!["MED_T1".to_string()],
        rationale: "Constructive finite-carrier derivation step.".to_string(),
        countermodels_and_excluded_scope: vec!["Infinite carriers excluded.".to_string()],
        witness_locators,
        approval_status: status,
        doc_sha256: String::new(),
        reviewer_ref: reviewer.map(str::to_string),
    };
    doc.doc_sha256 = compute_doc_sha256(&doc).expect("hash doc");
    doc
}

fn make_node(
    id: &str,
    code: &str,
    bucket: Bucket,
    holds_on: Vec<&str>,
    defines_terms: Vec<&str>,
    subjects: Vec<SubjectRef>,
    artifacts: Vec<ArtifactLocator>,
    gate_status: NodeGateStatus,
) -> DagNodeV2 {
    let statement = format!("Statement for {id} on declared finite carrier.");
    let stmt_sha = sha256_hex(statement.as_bytes());
    DagNodeV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        id: id.to_string(),
        code: code.to_string(),
        title: format!("Claim {id}"),
        statement,
        statement_sha256: stmt_sha.clone(),
        bucket,
        status_detail: match bucket {
            Bucket::Derived => "LEAN4_VERIFIED".to_string(),
            Bucket::Owed => "SUPPLIED_HOST_TERMS".to_string(),
            Bucket::Imagined => "PLANNED_STAGE".to_string(),
        },
        layer: "1_CORE".to_string(),
        holds_on: holds_on.into_iter().map(str::to_string).collect(),
        defines_terms: defines_terms.into_iter().map(str::to_string).collect(),
        subjects,
        outgoing_edge_ids: Vec::new(),
        incoming_edge_ids: Vec::new(),
        artifacts,
        revision: 1,
        gate_status,
        research_map_refs: None,
        claim_role: Some("theorem".to_string()),
        price_evidence: None,
        claim_alignment: None,
        evidence_class: None,
        discrepancy_record: None,
        related_results: None,
        legacy_source_record: None,
        taxonomy_review: Some(TaxonomyReview {
            reviewed_statement_sha256: Some(stmt_sha),
            topic_review: Some("statement-reviewed".to_string()),
            slug: Some("finite-carrier".to_string()),
            status: Some("CURRENT".to_string()),
            rationale: Some("Matched domain.".to_string()),
            matching_source: None,
            comparison: None,
            reviewed_at_utc: None,
        }),
        gate_receipt_sha256: None,
    }
}

fn put_node(store: &mut MemoryStoreReader, node: &DagNodeV2) {
    let rel = format!("nodes/{}/{}.json", shard_prefix(&node.id), fs_stem(&node.id));
    store.insert_v2_text(rel, serde_json::to_string_pretty(node).expect("serialize node"));
}

fn put_edge(store: &mut MemoryStoreReader, edge: &EdgeTransitionV2) {
    let rel = format!(
        "edges/{}/{}.json",
        shard_prefix(&edge.edge_id),
        fs_stem(&edge.edge_id)
    );
    store.insert_v2_text(rel, serde_json::to_string_pretty(edge).expect("serialize edge"));
}

fn put_doc(store: &mut MemoryStoreReader, doc: &EdgeTermsDoc) {
    let rel = format!(
        "terms_docs/{}/{}.json",
        shard_prefix(&doc.doc_id),
        fs_stem(&doc.doc_id)
    );
    store.insert_v2_text(rel, serde_json::to_string_pretty(doc).expect("serialize doc"));
}

fn base_memory_fixture() -> (MemoryStoreReader, VerifyOptions) {
    let mut mem = MemoryStoreReader::new();
    let lean_core = "theorem med_base : True := trivial\n";
    let lean_core_sha = sha256_hex(lean_core.as_bytes());
    let lean_dep = "-- helper import\n";
    let lean_dep_sha = sha256_hex(lean_dep.as_bytes());
    let lean_src = "import MedHelper\ntheorem med_step : True := trivial\n";
    let lean_src_sha = sha256_hex(lean_src.as_bytes());

    mem.insert_repo_text("lean4/MedHelper.lean", lean_dep);
    mem.insert_repo_text("lean4/MedBase.lean", lean_core);
    mem.insert_repo_text("lean4/MedStep.lean", lean_src);

    let base_receipt = serde_json::json!({
        "verified": true,
        "source": "lean4/MedBase.lean",
        "source_sha256": lean_core_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": { "med_base": ["propext"] }
    });
    mem.insert_repo_text(
        "dag/derivations/med_base_rec.json",
        serde_json::to_string(&base_receipt).unwrap(),
    );

    let step_receipt = serde_json::json!({
        "verified": true,
        "source": "lean4/MedStep.lean",
        "source_sha256": lean_src_sha,
        "direct_imports": { "lean4/MedHelper.lean": lean_dep_sha },
        "import_closure": { "lean4/MedHelper.lean": lean_dep_sha },
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": { "med_step": ["propext"] }
    });
    mem.insert_repo_text(
        "dag/derivations/med_step_rec.json",
        serde_json::to_string(&step_receipt).unwrap(),
    );

    let systems = vec![
        SubjectSystemDef {
            system: "MeSH".to_string(),
            domain: "Medicine".to_string(),
            label: "MeSH".to_string(),
            url: "https://meshb.nlm.nih.gov/".to_string(),
            code_pattern: "^D[0-9]{6}$".to_string(),
            cross_domain_default_edge: EdgeKind::MotivatesBridge,
            verifier_adapter: None,
        },
        SubjectSystemDef {
            system: "IEEE".to_string(),
            domain: "Engineering".to_string(),
            label: "IEEE".to_string(),
            url: "https://ieee.org".to_string(),
            code_pattern: "^[A-Za-z0-9._:/-]+$".to_string(),
            cross_domain_default_edge: EdgeKind::MotivatesBridge,
            verifier_adapter: None,
        },
        SubjectSystemDef {
            system: "ATLA".to_string(),
            domain: "Theology".to_string(),
            label: "ATLA".to_string(),
            url: "https://atla.com".to_string(),
            code_pattern: "^[A-Za-z0-9._:/-]+$".to_string(),
            cross_domain_default_edge: EdgeKind::MotivatesBridge,
            verifier_adapter: None,
        },
        SubjectSystemDef {
            system: "ACM_CCS".to_string(),
            domain: "ComputerScience".to_string(),
            label: "ACM CCS".to_string(),
            url: "https://dl.acm.org/ccs".to_string(),
            code_pattern: "^[0-9]{8}$".to_string(),
            cross_domain_default_edge: EdgeKind::Derives,
            verifier_adapter: None,
        },
    ];
    mem.insert_repo_text(
        "dag/taxonomy/subject_systems.json",
        serde_json::to_string(&systems).unwrap(),
    );

    let vocab = vec![VocabularyEntry {
        key: "clinical-epidemiology".to_string(),
        system: "MeSH".to_string(),
        code: "D004813".to_string(),
        label: "Epidemiology".to_string(),
        url: "https://meshb.nlm.nih.gov/".to_string(),
        title_pattern: "epidemiolog".to_string(),
    }];
    mem.insert_repo_text(
        "dag/taxonomy/vocabulary.json",
        serde_json::to_string(&vocab).unwrap(),
    );

    let mut terms_catalog = BTreeMap::new();
    terms_catalog.insert("MED_T1".to_string(), "MED-001".to_string());
    mem.insert_v2_text(
        "indexes/terms_catalog.json",
        serde_json::to_string(&terms_catalog).unwrap(),
    );

    let mesh_sub = SubjectRef {
        system: "MeSH".to_string(),
        code: "D004813".to_string(),
        key: Some("clinical-epidemiology".to_string()),
        label: Some("Epidemiology".to_string()),
        role: Some(SubjectRole::Primary),
        statement_sha256: None,
        review_slug: None,
    };

    let doc = make_doc(
        "DOC-MED-1",
        DocApprovalStatus::Approved,
        Some("reviewer-1"),
        vec![ArtifactLocator::LocalDisk {
            role: "witness".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: Some(1),
            line_end: Some(2),
            content_sha256: Some(lean_src_sha.clone()),
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    put_doc(&mut mem, &doc);

    let edge_id = "EDGE::MED-001::supplies_terms::MED-002".to_string();
    let mut n1 = make_node(
        "MED-001",
        "MED-BASE",
        Bucket::Owed,
        vec!["MED_T1"],
        vec!["MED_T1"],
        vec![mesh_sub.clone()],
        vec![],
        NodeGateStatus::Owed,
    );
    n1.outgoing_edge_ids.push(edge_id.clone());

    let mut n2 = make_node(
        "MED-002",
        "MED-STEP",
        Bucket::Derived,
        vec!["MED_T1"],
        vec![],
        vec![mesh_sub],
        vec![ArtifactLocator::LeanDecl {
            role: "primary_lean_proof".to_string(),
            module: "MedStep".to_string(),
            file: "lean4/MedStep.lean".to_string(),
            theorems: vec!["med_step".to_string()],
            receipt_path: Some("dag/derivations/med_step_rec.json".to_string()),
            allowed_axioms: Some(vec!["propext".to_string()]),
            source_sha256: Some(lean_src_sha),
            correspondence_status: None,
        }],
        NodeGateStatus::Approved,
    );
    n2.incoming_edge_ids.push(edge_id.clone());

    let edge = EdgeTransitionV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        edge_id: edge_id.clone(),
        from_id: "MED-001".to_string(),
        to_id: "MED-002".to_string(),
        kind: EdgeKind::SuppliesTerms,
        is_deductive: true,
        premise_group_ids: vec!["GRP-1".to_string()],
        terms_applied: vec!["MED_T1".to_string()],
        discharged_terms: vec![],
        edge_terms_docs: vec![EdgeTermsDocEntry::Ref("DOC-MED-1".to_string())],
        gate_status: EdgeGateStatus::Approved,
        gate_receipt_sha256: None,
        note: "Supplies MED_T1.".to_string(),
        note_sha256: None,
    };

    put_node(&mut mem, &n1);
    put_node(&mut mem, &n2);
    put_edge(&mut mem, &edge);

    let manifest = ManifestV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        title: "Domain-Agnostic Test DAG".to_string(),
        description: "Test DAG without hardcoded N00-N33 or DER/OWE.".to_string(),
        migrated_from_v1_sha256: sha256_hex(b"v1"),
        snapshot_seq: 1,
        sharding_spec: ShardingSpec {
            algorithm: "sha256_prefix".to_string(),
            prefix_hex_chars: 2,
            max_stem_chars: 80,
            colon_replacement: "__".to_string(),
        },
        buckets: BTreeMap::new(),
        claim_hygiene_scope: ClaimHygieneScope {
            supports: "Supports bounded check.".to_string(),
            does_not_support: "Does not support continuum claims.".to_string(),
            narrowest_defensible_claim: "Verified on declared finite carrier.".to_string(),
            next_test_needed: "Add more tests.".to_string(),
        },
        review_checkpoints: Vec::new(),
        subject_systems_ref: "dag/taxonomy/subject_systems.json".to_string(),
        vocabulary_extensions_dir: None,
        source_graphs_ref: "indexes/source_graphs_tfqm.json".to_string(),
        terms_catalog_ref: Some("indexes/terms_catalog.json".to_string()),
        lean_inventory_ref: None,
        counts: ManifestCounts {
            nodes: 2,
            edges: 1,
            terms_docs: 1,
            terms_catalog: 1,
            lean_modules: 1,
            lean_theorems: 1,
        },
    };
    mem.insert_v2_text("manifest.json", serde_json::to_string(&manifest).unwrap());

    let opts = VerifyOptions::new(PathBuf::from("."), PathBuf::from("dag/v2"));
    (mem, opts)
}

fn check_failed(receipt: &checks_g03::dag_v2::GateReceipt, id: GateCheckId) -> bool {
    receipt
        .checks
        .iter()
        .find(|c| c.id == id)
        .is_some_and(|c| !c.passed)
}

#[test]
fn domain_agnostic_positive_store_passes_all_9_checks_and_is_deterministic() {
    let (mem, opts) = base_memory_fixture();
    let r1 = verify_store(&mem, &opts);
    let r2 = verify_store(&mem, &opts);
    assert_eq!(r1.status, GateStatus::Pass, "failures: {:?}", r1.checks);
    assert_eq!(r1.checks.len(), 9);
    assert!(r1.checks.iter().all(|c| c.passed));
    assert_eq!(r1.receipt_sha256, r2.receipt_sha256);
}

#[test]
fn asymmetric_edge_link_fails_closed() {
    let (mut mem, opts) = base_memory_fixture();
    let rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&rel]).unwrap();
    n2.incoming_edge_ids.clear();
    put_node(&mut mem, &n2);
    let r = verify_store(&mem, &opts);
    assert_eq!(r.status, GateStatus::Blocked);
    assert!(check_failed(&r, GateCheckId::BidirectionalLinkIntact));
}

#[test]
fn deductive_cycle_fails_while_motivates_bridge_cycle_is_allowed() {
    let (mut mem, opts) = base_memory_fixture();
    let mut n1: DagNodeV2 = serde_json::from_slice(
        &mem.v2_files[&format!("nodes/{}/{}.json", shard_prefix("MED-001"), fs_stem("MED-001"))],
    )
    .unwrap();
    let mut n2: DagNodeV2 = serde_json::from_slice(
        &mem.v2_files[&format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"))],
    )
    .unwrap();

    // First test motivates_bridge back-edge MED-002 -> MED-001 -> must PASS
    let bridge_id = "EDGE::MED-002::motivates_bridge::MED-001".to_string();
    n2.outgoing_edge_ids.push(bridge_id.clone());
    n1.incoming_edge_ids.push(bridge_id.clone());
    let bridge = EdgeTransitionV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        edge_id: bridge_id.clone(),
        from_id: "MED-002".to_string(),
        to_id: "MED-001".to_string(),
        kind: EdgeKind::MotivatesBridge,
        is_deductive: false,
        premise_group_ids: vec![],
        terms_applied: vec![],
        discharged_terms: vec![],
        edge_terms_docs: vec![],
        gate_status: EdgeGateStatus::Approved,
        gate_receipt_sha256: None,
        note: "Analogical feedback.".to_string(),
        note_sha256: None,
    };
    put_node(&mut mem, &n1);
    put_node(&mut mem, &n2);
    put_edge(&mut mem, &bridge);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    // Replace with deductive extends_to back-edge -> must FAIL ACYCLIC_DEDUCTIVE
    let doc = make_doc("DOC-BACK", DocApprovalStatus::Approved, Some("rev"), vec![
        ArtifactLocator::LocalDisk {
            role: "w".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: None,
            line_end: None,
            content_sha256: None,
            symbol: None,
            note: None,
            correspondence_status: None,
        },
    ]);
    put_doc(&mut mem, &doc);
    let cyc_edge = EdgeTransitionV2 {
        kind: EdgeKind::ExtendsTo,
        is_deductive: true,
        edge_terms_docs: vec![EdgeTermsDocEntry::Ref("DOC-BACK".to_string())],
        ..bridge
    };
    put_edge(&mut mem, &cyc_edge);
    let r = verify_store(&mem, &opts);
    assert_eq!(r.status, GateStatus::Blocked);
    assert!(check_failed(&r, GateCheckId::AcyclicDeductive));
}

#[test]
fn pending_or_missing_edge_doc_fails_strict_but_migrated_baseline_flags_legacy() {
    let (mut mem, opts) = base_memory_fixture();
    let doc = make_doc(
        "DOC-MED-1",
        DocApprovalStatus::Pending,
        Some("reviewer-1"),
        vec![ArtifactLocator::LocalDisk {
            role: "w".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: None,
            line_end: None,
            content_sha256: None,
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    put_doc(&mut mem, &doc);
    let r = verify_store(&mem, &opts);
    assert_eq!(r.status, GateStatus::Blocked);
    assert!(check_failed(&r, GateCheckId::EdgeDocsComplete));

    // Legacy unattested edge fails strict, passes migrated-baseline with summary count
    let edge_rel = format!(
        "edges/{}/{}.json",
        shard_prefix("EDGE::MED-001::supplies_terms::MED-002"),
        fs_stem("EDGE::MED-001::supplies_terms::MED-002")
    );
    let mut edge: EdgeTransitionV2 = serde_json::from_slice(&mem.v2_files[&edge_rel]).unwrap();
    edge.gate_status = EdgeGateStatus::LegacyUnattested;
    edge.edge_terms_docs.clear();
    put_edge(&mut mem, &edge);
    assert!(check_failed(&verify_store(&mem, &opts), GateCheckId::EdgeDocsComplete));

    let mut base_opts = opts.clone();
    base_opts.mode = VerifyMode::MigratedBaseline;
    let r_base = verify_store(&mem, &base_opts);
    assert_eq!(r_base.status, GateStatus::Pass, "checks: {:?}", r_base.checks);
    assert_eq!(r_base.summary.get("legacy_unattested_edges"), Some(&1));
}

#[test]
fn lean_receipt_follows_registered_source_and_import_moves_and_rechecks_bytes() {
    let (mut mem, opts) = base_memory_fixture();
    let moves = serde_json::json!({
        "lean4/MedStep.lean": "fm/lean/Math/MedStep.lean",
        "lean4/MedHelper.lean": "fm/lean/Math/MedHelper.lean"
    });
    for (from, to) in moves.as_object().unwrap() {
        let bytes = mem.repo_files.remove(from).unwrap();
        mem.repo_files.insert(to.as_str().unwrap().to_owned(), bytes);
    }
    mem.insert_repo_text("dag/derivations/lean_receipt_relocations.json", moves.to_string());
    let result = verify_store(&mem, &opts);
    assert!(!check_failed(&result, GateCheckId::LeanAxiomAndReceiptValid));
    mem.insert_repo_text("fm/lean/Math/MedHelper.lean", "-- changed dependency\n");
    let result = verify_store(&mem, &opts);
    assert!(check_failed(&result, GateCheckId::LeanAxiomAndReceiptValid));
}

#[test]
fn lean_classical_choice_and_stale_import_closure_fail_closed() {
    let (mut mem, opts) = base_memory_fixture();
    let bad_receipt = serde_json::json!({
        "verified": true,
        "source": "lean4/MedStep.lean",
        "source_sha256": sha256_hex(mem.repo_files["lean4/MedStep.lean"].as_slice()),
        "direct_imports": { "lean4/MedHelper.lean": sha256_hex(mem.repo_files["lean4/MedHelper.lean"].as_slice()) },
        "import_closure": { "lean4/MedHelper.lean": sha256_hex(mem.repo_files["lean4/MedHelper.lean"].as_slice()) },
        "allowed_axioms": ["propext", "Classical.choice"],
        "dependencies": { "med_step": ["Classical.choice"] }
    });
    mem.insert_repo_text(
        "dag/derivations/med_step_rec.json",
        serde_json::to_string(&bad_receipt).unwrap(),
    );
    let r1 = verify_store(&mem, &opts);
    assert!(check_failed(&r1, GateCheckId::LeanAxiomAndReceiptValid));

    // Mutate imported file without updating receipt -> must fail import closure SHA
    mem.insert_repo_text("lean4/MedHelper.lean", "-- mutated helper\n");
    let good_ax = serde_json::json!({
        "verified": true,
        "source": "lean4/MedStep.lean",
        "source_sha256": sha256_hex(mem.repo_files["lean4/MedStep.lean"].as_slice()),
        "direct_imports": { "lean4/MedHelper.lean": sha256_hex(b"-- helper import\n") },
        "import_closure": { "lean4/MedHelper.lean": sha256_hex(b"-- helper import\n") },
        "allowed_axioms": ["propext"],
        "dependencies": { "med_step": ["propext"] }
    });
    mem.insert_repo_text(
        "dag/derivations/med_step_rec.json",
        serde_json::to_string(&good_ax).unwrap(),
    );
    let r2 = verify_store(&mem, &opts);
    assert!(check_failed(&r2, GateCheckId::LeanAxiomAndReceiptValid));
}

#[test]
fn rust_receipt_accepts_v2_and_relocated_topic_v1_but_rejects_python_v1_and_stale_sha() {
    let (mut mem, opts) = base_memory_fixture();
    let rs_code = "// test\n";
    let rs_sha = sha256_hex(rs_code.as_bytes());
    mem.insert_repo_text("code/rust/src/checks/checks_g03/tests/test_med.rs", rs_code);
    let rec_v2 = serde_json::json!({
        "schema": "omega_codex.gated_execution_receipt/2",
        "exit_code": 0,
        "result": "PASS",
        "tests_run": 2,
        "failures": 0,
        "errors": 0,
        "skipped": 0,
        "bound_sha256": {
            "code/rust/checks/checks_g03/tests/test_med.rs": rs_sha
        }
    });
    mem.insert_repo_text(
        "dag/derivations/med_rust_v2.json",
        serde_json::to_string(&rec_v2).unwrap(),
    );

    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();
    n2.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(),
        crate_name: "checks_g03".to_string(),
        target: "test:test_med".to_string(),
        test_name: None,
        file: Some("code/rust/src/checks/checks_g03/tests/test_med.rs".to_string()),
        receipt_path: Some("dag/derivations/med_rust_v2.json".to_string()),
        bound_sha256: None,
        correspondence_status: None,
    });
    put_node(&mut mem, &n2);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    // Reject /1 Python receipt
    let py_v1 = serde_json::json!({
        "schema": "omega_codex.gated_execution_receipt/1",
        "exit_code": 0,
        "result": "PASS",
        "tests_run": 2,
        "failures": 0,
        "errors": 0,
        "skipped": 0,
        "bound_sha256": { "code/rust/src/checks/checks_g03/tests/test_med.rs": rs_sha }
    });
    mem.insert_repo_text("dag/derivations/med_rust_v2.json", serde_json::to_string(&py_v1).unwrap());
    assert!(check_failed(&verify_store(&mem, &opts), GateCheckId::RustReceiptValid));

    // Accept *_rust_verification/1 when file_sha256 matches, reject when stale
    let topic_rec = serde_json::json!({
        "schema": "omega_codex.med_rust_verification/1",
        "exit_status": 0,
        "tests": { "passed": ["t1"], "failed": 0, "ignored": 0 },
        "file_sha256": { "code/rust/src/checks/checks_g03/tests/test_med.rs": rs_sha }
    });
    mem.insert_repo_text("dag/derivations/med_rust_v2.json", serde_json::to_string(&topic_rec).unwrap());
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    mem.insert_repo_text("code/rust/src/checks/checks_g03/tests/test_med.rs", "// drifted\n");
    assert!(check_failed(&verify_store(&mem, &opts), GateCheckId::RustReceiptValid));
}

#[test]
fn all_9_artifact_locators_and_stale_statement_sha_and_proposal_gate() {
    let (mut mem, opts) = base_memory_fixture();
    mem.git_objects = Some(["a".repeat(40), "b".repeat(40)].into_iter().collect());

    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();
    n2.artifacts.extend(vec![
        ArtifactLocator::GitBlob {
            role: "pin".to_string(),
            repo: "omega_codex".to_string(),
            commit_sha: "a".repeat(40),
            path: "lean4/MedStep.lean".to_string(),
            git_blob_sha: Some("b".repeat(40)),
            line_start: None,
            line_end: None,
            symbol: None,
            correspondence_status: None,
        },
        ArtifactLocator::VectorStore {
            role: "vec".to_string(),
            provider: "pgvector".to_string(),
            store_id: "vs1".to_string(),
            file_id: "f1".to_string(),
            chunk_id: Some("c1".to_string()),
            embedding_text_sha256: Some(sha256_hex(b"embed")),
            correspondence_status: None,
        },
        ArtifactLocator::PostgresPgvector {
            role: "pg".to_string(),
            dsn_alias: "primary".to_string(),
            schema: "omega_memory".to_string(),
            table: "claims".to_string(),
            primary_key: "MED-002".to_string(),
            snapshot_revision: Some(1),
            correspondence_status: None,
        },
        ArtifactLocator::GraphDb {
            role: "graph".to_string(),
            engine: "neo4j".to_string(),
            node_uri: "dag://MED-002".to_string(),
            query: None,
            correspondence_status: None,
        },
        ArtifactLocator::ObjectStorage {
            role: "cas".to_string(),
            provider: "vercel_blob".to_string(),
            bucket: "omega-cas".to_string(),
            storage_key: "ab/med-002.pdf".to_string(),
            content_sha256: sha256_hex(b"pdf"),
            byte_size: Some(3),
            correspondence_status: None,
        },
        ArtifactLocator::ExternalUri {
            role: "zenodo".to_string(),
            scheme: ExternalScheme::Zenodo,
            uri: "https://zenodo.org/records/1".to_string(),
            identifier: "10.5281/zenodo.1".to_string(),
            cached_cas_sha256: Some(sha256_hex(b"z")),
            triage_disposition: Some("REVIEWED".to_string()),
            correspondence_status: None,
        },
    ]);
    put_node(&mut mem, &n2);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    // Mutate statement without updating taxonomy_review.reviewed_statement_sha256
    n2.statement = "Updated clinical claim.".to_string();
    n2.statement_sha256 = sha256_hex(n2.statement.as_bytes());
    put_node(&mut mem, &n2);
    let r_stale = verify_store(&mem, &opts);
    assert!(check_failed(&r_stale, GateCheckId::TaxonomyReviewCurrent));

    // Restore n2, test verify_proposal (positive + negative)
    let (mem2, opts2) = base_memory_fixture();
    let step_sha = sha256_hex(mem2.repo_files["lean4/MedStep.lean"].as_slice());
    let prop_doc = make_doc(
        "DOC-PROP-1",
        DocApprovalStatus::Approved,
        Some("reviewer-2"),
        vec![ArtifactLocator::LocalDisk {
            role: "w".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: None,
            line_end: None,
            content_sha256: Some(step_sha.clone()),
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    let edge_id = "EDGE::MED-002::derives::ENG-001".to_string();
    let sup_edge_id = "EDGE::MED-001::supplies_terms::ENG-001".to_string();
    let mut n1_orig: DagNodeV2 = serde_json::from_slice(
        &mem2.v2_files[&format!("nodes/{}/{}.json", shard_prefix("MED-001"), fs_stem("MED-001"))],
    )
    .unwrap();
    n1_orig.outgoing_edge_ids.push(sup_edge_id.clone());
    let mut n2_orig: DagNodeV2 = serde_json::from_slice(
        &mem2.v2_files[&format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"))],
    )
    .unwrap();
    n2_orig.outgoing_edge_ids.push(edge_id.clone());
    let mut eng_node = make_node(
        "ENG-001",
        "ENG-CTRL",
        Bucket::Derived,
        vec!["MED_T1"],
        vec![],
        vec![SubjectRef {
            system: "IEEE".to_string(),
            code: "Control_Systems".to_string(),
            key: None,
            label: None,
            role: Some(SubjectRole::Primary),
            statement_sha256: None,
            review_slug: None,
        }],
        vec![ArtifactLocator::LeanDecl {
            role: "primary_lean_proof".to_string(),
            module: "MedStep".to_string(),
            file: "lean4/MedStep.lean".to_string(),
            theorems: vec!["med_step".to_string()],
            receipt_path: Some("dag/derivations/med_step_rec.json".to_string()),
            allowed_axioms: None,
            source_sha256: None,
            correspondence_status: None,
        }],
        NodeGateStatus::Approved,
    );
    eng_node.incoming_edge_ids.push(sup_edge_id.clone());
    eng_node.incoming_edge_ids.push(edge_id.clone());

    let sup_doc = make_doc(
        "DOC-PROP-SUP",
        DocApprovalStatus::Approved,
        Some("reviewer-2"),
        vec![ArtifactLocator::LocalDisk {
            role: "w".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: None,
            line_end: None,
            content_sha256: Some(step_sha),
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );

    let mut valid_prop = ProposalV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        proposal_id: "PROP-ENG-1".to_string(),
        snapshot_revision: 1,
        actor_ref: Some("agent-1".to_string()),
        target_kind: TargetKind::Proposal,
        gate_status: "QUARANTINED_UNVERIFIED".to_string(),
        nodes: vec![n1_orig, n2_orig, eng_node],
        edges: vec![
            EdgeTransitionV2 {
                schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
                edge_id: sup_edge_id,
                from_id: "MED-001".to_string(),
                to_id: "ENG-001".to_string(),
                kind: EdgeKind::SuppliesTerms,
                is_deductive: true,
                premise_group_ids: vec![],
                terms_applied: vec!["MED_T1".to_string()],
                discharged_terms: vec![],
                edge_terms_docs: vec![EdgeTermsDocEntry::Inline(sup_doc)],
                gate_status: EdgeGateStatus::Approved,
                gate_receipt_sha256: None,
                note: "Supplies MED_T1 to ENG-001.".to_string(),
                note_sha256: None,
            },
            EdgeTransitionV2 {
                schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
                edge_id,
                from_id: "MED-002".to_string(),
                to_id: "ENG-001".to_string(),
                kind: EdgeKind::Derives,
                is_deductive: true,
                premise_group_ids: vec![],
                terms_applied: vec!["MED_T1".to_string()],
                discharged_terms: vec![],
                edge_terms_docs: vec![EdgeTermsDocEntry::Inline(prop_doc)],
                gate_status: EdgeGateStatus::Approved,
                gate_receipt_sha256: None,
                note: "Verified bridge into IEEE control model.".to_string(),
                note_sha256: None,
            },
        ],
        terms_docs: vec![],
        created_at_utc: None,
    };
    let rp = verify_proposal(&mem2, &valid_prop, &opts2);
    assert_eq!(rp.status, GateStatus::Pass, "checks: {:?}", rp.checks);

    // Wrong snapshot_revision fails closed
    valid_prop.snapshot_revision = 99;
    let rp_bad = verify_proposal(&mem2, &valid_prop, &opts2);
    assert_eq!(rp_bad.status, GateStatus::Blocked);
}

#[test]
fn rust_check_without_receipt_path_and_without_omega_test_fails_strict() {
    let (mut mem, opts) = base_memory_fixture();
    let plain_rs = "// plain rust file without OMEGA_TEST marker\n#[test] fn ok() {}\n";
    mem.insert_repo_text("code/rust/src/checks/checks_g03/tests/plain.rs", plain_rs);

    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();
    n2.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(),
        crate_name: "checks_g03".to_string(),
        target: "test:plain".to_string(),
        test_name: None,
        file: Some("code/rust/src/checks/checks_g03/tests/plain.rs".to_string()),
        receipt_path: None,
        bound_sha256: None,
        correspondence_status: None,
    });
    put_node(&mut mem, &n2);

    let r = verify_store(&mem, &opts);
    assert_eq!(r.status, GateStatus::Blocked);
    assert!(check_failed(&r, GateCheckId::RustReceiptValid));

    // Also fail closed when both file and receipt_path are None
    n2.artifacts.pop();
    n2.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(),
        crate_name: "checks_g03".to_string(),
        target: "test:plain".to_string(),
        test_name: None,
        file: None,
        receipt_path: None,
        bound_sha256: None,
        correspondence_status: None,
    });
    put_node(&mut mem, &n2);
    let r_no_file = verify_store(&mem, &opts);
    assert_eq!(r_no_file.status, GateStatus::Blocked);
    assert!(check_failed(&r_no_file, GateCheckId::RustReceiptValid));
}

#[test]
fn rust_check_with_unrelated_receipt_omitting_locator_file_fails_strict() {
    let (mut mem, opts) = base_memory_fixture();
    let target_rs = "// target file\n";
    let other_rs = "// unrelated test file\n";
    let other_sha = sha256_hex(other_rs.as_bytes());
    mem.insert_repo_text("code/rust/src/checks/checks_g03/tests/target_mod.rs", target_rs);
    mem.insert_repo_text("code/rust/src/checks/checks_g03/tests/other_mod.rs", other_rs);

    let unrelated_v2 = serde_json::json!({
        "schema": "omega_codex.gated_execution_receipt/2",
        "check": "code/rust/src/checks/checks_g03/tests/other_mod.rs",
        "command": ["cargo", "test", "--offline", "-p", "checks_g03", "--test", "other_mod"],
        "exit_code": 0,
        "result": "PASS",
        "tests_run": 1,
        "failures": 0,
        "errors": 0,
        "skipped": 0,
        "bound_sha256": {
            "code/rust/src/checks/checks_g03/tests/other_mod.rs": other_sha
        }
    });
    mem.insert_repo_text(
        "dag/derivations/unrelated_v2.json",
        serde_json::to_string(&unrelated_v2).unwrap(),
    );

    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();
    n2.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(),
        crate_name: "checks_g03".to_string(),
        target: "test:target_mod".to_string(),
        test_name: None,
        file: Some("code/rust/src/checks/checks_g03/tests/target_mod.rs".to_string()),
        receipt_path: Some("dag/derivations/unrelated_v2.json".to_string()),
        bound_sha256: None,
        correspondence_status: None,
    });
    put_node(&mut mem, &n2);
    let r = verify_store(&mem, &opts);
    assert_eq!(r.status, GateStatus::Blocked);
    assert!(check_failed(&r, GateCheckId::RustReceiptValid));

    // When file is None, receipt check/command must still match crate & target
    n2.artifacts.pop();
    n2.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(),
        crate_name: "checks_g03".to_string(),
        target: "test:target_mod".to_string(),
        test_name: None,
        file: None,
        receipt_path: Some("dag/derivations/unrelated_v2.json".to_string()),
        bound_sha256: None,
        correspondence_status: None,
    });
    put_node(&mut mem, &n2);
    let r_mismatch = verify_store(&mem, &opts);
    assert_eq!(r_mismatch.status, GateStatus::Blocked);
    assert!(check_failed(&r_mismatch, GateCheckId::RustReceiptValid));

    // When file is None and receipt matches crate & target, it passes
    n2.artifacts.pop();
    n2.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(),
        crate_name: "checks_g03".to_string(),
        target: "test:other_mod".to_string(),
        test_name: None,
        file: None,
        receipt_path: Some("dag/derivations/unrelated_v2.json".to_string()),
        bound_sha256: None,
        correspondence_status: None,
    });
    put_node(&mut mem, &n2);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);
}

#[test]
fn custom_subject_code_pattern_enforced_and_invalid_regex_fails_closed() {
    let (mut mem, opts) = base_memory_fixture();

    let systems = vec![
        SubjectSystemDef {
            system: "MeSH".to_string(),
            domain: "Medicine".to_string(),
            label: "MeSH".to_string(),
            url: "https://meshb.nlm.nih.gov/".to_string(),
            code_pattern: "^D[0-9]{6}$".to_string(),
            cross_domain_default_edge: EdgeKind::MotivatesBridge,
            verifier_adapter: None,
        },
        SubjectSystemDef {
            system: "LEGAL".to_string(),
            domain: "Law".to_string(),
            label: "Legal Registry".to_string(),
            url: "https://example.org/legal".to_string(),
            code_pattern: "^LEGAL-[0-9]{4}$".to_string(),
            cross_domain_default_edge: EdgeKind::MotivatesBridge,
            verifier_adapter: None,
        },
    ];
    mem.insert_repo_text(
        "dag/taxonomy/subject_systems.json",
        serde_json::to_string(&systems).unwrap(),
    );
    // Exercise vocabulary_extensions via MemoryStoreReader::list_repo_json_files
    let ext_vocab = vec![VocabularyEntry {
        key: "legal-contract".to_string(),
        system: "LEGAL".to_string(),
        code: "LEGAL-0101".to_string(),
        label: "Contract Law".to_string(),
        url: "https://example.org/legal/0101".to_string(),
        title_pattern: "contract".to_string(),
    }];
    mem.insert_repo_text(
        "dag/taxonomy/vocabulary_extensions/legal.json",
        serde_json::to_string(&ext_vocab).unwrap(),
    );
    let mut manifest: ManifestV2 = serde_json::from_slice(&mem.v2_files["manifest.json"]).unwrap();
    manifest.vocabulary_extensions_dir = Some("dag/taxonomy/vocabulary_extensions".to_string());
    mem.insert_v2_text("manifest.json", serde_json::to_string(&manifest).unwrap());

    let n1_rel = format!("nodes/{}/{}.json", shard_prefix("MED-001"), fs_stem("MED-001"));
    let mut n1: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n1_rel]).unwrap();
    n1.subjects = vec![SubjectRef {
        system: "LEGAL".to_string(),
        code: "LEGAL-0101".to_string(),
        key: Some("legal-contract".to_string()),
        label: Some("Contract Law".to_string()),
        role: Some(SubjectRole::Primary),
        statement_sha256: None,
        review_slug: None,
    }];
    put_node(&mut mem, &n1);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    // Reject code violating custom code_pattern
    n1.subjects = vec![SubjectRef {
        system: "LEGAL".to_string(),
        code: "BAD_FORMAT_99".to_string(),
        key: None,
        label: None,
        role: Some(SubjectRole::Primary),
        statement_sha256: None,
        review_slug: None,
    }];
    put_node(&mut mem, &n1);
    let r_bad = verify_store(&mem, &opts);
    assert_eq!(r_bad.status, GateStatus::Blocked);
    assert!(check_failed(&r_bad, GateCheckId::TaxonomyReviewCurrent));

    // Invalid regex in SubjectSystemDef fails SCHEMA_VALID
    let bad_systems = vec![SubjectSystemDef {
        system: "LEGAL".to_string(),
        domain: "Law".to_string(),
        label: "Legal Registry".to_string(),
        url: "https://example.org/legal".to_string(),
        code_pattern: "[unclosed".to_string(),
        cross_domain_default_edge: EdgeKind::MotivatesBridge,
        verifier_adapter: None,
    }];
    mem.insert_repo_text(
        "dag/taxonomy/subject_systems.json",
        serde_json::to_string(&bad_systems).unwrap(),
    );
    let r_regex = verify_store(&mem, &opts);
    assert_eq!(r_regex.status, GateStatus::Blocked);
    assert!(check_failed(&r_regex, GateCheckId::SchemaValid));
}

#[test]
fn domain_id_owed_approved_canonical_edge_id_and_terms_catalog_bijection_fail_closed() {
    // 1. Lowercase/malformed NodeId fails SCHEMA_VALID
    let (mut mem, opts) = base_memory_fixture();
    let bad_id_node = make_node(
        "med_001",
        "MED-BAD-ID",
        Bucket::Derived,
        vec!["MED_T1"],
        vec![],
        vec![],
        vec![],
        NodeGateStatus::Approved,
    );
    put_node(&mut mem, &bad_id_node);
    assert!(check_failed(&verify_store(&mem, &opts), GateCheckId::SchemaValid));

    // 2. OWED node claiming APPROVED fails SCHEMA_VALID
    let (mut mem2, opts2) = base_memory_fixture();
    let n1_rel = format!("nodes/{}/{}.json", shard_prefix("MED-001"), fs_stem("MED-001"));
    let mut n1: DagNodeV2 = serde_json::from_slice(&mem2.v2_files[&n1_rel]).unwrap();
    n1.gate_status = NodeGateStatus::Approved;
    put_node(&mut mem2, &n1);
    assert!(check_failed(&verify_store(&mem2, &opts2), GateCheckId::SchemaValid));

    // 3. Non-canonical edge_id fails SCHEMA_VALID
    let (mut mem3, opts3) = base_memory_fixture();
    let bad_eid = "EDGE::CUSTOM::derives::MED-002".to_string();
    let edge_rel = format!(
        "edges/{}/{}.json",
        shard_prefix("EDGE::MED-001::supplies_terms::MED-002"),
        fs_stem("EDGE::MED-001::supplies_terms::MED-002")
    );
    let mut edge: EdgeTransitionV2 = serde_json::from_slice(&mem3.v2_files[&edge_rel]).unwrap();
    edge.edge_id = bad_eid;
    put_edge(&mut mem3, &edge);
    assert!(check_failed(&verify_store(&mem3, &opts3), GateCheckId::SchemaValid));

    // 4. terms_catalog <-> defines_terms mismatch fails TERMS_SUPPLIED
    let (mut mem4, opts4) = base_memory_fixture();
    let mut cat = BTreeMap::<String, String>::new();
    cat.insert("MED_T1".to_string(), "MED-001".to_string());
    cat.insert("ORPHAN_T".to_string(), "MED-001".to_string());
    mem4.insert_v2_text("indexes/terms_catalog.json", serde_json::to_string(&cat).unwrap());
    assert!(check_failed(&verify_store(&mem4, &opts4), GateCheckId::TermsSupplied));

    // 5. local_disk missing content_sha256 fails Strict but only warns in MigratedBaseline for non-APPROVED
    let (mut mem5, opts5) = base_memory_fixture();
    let doc_no_hash = make_doc(
        "DOC-MED-1",
        DocApprovalStatus::Approved,
        Some("reviewer-1"),
        vec![ArtifactLocator::LocalDisk {
            role: "witness".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: None,
            line_end: None,
            content_sha256: None,
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    put_doc(&mut mem5, &doc_no_hash);
    assert!(check_failed(&verify_store(&mem5, &opts5), GateCheckId::LocatorHashValid));

    // In MigratedBaseline on a LEGACY_UNATTESTED edge/doc, missing content_sha256 warns instead of failing
    let doc_legacy_no_hash = make_doc(
        "DOC-MED-1",
        DocApprovalStatus::LegacyUnattested,
        None,
        vec![ArtifactLocator::LocalDisk {
            role: "witness".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: None,
            line_end: None,
            content_sha256: None,
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    put_doc(&mut mem5, &doc_legacy_no_hash);
    let edge_rel5 = format!(
        "edges/{}/{}.json",
        shard_prefix("EDGE::MED-001::supplies_terms::MED-002"),
        fs_stem("EDGE::MED-001::supplies_terms::MED-002")
    );
    let mut edge5: EdgeTransitionV2 = serde_json::from_slice(&mem5.v2_files[&edge_rel5]).unwrap();
    edge5.gate_status = EdgeGateStatus::LegacyUnattested;
    put_edge(&mut mem5, &edge5);
    let mut base_opts5 = opts5.clone();
    base_opts5.mode = VerifyMode::MigratedBaseline;
    let r_base5 = verify_store(&mem5, &base_opts5);
    assert_eq!(r_base5.status, GateStatus::Pass, "checks: {:?}", r_base5.checks);
    assert!(r_base5
        .checks
        .iter()
        .find(|c| c.id == GateCheckId::LocatorHashValid)
        .is_some_and(|c| !c.warnings.is_empty()));
}

#[test]
fn git_blob_and_object_storage_cas_locator_verification() {
    let (mut mem, opts) = base_memory_fixture();
    let blob_bytes = b"cas payload bytes";
    let blob_sha = sha256_hex(blob_bytes);
    mem.insert_v2_text(format!("cas/{blob_sha}"), "cas payload bytes");
    mem.git_objects = Some(["a".repeat(40)].into_iter().collect());

    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();
    n2.artifacts.push(ArtifactLocator::ObjectStorage {
        role: "cas".to_string(),
        provider: "vercel_blob".to_string(),
        bucket: "omega-cas".to_string(),
        storage_key: "ab/payload.txt".to_string(),
        content_sha256: blob_sha.clone(),
        byte_size: Some(blob_bytes.len() as u64),
        correspondence_status: None,
    });
    n2.artifacts.push(ArtifactLocator::GitBlob {
        role: "pin".to_string(),
        repo: "omega_codex".to_string(),
        commit_sha: "a".repeat(40),
        path: "lean4/MedStep.lean".to_string(),
        git_blob_sha: Some("b".repeat(40)), // missing in git_objects
        line_start: None,
        line_end: None,
        symbol: None,
        correspondence_status: None,
    });
    put_node(&mut mem, &n2);
    let r_missing_blob = verify_store(&mem, &opts);
    assert!(check_failed(&r_missing_blob, GateCheckId::LocatorHashValid));

    mem.git_objects = Some(["a".repeat(40), "b".repeat(40)].into_iter().collect());
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    // Corrupt CAS blob -> must fail LOCATOR_HASH_VALID
    mem.insert_v2_text(format!("cas/{blob_sha}"), "tampered bytes");
    let r_bad_cas = verify_store(&mem, &opts);
    assert!(check_failed(&r_bad_cas, GateCheckId::LocatorHashValid));
}

#[test]
fn unparseable_proposal_with_json_emits_quarantined_gate_receipt() {
    let bin = env!("CARGO_BIN_EXE_dag_v2_gate");
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let tmp_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("dag_v2_bad_prop_{unique}"));
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let bad_prop = tmp_dir.join("malformed_prop.json");
    std::fs::write(&bad_prop, b"{not valid json").unwrap();

    let out = std::process::Command::new(bin)
        .args([
            "verify",
            "--root",
            "dag/v2",
            "--proposal",
            bad_prop.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert_eq!(out.status.code(), Some(1));
    let receipt: checks_g03::dag_v2::GateReceipt =
        serde_json::from_slice(&out.stdout).expect("must emit valid GateReceipt JSON");
    assert_eq!(receipt.status, GateStatus::Quarantined);
    assert_eq!(receipt.target_kind, TargetKind::Proposal);
    assert!(check_failed(&receipt, GateCheckId::SchemaValid));
}

#[test]
fn g1_claim_evidence_correspondence_negative_and_positive_controls() {
    let (mut mem, opts) = base_memory_fixture();
    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let orig_n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();

    // 1. claim_alignment.status = MISMATCH fails Strict even with valid Lean receipt & matching SHA-256
    let mut n2_mis = orig_n2.clone();
    n2_mis.claim_alignment = Some(ClaimAlignment {
        status: "MISMATCH".to_string(),
        reviewed: Some("2026-11-26".to_string()),
        note: Some("DER-49 class: broad statement vs narrow finite cases.".to_string()),
        reviewed_statement_sha256: Some(orig_n2.statement_sha256.clone()),
    });
    put_node(&mut mem, &n2_mis);
    let r_mis = verify_store(&mem, &opts);
    assert_eq!(r_mis.status, GateStatus::Blocked);
    assert!(check_failed(&r_mis, GateCheckId::TaxonomyReviewCurrent));
    assert_eq!(r_mis.summary.get("claim_alignment_mismatches"), Some(&1));

    // 2. MigratedBaseline on LEGACY_UNATTESTED node with MISMATCH passes with warning & summary count
    let mut n2_leg_mis = n2_mis.clone();
    n2_leg_mis.gate_status = NodeGateStatus::LegacyUnattested;
    put_node(&mut mem, &n2_leg_mis);
    let mut base_opts = opts.clone();
    base_opts.mode = VerifyMode::MigratedBaseline;
    let r_leg = verify_store(&mem, &base_opts);
    assert_eq!(r_leg.status, GateStatus::Pass, "checks: {:?}", r_leg.checks);
    assert_eq!(r_leg.summary.get("claim_alignment_mismatches"), Some(&1));
    assert!(r_leg
        .checks
        .iter()
        .find(|c| c.id == GateCheckId::TaxonomyReviewCurrent)
        .is_some_and(|c| !c.warnings.is_empty()));

    // 3. Stale OR explicitly blank claim_alignment.reviewed_statement_sha256 fails closed
    let mut n2_stale = orig_n2.clone();
    n2_stale.claim_alignment = Some(ClaimAlignment {
        status: "MATCHED".to_string(),
        reviewed: Some("2026-11-26".to_string()),
        note: Some("Reviewed earlier statement.".to_string()),
        reviewed_statement_sha256: Some("0".repeat(64)),
    });
    put_node(&mut mem, &n2_stale);
    let r_stale = verify_store(&mem, &opts);
    assert_eq!(r_stale.status, GateStatus::Blocked);
    assert!(check_failed(&r_stale, GateCheckId::TaxonomyReviewCurrent));

    let mut n2_blank_sha = orig_n2.clone();
    n2_blank_sha.claim_alignment = Some(ClaimAlignment {
        status: "MATCHED".to_string(),
        reviewed: Some("2026-11-26".to_string()),
        note: Some("Blank reviewed sha must not bypass stale check.".to_string()),
        reviewed_statement_sha256: Some("   ".to_string()),
    });
    put_node(&mut mem, &n2_blank_sha);
    let r_blank = verify_store(&mem, &opts);
    assert_eq!(r_blank.status, GateStatus::Blocked);
    assert!(check_failed(&r_blank, GateCheckId::TaxonomyReviewCurrent));

    // 4. Unresolved discrepancy_record without MATCHED claim_alignment fails Strict, warns in MigratedBaseline legacy
    let mut n2_disc = orig_n2.clone();
    n2_disc.discrepancy_record = Some(DiscrepancyRecord {
        recorded: "2026-11-26".to_string(),
        previous_statement: "Broad statement.".to_string(),
        finding: "Formalization checks narrower finite cases.".to_string(),
    });
    put_node(&mut mem, &n2_disc);
    let r_disc = verify_store(&mem, &opts);
    assert_eq!(r_disc.status, GateStatus::Blocked);
    assert!(check_failed(&r_disc, GateCheckId::TaxonomyReviewCurrent));
    assert_eq!(r_disc.summary.get("unresolved_discrepancy_records"), Some(&1));

    n2_disc.gate_status = NodeGateStatus::LegacyUnattested;
    put_node(&mut mem, &n2_disc);
    let r_disc_base = verify_store(&mem, &base_opts);
    assert_eq!(r_disc_base.status, GateStatus::Pass, "checks: {:?}", r_disc_base.checks);
    assert_eq!(r_disc_base.summary.get("unresolved_discrepancy_records"), Some(&1));

    // Resolving discrepancy_record with current MATCHED claim_alignment passes Strict
    let mut n2_resolved = orig_n2.clone();
    n2_resolved.discrepancy_record = n2_disc.discrepancy_record.clone();
    n2_resolved.claim_alignment = Some(ClaimAlignment {
        status: "MATCHED".to_string(),
        reviewed: Some("2026-11-26".to_string()),
        note: Some("Restated to match formal theorems.".to_string()),
        reviewed_statement_sha256: Some(orig_n2.statement_sha256.clone()),
    });
    put_node(&mut mem, &n2_resolved);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    // 5. Locator-level non-MATCHED correspondence_status fails LocatorHashValid in Strict
    let mut n2_loc_mis = orig_n2.clone();
    if let ArtifactLocator::LeanDecl {
        correspondence_status,
        ..
    } = &mut n2_loc_mis.artifacts[0]
    {
        *correspondence_status = Some("MISMATCH".to_string());
    }
    put_node(&mut mem, &n2_loc_mis);
    let r_loc = verify_store(&mem, &opts);
    assert_eq!(r_loc.status, GateStatus::Blocked);
    assert!(check_failed(&r_loc, GateCheckId::LocatorHashValid));

    // Setting locator correspondence_status = MATCHED passes Strict
    if let ArtifactLocator::LeanDecl {
        correspondence_status,
        ..
    } = &mut n2_loc_mis.artifacts[0]
    {
        *correspondence_status = Some("MATCHED".to_string());
    }
    put_node(&mut mem, &n2_loc_mis);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);

    // 6. require_explicit_correspondence refuses unreviewed DERIVED node with Lean artifact, accepts MATCHED
    put_node(&mut mem, &orig_n2);
    let mut explicit_opts = opts.clone();
    explicit_opts.require_explicit_correspondence = true;
    let r_unrev = verify_store(&mem, &explicit_opts);
    assert_eq!(r_unrev.status, GateStatus::Blocked);
    assert!(check_failed(&r_unrev, GateCheckId::TaxonomyReviewCurrent));

    put_node(&mut mem, &n2_resolved);
    assert_eq!(verify_store(&mem, &explicit_opts).status, GateStatus::Pass);
}

#[test]
fn g1_terms_supplied_per_route_premise_groups_discharged_terms_and_no_catalog_bypass() {
    let (mut mem, opts) = base_memory_fixture();
    let step_sha = sha256_hex(mem.repo_files["lean4/MedStep.lean"].as_slice());
    let mesh_sub = SubjectRef {
        system: "MeSH".to_string(),
        code: "D004813".to_string(),
        key: Some("clinical-epidemiology".to_string()),
        label: Some("Epidemiology".to_string()),
        role: Some(SubjectRole::Primary),
        statement_sha256: None,
        review_slug: None,
    };

    // Add second provider MED-ALT defining MED_T2, and catalog-only provider MED-CAT defining T_CAT_ONLY
    let mut cat: BTreeMap<String, String> =
        serde_json::from_slice(&mem.v2_files["indexes/terms_catalog.json"]).unwrap();
    cat.insert("MED_T2".to_string(), "MED-ALT".to_string());
    cat.insert("T_CAT_ONLY".to_string(), "MED-CAT".to_string());
    mem.insert_v2_text("indexes/terms_catalog.json", serde_json::to_string(&cat).unwrap());

    let n_cat = make_node(
        "MED-CAT",
        "MED-CAT-BASE",
        Bucket::Owed,
        vec!["T_CAT_ONLY"],
        vec!["T_CAT_ONLY"],
        vec![mesh_sub.clone()],
        vec![],
        NodeGateStatus::Owed,
    );
    put_node(&mut mem, &n_cat);

    // 1. Negative control: catalog membership does NOT supply T_CAT_ONLY to DERIVED node MED-002
    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let orig_n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();
    let mut n2_bypass = orig_n2.clone();
    n2_bypass.holds_on = vec!["MED_T1".to_string(), "T_CAT_ONLY".to_string()];
    put_node(&mut mem, &n2_bypass);
    let r_bypass = verify_store(&mem, &opts);
    assert_eq!(r_bypass.status, GateStatus::Blocked);
    assert!(check_failed(&r_bypass, GateCheckId::TermsSupplied));

    // 2. Cross-group term-borrowing negative control:
    //    GRP-1 supplies only MED_T1; GRP-2 supplies only MED_T2; MED-002 demanding BOTH must FAIL!
    let alt_eid = "EDGE::MED-ALT::supplies_terms::MED-002".to_string();
    let mut n_alt = make_node(
        "MED-ALT",
        "MED-ALT-BASE",
        Bucket::Owed,
        vec!["MED_T2"],
        vec!["MED_T2"],
        vec![mesh_sub.clone()],
        vec![],
        NodeGateStatus::Owed,
    );
    n_alt.outgoing_edge_ids.push(alt_eid.clone());
    put_node(&mut mem, &n_alt);

    let mut alt_doc = make_doc(
        "DOC-MED-ALT",
        DocApprovalStatus::Approved,
        Some("reviewer-1"),
        vec![ArtifactLocator::LocalDisk {
            role: "witness".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: Some(1),
            line_end: Some(2),
            content_sha256: Some(step_sha.clone()),
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    alt_doc.terms_applied = vec!["MED_T2".to_string()];
    alt_doc.doc_sha256 = compute_doc_sha256(&alt_doc).unwrap();
    put_doc(&mut mem, &alt_doc);

    let alt_edge = EdgeTransitionV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        edge_id: alt_eid.clone(),
        from_id: "MED-ALT".to_string(),
        to_id: "MED-002".to_string(),
        kind: EdgeKind::SuppliesTerms,
        is_deductive: true,
        premise_group_ids: vec!["GRP-2".to_string()],
        terms_applied: vec!["MED_T2".to_string()],
        discharged_terms: vec![],
        edge_terms_docs: vec![EdgeTermsDocEntry::Ref("DOC-MED-ALT".to_string())],
        gate_status: EdgeGateStatus::Approved,
        gate_receipt_sha256: None,
        note: "Alternative route GRP-2 supplies MED_T2.".to_string(),
        note_sha256: None,
    };
    put_edge(&mut mem, &alt_edge);

    let mut n2_cross = orig_n2.clone();
    n2_cross.incoming_edge_ids.push(alt_eid.clone());
    n2_cross.holds_on = vec!["MED_T1".to_string(), "MED_T2".to_string()];
    put_node(&mut mem, &n2_cross);
    let r_cross = verify_store(&mem, &opts);
    assert_eq!(r_cross.status, GateStatus::Blocked);
    assert!(check_failed(&r_cross, GateCheckId::TermsSupplied));

    // 3. Valid alternative route: MED-002 requiring only MED_T1 passes via GRP-1 (GRP-2 stays isolated)
    let mut n2_alt_ok = orig_n2.clone();
    n2_alt_ok.incoming_edge_ids.push(alt_eid.clone());
    n2_alt_ok.holds_on = vec!["MED_T1".to_string()];
    put_node(&mut mem, &n2_alt_ok);
    let r_alt_ok = verify_store(&mem, &opts);
    assert_eq!(r_alt_ok.status, GateStatus::Pass, "checks: {:?}", r_alt_ok.checks);

    // 4. Discharged temporary hypothesis positive & downstream-leak negative control
    let (mut mem_d, opts_d) = base_memory_fixture();
    let step_sha_d = sha256_hex(mem_d.repo_files["lean4/MedStep.lean"].as_slice());
    let mut cat_d: BTreeMap<String, String> =
        serde_json::from_slice(&mem_d.v2_files["indexes/terms_catalog.json"]).unwrap();
    cat_d.insert("T_TEMP".to_string(), "MED-TEMP".to_string());
    mem_d.insert_v2_text(
        "indexes/terms_catalog.json",
        serde_json::to_string(&cat_d).unwrap(),
    );

    let e_temp = "EDGE::MED-TEMP::supplies_terms::MED-002".to_string();
    let e_disch = "EDGE::MED-002::derives::MED-FINAL".to_string();
    let e_leak = "EDGE::MED-FINAL::derives::MED-LEAK".to_string();

    let mut n_temp = make_node(
        "MED-TEMP",
        "MED-TEMP-HYP",
        Bucket::Owed,
        vec!["T_TEMP"],
        vec!["T_TEMP"],
        vec![mesh_sub.clone()],
        vec![],
        NodeGateStatus::Owed,
    );
    n_temp.outgoing_edge_ids.push(e_temp.clone());
    put_node(&mut mem_d, &n_temp);

    let mut n2_d: DagNodeV2 = serde_json::from_slice(&mem_d.v2_files[&n2_rel]).unwrap();
    n2_d.holds_on = vec!["MED_T1".to_string(), "T_TEMP".to_string()];
    n2_d.incoming_edge_ids.push(e_temp.clone());
    n2_d.outgoing_edge_ids.push(e_disch.clone());
    put_node(&mut mem_d, &n2_d);

    let mut n_final = make_node(
        "MED-FINAL",
        "MED-FINAL-THM",
        Bucket::Derived,
        vec!["MED_T1"],
        vec![],
        vec![mesh_sub.clone()],
        vec![ArtifactLocator::LeanDecl {
            role: "primary_lean_proof".to_string(),
            module: "MedStep".to_string(),
            file: "lean4/MedStep.lean".to_string(),
            theorems: vec!["med_step".to_string()],
            receipt_path: Some("dag/derivations/med_step_rec.json".to_string()),
            allowed_axioms: Some(vec!["propext".to_string()]),
            source_sha256: Some(step_sha_d.clone()),
            correspondence_status: None,
        }],
        NodeGateStatus::Approved,
    );
    n_final.incoming_edge_ids.push(e_disch.clone());
    put_node(&mut mem_d, &n_final);

    let mut temp_doc = make_doc(
        "DOC-TEMP",
        DocApprovalStatus::Approved,
        Some("reviewer-1"),
        vec![ArtifactLocator::LocalDisk {
            role: "witness".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: Some(1),
            line_end: Some(2),
            content_sha256: Some(step_sha_d.clone()),
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    temp_doc.terms_applied = vec!["T_TEMP".to_string()];
    temp_doc.doc_sha256 = compute_doc_sha256(&temp_doc).unwrap();
    put_doc(&mut mem_d, &temp_doc);

    let disch_doc = make_doc(
        "DOC-DISCH",
        DocApprovalStatus::Approved,
        Some("reviewer-1"),
        vec![ArtifactLocator::LocalDisk {
            role: "witness".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: Some(1),
            line_end: Some(2),
            content_sha256: Some(step_sha_d.clone()),
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    put_doc(&mut mem_d, &disch_doc);

    put_edge(
        &mut mem_d,
        &EdgeTransitionV2 {
            schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
            edge_id: e_temp,
            from_id: "MED-TEMP".to_string(),
            to_id: "MED-002".to_string(),
            kind: EdgeKind::SuppliesTerms,
            is_deductive: true,
            premise_group_ids: vec!["GRP-1".to_string()],
            terms_applied: vec!["T_TEMP".to_string()],
            discharged_terms: vec![],
            edge_terms_docs: vec![EdgeTermsDocEntry::Ref("DOC-TEMP".to_string())],
            gate_status: EdgeGateStatus::Approved,
            gate_receipt_sha256: None,
            note: "Temporary hypothesis T_TEMP.".to_string(),
            note_sha256: None,
        },
    );
    put_edge(
        &mut mem_d,
        &EdgeTransitionV2 {
            schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
            edge_id: e_disch,
            from_id: "MED-002".to_string(),
            to_id: "MED-FINAL".to_string(),
            kind: EdgeKind::Derives,
            is_deductive: true,
            premise_group_ids: vec![],
            terms_applied: vec!["MED_T1".to_string()],
            discharged_terms: vec!["T_TEMP".to_string()],
            edge_terms_docs: vec![EdgeTermsDocEntry::Ref("DOC-DISCH".to_string())],
            gate_status: EdgeGateStatus::Approved,
            gate_receipt_sha256: None,
            note: "Discharges local hypothesis T_TEMP.".to_string(),
            note_sha256: None,
        },
    );

    // Discharged T_TEMP cleanly produces MED-FINAL holding only on MED_T1 -> PASS
    let r_disch = verify_store(&mem_d, &opts_d);
    assert_eq!(r_disch.status, GateStatus::Pass, "checks: {:?}", r_disch.checks);

    // Downstream MED-LEAK attempting to use discharged T_TEMP through MED-FINAL -> MUST FAIL
    n_final.outgoing_edge_ids.push(e_leak.clone());
    put_node(&mut mem_d, &n_final);
    let mut n_leak = make_node(
        "MED-LEAK",
        "MED-LEAK-THM",
        Bucket::Derived,
        vec!["MED_T1", "T_TEMP"],
        vec![],
        vec![mesh_sub],
        vec![ArtifactLocator::LeanDecl {
            role: "primary_lean_proof".to_string(),
            module: "MedStep".to_string(),
            file: "lean4/MedStep.lean".to_string(),
            theorems: vec!["med_step".to_string()],
            receipt_path: Some("dag/derivations/med_step_rec.json".to_string()),
            allowed_axioms: Some(vec!["propext".to_string()]),
            source_sha256: Some(step_sha_d),
            correspondence_status: None,
        }],
        NodeGateStatus::Approved,
    );
    n_leak.incoming_edge_ids.push(e_leak.clone());
    put_node(&mut mem_d, &n_leak);
    put_edge(
        &mut mem_d,
        &EdgeTransitionV2 {
            schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
            edge_id: e_leak,
            from_id: "MED-FINAL".to_string(),
            to_id: "MED-LEAK".to_string(),
            kind: EdgeKind::Derives,
            is_deductive: true,
            premise_group_ids: vec![],
            terms_applied: vec!["MED_T1".to_string()],
            discharged_terms: vec![],
            edge_terms_docs: vec![EdgeTermsDocEntry::Ref("DOC-DISCH".to_string())],
            gate_status: EdgeGateStatus::Approved,
            gate_receipt_sha256: None,
            note: "Attempts to use discharged T_TEMP downstream.".to_string(),
            note_sha256: None,
        },
    );
    let r_leak = verify_store(&mem_d, &opts_d);
    assert_eq!(r_leak.status, GateStatus::Blocked);
    assert!(check_failed(&r_leak, GateCheckId::TermsSupplied));
}

#[test]
fn g1_verify_proposal_enforces_correspondence_discharged_terms_and_premise_groups() {
    let (mem, opts) = base_memory_fixture();
    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let orig_n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();
    let step_sha = sha256_hex(mem.repo_files["lean4/MedStep.lean"].as_slice());

    // 1. Proposal with claim_alignment.status = MISMATCH fails closed even if opts.mode is MigratedBaseline
    let mut base_opts = opts.clone();
    base_opts.mode = VerifyMode::MigratedBaseline;
    let mut n2_mis = orig_n2.clone();
    n2_mis.claim_alignment = Some(ClaimAlignment {
        status: "MISMATCH".to_string(),
        reviewed: Some("2026-11-27".to_string()),
        note: Some("Proposal mismatch control.".to_string()),
        reviewed_statement_sha256: Some(orig_n2.statement_sha256.clone()),
    });
    let prop_mis = ProposalV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        proposal_id: "PROP-G1-MISMATCH".to_string(),
        snapshot_revision: 1,
        actor_ref: Some("reviewer-1".to_string()),
        target_kind: TargetKind::Proposal,
        gate_status: "QUARANTINED_UNVERIFIED".to_string(),
        nodes: vec![n2_mis],
        edges: vec![],
        terms_docs: vec![],
        created_at_utc: None,
    };
    let r_mis = verify_proposal(&mem, &prop_mis, &base_opts);
    assert_eq!(r_mis.status, GateStatus::Blocked);
    assert!(check_failed(&r_mis, GateCheckId::TaxonomyReviewCurrent));

    // 2. Proposal with blank reviewed_statement_sha256 fails closed
    let mut n2_blank = orig_n2.clone();
    n2_blank.claim_alignment = Some(ClaimAlignment {
        status: "MATCHED".to_string(),
        reviewed: Some("2026-11-27".to_string()),
        note: Some("Blank sha.".to_string()),
        reviewed_statement_sha256: Some("".to_string()),
    });
    let prop_blank = ProposalV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        proposal_id: "PROP-G1-BLANK-SHA".to_string(),
        snapshot_revision: 1,
        actor_ref: Some("reviewer-1".to_string()),
        target_kind: TargetKind::Proposal,
        gate_status: "QUARANTINED_UNVERIFIED".to_string(),
        nodes: vec![n2_blank],
        edges: vec![],
        terms_docs: vec![],
        created_at_utc: None,
    };
    let r_blank = verify_proposal(&mem, &prop_blank, &base_opts);
    assert_eq!(r_blank.status, GateStatus::Blocked);
    assert!(check_failed(&r_blank, GateCheckId::TaxonomyReviewCurrent));

    // 3. Proposal edge discharging MED_T1 into MED-003 (which still holds on MED_T1) -> BLOCKED (TERMS_SUPPLIED)
    let e_disch_bad = "EDGE::MED-002::derives::MED-003".to_string();
    let mut n2_out = orig_n2.clone();
    n2_out.outgoing_edge_ids.push(e_disch_bad.clone());
    let mut n3 = orig_n2.clone();
    n3.id = "MED-003".to_string();
    n3.code = "MED-003-CODE".to_string();
    n3.incoming_edge_ids = vec![e_disch_bad.clone()];
    n3.outgoing_edge_ids = vec![];
    n3.holds_on = vec!["MED_T1".to_string()];

    let disch_doc = make_doc(
        "DOC-PROP-DISCH",
        DocApprovalStatus::Approved,
        Some("reviewer-1"),
        vec![ArtifactLocator::LocalDisk {
            role: "witness".to_string(),
            path: "lean4/MedStep.lean".to_string(),
            line_start: Some(1),
            line_end: Some(2),
            content_sha256: Some(step_sha),
            symbol: None,
            note: None,
            correspondence_status: None,
        }],
    );
    let edge_disch = EdgeTransitionV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        edge_id: e_disch_bad,
        from_id: "MED-002".to_string(),
        to_id: "MED-003".to_string(),
        kind: EdgeKind::Derives,
        is_deductive: true,
        premise_group_ids: vec!["GRP-A".to_string()],
        terms_applied: vec!["MED_T1".to_string()],
        discharged_terms: vec!["MED_T1".to_string()],
        edge_terms_docs: vec![EdgeTermsDocEntry::Ref("DOC-PROP-DISCH".to_string())],
        gate_status: EdgeGateStatus::Approved,
        gate_receipt_sha256: None,
        note: "Discharges MED_T1 while MED-003 still claims MED_T1.".to_string(),
        note_sha256: None,
    };
    let prop_disch = ProposalV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        proposal_id: "PROP-G1-DISCH".to_string(),
        snapshot_revision: 1,
        actor_ref: Some("reviewer-1".to_string()),
        target_kind: TargetKind::Proposal,
        gate_status: "QUARANTINED_UNVERIFIED".to_string(),
        nodes: vec![n2_out, n3],
        edges: vec![edge_disch],
        terms_docs: vec![disch_doc],
        created_at_utc: None,
    };
    let r_disch = verify_proposal(&mem, &prop_disch, &opts);
    assert_eq!(r_disch.status, GateStatus::Blocked);
    assert!(check_failed(&r_disch, GateCheckId::TermsSupplied));
}

#[test]
fn p1_2_and_p2_6_matched_requires_sha256_and_7_joint_parents_pass() {
    let (mut mem, opts) = base_memory_fixture();
    let n2_rel = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let orig_n2: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n2_rel]).unwrap();

    // P1 #2: MATCHED claim_alignment with reviewed_statement_sha256 = None fails closed in both verify_store and verify_proposal
    let mut n2_none = orig_n2.clone();
    n2_none.claim_alignment = Some(ClaimAlignment {
        status: "MATCHED".to_string(),
        reviewed: Some("2026-11-27".to_string()),
        note: Some("Omitted sha256.".to_string()),
        reviewed_statement_sha256: None,
    });
    let mut mem_none = mem.clone();
    put_node(&mut mem_none, &n2_none);
    let r_none_store = verify_store(&mem_none, &opts);
    assert_eq!(r_none_store.status, GateStatus::Blocked);
    assert!(check_failed(&r_none_store, GateCheckId::TaxonomyReviewCurrent));

    let mut base_opts = opts.clone();
    base_opts.mode = VerifyMode::MigratedBaseline;
    let prop_none = ProposalV2 {
        schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
        proposal_id: "PROP-P1-2-NONE-SHA".to_string(),
        snapshot_revision: 1,
        actor_ref: Some("reviewer-1".to_string()),
        target_kind: TargetKind::Proposal,
        gate_status: "QUARANTINED_UNVERIFIED".to_string(),
        nodes: vec![n2_none],
        edges: vec![],
        terms_docs: vec![],
        created_at_utc: None,
    };
    let r_none_prop = verify_proposal(&mem, &prop_none, &base_opts);
    assert_eq!(r_none_prop.status, GateStatus::Blocked);
    assert!(check_failed(&r_none_prop, GateCheckId::TaxonomyReviewCurrent));

    // P2 #6: 7 joint parents with 2 routes each (2^7 = 128 > 64) passes verify_store
    let step_sha = sha256_hex(mem.repo_files["lean4/MedStep.lean"].as_slice());
    let mut terms_cat: BTreeMap<String, String> =
        serde_json::from_slice(&mem.v2_files["indexes/terms_catalog.json"]).unwrap();
    let n1_rel = format!("nodes/{}/{}.json", shard_prefix("MED-001"), fs_stem("MED-001"));
    let mut med1: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&n1_rel]).unwrap();

    let mk_edge_doc = |doc_id: &str, terms: Vec<String>| {
        let mut d = make_doc(
            doc_id,
            DocApprovalStatus::Approved,
            Some("reviewer-1"),
            vec![ArtifactLocator::LocalDisk {
                role: "witness".to_string(),
                path: "lean4/MedStep.lean".to_string(),
                line_start: Some(1),
                line_end: Some(2),
                content_sha256: Some(step_sha.clone()),
                symbol: None,
                note: None,
                correspondence_status: None,
            }],
        );
        d.terms_applied = terms;
        d.doc_sha256 = compute_doc_sha256(&d).unwrap();
        d
    };

    let mut join_in = Vec::new();
    for k in 0..7 {
        let a_id = format!("J7-A-{k}");
        let b_id = format!("J7-B-{k}");
        let p_id = format!("J7-P-{k}");
        let alt_t = format!("J7_ALT_{k}");
        let req_t = format!("J7_REQ_{k}");
        terms_cat.insert(alt_t.clone(), a_id.clone());
        terms_cat.insert(req_t.clone(), b_id.clone());

        let ea = format!("EDGE::{a_id}::derives::{p_id}");
        let eb = format!("EDGE::{b_id}::derives::{p_id}");
        let es = format!("EDGE::MED-001::supplies_terms::{p_id}");
        let et = format!("EDGE::{p_id}::derives::J7-JOIN");
        med1.outgoing_edge_ids.push(es.clone());

        for (nid, term, eid) in [(&a_id, alt_t.clone(), &ea), (&b_id, req_t.clone(), &eb)] {
            let mut n = orig_n2.clone();
            n.id = nid.clone();
            n.code = nid.clone();
            n.bucket = Bucket::Owed;
            n.gate_status = NodeGateStatus::Owed;
            n.status_detail = "SUPPLIED_HOST_TERMS".to_string();
            n.holds_on = vec![term.clone()];
            n.defines_terms = vec![term];
            n.incoming_edge_ids = vec![];
            n.outgoing_edge_ids = vec![eid.clone()];
            n.artifacts = vec![];
            n.claim_alignment = None;
            n.discrepancy_record = None;
            put_node(&mut mem, &n);
        }
        let mut pk = orig_n2.clone();
        pk.id = p_id.clone();
        pk.code = p_id.clone();
        pk.holds_on = vec!["MED_T1".to_string()];
        pk.defines_terms = vec![];
        pk.incoming_edge_ids = vec![ea.clone(), eb.clone(), es.clone()];
        pk.outgoing_edge_ids = vec![et.clone()];
        put_node(&mut mem, &pk);

        for (eid, frm, to, pg_list, ta, kind) in [
            (&ea, &a_id, &p_id, vec!["G_ALT".to_string()], vec![alt_t], EdgeKind::Derives),
            (&eb, &b_id, &p_id, vec!["G_REQ".to_string()], vec![req_t], EdgeKind::Derives),
            (&es, &"MED-001".to_string(), &p_id, vec![], vec!["MED_T1".to_string()], EdgeKind::SuppliesTerms),
            (&et, &p_id, &"J7-JOIN".to_string(), vec!["G_JOIN".to_string()], vec![], EdgeKind::Derives),
        ] {
            let doc_terms = if ta.is_empty() {
                vec!["MED_T1".to_string()]
            } else {
                ta.clone()
            };
            let edoc = mk_edge_doc(&format!("DOC-{eid}"), doc_terms);
            let edge = EdgeTransitionV2 {
                schema_version: DAG_V2_SCHEMA_VERSION.to_string(),
                edge_id: eid.clone(),
                from_id: frm.clone(),
                to_id: to.clone(),
                kind,
                is_deductive: true,
                premise_group_ids: pg_list,
                terms_applied: ta,
                discharged_terms: vec![],
                edge_terms_docs: vec![EdgeTermsDocEntry::Inline(edoc)],
                gate_status: EdgeGateStatus::Approved,
                gate_receipt_sha256: None,
                note: "Joint parent test edge.".to_string(),
                note_sha256: None,
            };
            put_edge(&mut mem, &edge);
        }
        join_in.push(et);
    }
    put_node(&mut mem, &med1);
    mem.insert_v2_text(
        "indexes/terms_catalog.json",
        serde_json::to_string(&terms_cat).unwrap(),
    );

    let mut join7 = orig_n2.clone();
    join7.id = "J7-JOIN".to_string();
    join7.code = "J7-JOIN".to_string();
    let mut join_holds = vec!["MED_T1".to_string()];
    join_holds.extend((0..7).map(|k| format!("J7_REQ_{k}")));
    join7.holds_on = join_holds;
    join7.defines_terms = vec![];
    join7.incoming_edge_ids = join_in;
    join7.outgoing_edge_ids = vec![];
    put_node(&mut mem, &join7);

    let r_7p = verify_store(&mem, &opts);
    assert_eq!(r_7p.status, GateStatus::Pass, "7-parent check failed: {:?}", r_7p.checks);
}

#[test]
fn rust_receipt_resolves_recorded_move_chains_and_rejects_changed_bytes() {
    let (mut mem, opts) = base_memory_fixture();
    let old = "code/rust/src/checks/checks_g03/tests/test_move.rs";
    let middle = "code/rust/src/reviewed/checks_g03/tests/test_move.rs";
    let current = "code/rust/checks/checks_g03/tests/test_move.rs";
    mem.insert_repo_text(
        "code/rust/physics_inventory/relocation_map.jsonl",
        serde_json::json!({"from": old, "to": middle}).to_string(),
    );
    mem.insert_repo_text(
        "code/rust/physics_inventory/flattening_map.jsonl",
        serde_json::json!({"source": middle, "target": current}).to_string(),
    );
    let code = "// unchanged witness\n";
    mem.insert_repo_text(current, code);
    let receipt = serde_json::json!({
        "schema": "omega_codex.gated_execution_receipt/2",
        "exit_code": 0, "result": "PASS", "tests_run": 1,
        "failures": 0, "errors": 0, "skipped": 0,
        "bound_sha256": {old: sha256_hex(code.as_bytes())}
    });
    let receipt_path = "dag/derivations/moved_rust_receipt.json";
    mem.insert_repo_text(receipt_path, receipt.to_string());
    let path = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut node: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&path]).unwrap();
    node.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(), crate_name: "checks_g03".to_string(),
        target: "test:test_move".to_string(), test_name: None,
        file: Some(current.to_string()), receipt_path: Some(receipt_path.to_string()),
        bound_sha256: None, correspondence_status: None,
    });
    put_node(&mut mem, &node);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);
    mem.insert_repo_text(current, "// changed witness\n");
    assert!(check_failed(&verify_store(&mem, &opts), GateCheckId::RustReceiptValid));
}

#[test]
fn receipt_relocation_maps_reject_cycles_and_unsafe_destinations() {
    for target in ["../outside.rs", "code/rust/src/cycle.rs"] {
        let (mut mem, opts) = base_memory_fixture();
        let source = "code/rust/src/cycle.rs";
        let destination = if target == source { "code/rust/middle.rs" } else { target };
        let mut rows = serde_json::json!({"source": source, "target": destination}).to_string();
        if target == source {
            rows.push('\n');
            rows.push_str(&serde_json::json!({"source": destination, "target": source}).to_string());
        }
        mem.insert_repo_text("code/rust/physics_inventory/flattening_map.jsonl", rows);
        assert!(check_failed(&verify_store(&mem, &opts), GateCheckId::SchemaValid));
    }
}

#[test]
fn new_current_rust_files_need_no_historical_move_row_and_still_require_identical_bytes() {
    for (edition, historical) in [
        ("v2", false),
        ("v3", false),
        ("before_derivation_source_layout", true),
    ] {
        check_rust_receipt_inputs(edition, historical);
    }
}

fn check_rust_receipt_inputs(edition: &str, historical: bool) {
    let (mut mem, opts) = base_memory_fixture();
    let current = "code/rust/checks/checks_g03/tests/test_new_current.rs";
    let helper = "code/rust/checks/checks_g03/tests/support/current_custody.rs";
    let source = "// current check\n";
    let helper_bytes = "// current helper\n";
    mem.insert_repo_text(current, source);
    mem.insert_repo_text(helper, helper_bytes);
    let receipt_path = format!("dag/derivations/integration/verification/evidence/gated_execution_receipts/current/{edition}/new_current_receipt.json");
    mem.insert_repo_text(&receipt_path, serde_json::json!({
        "schema": "omega_codex.gated_execution_receipt/2",
        "exit_code": 0, "result": "PASS", "tests_run": 1,
        "failures": 0, "errors": 0, "skipped": 0,
        "bound_sha256": {
            current: sha256_hex(source.as_bytes()),
            helper: sha256_hex(helper_bytes.as_bytes())
        }
    }).to_string());
    let path = format!("nodes/{}/{}.json", shard_prefix("MED-002"), fs_stem("MED-002"));
    let mut node: DagNodeV2 = serde_json::from_slice(&mem.v2_files[&path]).unwrap();
    node.artifacts.push(ArtifactLocator::RustCheck {
        role: "rust_check".to_string(), crate_name: "checks_g03".to_string(),
        target: "test:test_new_current".to_string(), test_name: None,
        file: Some(current.to_string()), receipt_path: Some(receipt_path),
        bound_sha256: None, correspondence_status: None,
    });
    put_node(&mut mem, &node);
    assert_eq!(verify_store(&mem, &opts).status, GateStatus::Pass);
    mem.insert_repo_text(helper, "// changed current helper\n");
    assert!(check_failed(&verify_store(&mem, &opts), GateCheckId::RustReceiptValid));
    mem.repo_files.remove(helper);
    let old_shadow = "code/rust/src/checks/checks_g03/tests/support/current_custody.rs";
    mem.insert_repo_text(old_shadow, helper_bytes);
    let report = verify_store(&mem, &opts);
    if historical {
        assert_eq!(report.status, GateStatus::Pass);
    } else {
        assert!(check_failed(&report, GateCheckId::RustReceiptValid), "{edition}");
    }
}
