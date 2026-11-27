//! Comprehensive unit and integration tests for `checks_g03::dag_v2` (all 9 fail-closed checks).

use checks_g03::dag_v2::hash::{compute_doc_sha256, fs_stem, shard_prefix};
use checks_g03::dag_v2::{
    sha256_hex, verify_proposal, verify_store, ArtifactLocator, Bucket, ClaimHygieneScope,
    DagNodeV2, DocApprovalStatus, EdgeGateStatus, EdgeKind, EdgeTermsDoc, EdgeTermsDocEntry,
    EdgeTransitionV2, ExternalScheme, GateCheckId, GateStatus, ManifestCounts, ManifestV2,
    MemoryStoreReader, NodeGateStatus, ProposalV2, ShardingSpec, SubjectRef, SubjectRole,
    SubjectSystemDef, TargetKind, TaxonomyReview, VerifyMode, VerifyOptions, VocabularyEntry,
    DAG_V2_SCHEMA_VERSION,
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
        },
        ArtifactLocator::VectorStore {
            role: "vec".to_string(),
            provider: "pgvector".to_string(),
            store_id: "vs1".to_string(),
            file_id: "f1".to_string(),
            chunk_id: Some("c1".to_string()),
            embedding_text_sha256: Some(sha256_hex(b"embed")),
        },
        ArtifactLocator::PostgresPgvector {
            role: "pg".to_string(),
            dsn_alias: "primary".to_string(),
            schema: "omega_memory".to_string(),
            table: "claims".to_string(),
            primary_key: "MED-002".to_string(),
            snapshot_revision: Some(1),
        },
        ArtifactLocator::GraphDb {
            role: "graph".to_string(),
            engine: "neo4j".to_string(),
            node_uri: "dag://MED-002".to_string(),
            query: None,
        },
        ArtifactLocator::ObjectStorage {
            role: "cas".to_string(),
            provider: "vercel_blob".to_string(),
            bucket: "omega-cas".to_string(),
            storage_key: "ab/med-002.pdf".to_string(),
            content_sha256: sha256_hex(b"pdf"),
            byte_size: Some(3),
        },
        ArtifactLocator::ExternalUri {
            role: "zenodo".to_string(),
            scheme: ExternalScheme::Zenodo,
            uri: "https://zenodo.org/records/1".to_string(),
            identifier: "10.5281/zenodo.1".to_string(),
            cached_cas_sha256: Some(sha256_hex(b"z")),
            triage_disposition: Some("REVIEWED".to_string()),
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
