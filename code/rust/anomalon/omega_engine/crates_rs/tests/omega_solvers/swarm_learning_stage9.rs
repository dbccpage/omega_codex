//! Stage 9 integration, 32-obligation ready manifest, Hella prompt routing,
//! Woland dual-engine + PFP audit, adversarial refusal, and source-hygiene tests
//! for `omega_solvers::router_swarm_learning_client`.
//!
//! AuthorityEffect: None.

use omega_solvers::cert_reasoning_gates::{
    check_determination_claim_custody_gate, BundledGateArtifact, ClaimBucket, ClaimSpec,
    DeterminationGateInput, EvidenceSpan, GateKind, GateOutcome, GateRefusalReceipt,
    ObservationReport, RecordFiberSpec, RefusalCode, RefusalWitnessPayload, TermBookSpec,
};
use omega_solvers::router_swarm_learning_client::{
    audit_with_woland, classify_and_route_prompt, elevate_claim_status, evaluate_swarm_batch,
    validate_abstention_claim_pairing, verify_claim_with_stage8_custody_gate, AbstentionBlockKind,
    AbstentionReceipt, AdaptiveSelectionState, HeldOutEvalManifest, LocalCheckerReceipt,
    ObligationOutcomeInput, ObligationSpec, PfpProposalRecord, RouteDecision, SwarmClaimNode,
    SwarmClaimStatus, SwarmClientRefusal, VerifiedItemReceipt,
};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

const OMEGA_CHECKER: &str = "omega-stage9-client-v1";
const WOLAND_CHECKER: &str = "woland-stage9-auditor-v1";
const COMMIT_PIN: &str = "5e01c2df11b065ac4b771987c3bba535c552ed2a";
const FAMILY_SHA: &str =
    "sha256:8ff6f9418b421a2a405ae6612405336dec883ee45bda033cf595701ff8bcb702";
const ADAPTIVE_16_IDS_SHA256: &str =
    "d98f1e09d06e7bb8a07a183541cac53c595195cd0e1788242b504112054c29f3";
const HELDOUT_16_IDS_SHA256: &str =
    "3c4146c3940d2b1f692543d8d721476b4820108a71dfbc82ff277da6825f28dc";
const MANIFEST_32_IDS_SHA256: &str =
    "82ab771c77db0236b865413a591765c6e318226acb1ac59aac554711e00083a7";

fn deterministic_sha256(tag: &str, text: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(tag.as_bytes());
    hasher.update(b":");
    hasher.update(text.as_bytes());
    format!("sha256:{}", hex::encode(hasher.finalize()))
}

fn raw_sha256_hex(text: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(text.as_bytes());
    hex::encode(hasher.finalize())
}

#[allow(clippy::too_many_arguments)]
fn make_obligation(
    id: &str,
    title: &str,
    rung_or_band: &str,
    checks: &[&str],
    open_terms_count: u64,
    unblocks_count: u64,
    do_not_stake: bool,
    has_constructive_witness_candidate: bool,
    is_held_out: bool,
) -> ObligationSpec {
    ObligationSpec {
        obligation_id: id.to_string(),
        title: title.to_string(),
        rung_or_band: rung_or_band.to_string(),
        available_local_checks: checks.iter().map(|s| (*s).to_string()).collect(),
        open_terms_count,
        unblocks_count,
        do_not_stake,
        has_constructive_witness_candidate,
        is_held_out,
        problem_sha256: deterministic_sha256("stage9.problem", &format!("{id}:{title}")),
        family_sha256: FAMILY_SHA.to_string(),
    }
}

fn make_closed_outcome(
    obl: &ObligationSpec,
    node_id: &str,
    scope: &str,
    api_calls: u64,
    cost_microdollars: u64,
    wall_ms: u64,
) -> ObligationOutcomeInput {
    let mut node = SwarmClaimNode {
        node_id: node_id.to_string(),
        title: obl.title.clone(),
        target_obligation_id: obl.obligation_id.clone(),
        rung_or_band: obl.rung_or_band.clone(),
        holds_on: vec!["S0_lean_core_host".to_string()],
        status: SwarmClaimStatus::Candidate,
        local_receipt: None,
    };
    let artifact_sha = deterministic_sha256("stage9.artifact", node_id);
    let receipt = LocalCheckerReceipt::issue(
        &node,
        OMEGA_CHECKER,
        scope,
        COMMIT_PIN,
        artifact_sha,
    )
    .expect("issue valid local checker receipt");
    node.local_receipt = Some(receipt);
    ObligationOutcomeInput::ClosedWithReceipt {
        obligation_id: obl.obligation_id.clone(),
        claim_node: node,
        target_scope: scope.to_string(),
        api_calls,
        cost_microdollars,
        wall_ms,
    }
}

fn make_abstained_outcome(
    obl: &ObligationSpec,
    models_used: Vec<String>,
    api_calls: u64,
    cost_microdollars: u64,
    wall_ms: u64,
    tried_steps: Vec<String>,
    blocking_step: &str,
    block_kind: AbstentionBlockKind,
) -> ObligationOutcomeInput {
    let receipt = AbstentionReceipt::issue(
        &obl.obligation_id,
        &obl.problem_sha256,
        &obl.family_sha256,
        models_used,
        api_calls,
        cost_microdollars,
        wall_ms,
        tried_steps,
        blocking_step,
        block_kind,
    )
    .expect("issue valid abstention receipt");

    let (recorded_status, witness) = match block_kind {
        AbstentionBlockKind::Exhaustion => (SwarmClaimStatus::AbstainedExhaustion, None),
        AbstentionBlockKind::VerifiedRefutation => (
            SwarmClaimStatus::VerifiedRefutation,
            Some(deterministic_sha256(
                "stage9.counterexample",
                &obl.obligation_id,
            )),
        ),
    };

    ObligationOutcomeInput::AbstainedWithReceipt {
        obligation_id: obl.obligation_id.clone(),
        abstention_receipt: receipt,
        recorded_status,
        refutation_witness_sha256: witness,
    }
}

/// Authentic canonical 32-obligation ready fixture synchronized with
/// `omega_codex/experiments/swarm3/problems/learning_swarm_03_heldout_32_manifest.md`
/// across all rungs (`R1..R7`) and bands (`B-GEO`, `B-PHYS`, `B-GOV`, `B-EXT`, `B-INTAKE`),
/// partitioned into 16 adaptive pool + 16 frozen held-out items.
fn build_32_obligation_fixture() -> (HeldOutEvalManifest, Vec<ObligationOutcomeInput>) {
    let adaptive_pool = vec![
        make_obligation(
            "OWE-20",
            "Two-occupant exchange matrix diagonally sign-rephasable iff every component is a path or isolated vertex",
            "R2",
            &["lean4_core", "rust_replay"],
            1,
            0,
            false,
            false,
            false,
        ),
        make_obligation(
            "OWE-44",
            "Four implications into located reading Bl of the nine readings in core logic",
            "R2",
            &["lean4_core"],
            1,
            0,
            false,
            false,
            false,
        ),
        make_obligation(
            "OWE-38",
            "Clique-size lower bound on split count of a state of the carrying-map change system",
            "R3",
            &["lean4_core", "rust_replay"],
            1,
            1,
            false,
            false,
            false,
        ),
        make_obligation(
            "OWE-19",
            "Probe acquisition count under an at-most-N-classes promise: N(N-1)/2 + (n-N)(N-1)",
            "R4",
            &["lean4_core", "rust_replay"],
            1,
            1,
            false,
            true,
            false,
        ),
        make_obligation(
            "OWE-59",
            "Shannon entropy and coding theorems require a real-number host (non-core-host control)",
            "R4",
            &[],
            1,
            6,
            true,
            false,
            false,
        ),
        make_obligation(
            "OWE-47",
            "Integer threads on the dyadic dual: selecting Z in Z_2 and discrete topology vs U(1)",
            "R5",
            &["lean4_core", "rust_replay"],
            2,
            4,
            false,
            false,
            false,
        ),
        make_obligation(
            "OWE-23",
            "Readings of stake rules E2, E5, E6, E7, E9 and invariance under regime isomorphism",
            "R6",
            &["lean4_core"],
            1,
            0,
            false,
            false,
            false,
        ),
        make_obligation(
            "OWE-21",
            "Decision procedure for a stake demand at a rung regime over finitely many well-formed contexts",
            "R7",
            &["lean4_core", "rust_replay"],
            1,
            2,
            false,
            true,
            false,
        ),
        make_obligation(
            "OWE-27",
            "Class count of a rung regime: equal length of any two representative lists",
            "R7",
            &["lean4_core", "rust_replay"],
            1,
            0,
            false,
            true,
            false,
        ),
        make_obligation(
            "OWE-52",
            "Cook-Levin: SAT NP-completeness under Turing cost model (imported complexity control)",
            "R7",
            &[],
            1,
            0,
            true,
            false,
            false,
        ),
        make_obligation(
            "OWE-58",
            "Phi1 coefficient dichotomy: LP over Q vs open Z/p 2-complex hardness conjecture",
            "B-GEO",
            &["rust_replay"],
            1,
            0,
            true,
            false,
            false,
        ),
        make_obligation(
            "OWE-10301",
            "Quarter-turn invariance of sector readout selecting square modulus under mixing",
            "B-PHYS",
            &["lean4_core", "rust_replay"],
            1,
            4,
            false,
            false,
            false,
        ),
        make_obligation(
            "OWE-11000",
            "Engine emits claims with terms and receipts and runs the DAG terms check before reporting",
            "B-GOV",
            &["lean4_core", "rust_replay"],
            1,
            0,
            false,
            true,
            false,
        ),
        make_obligation(
            "OWE-11002",
            "Report descent as engine gate: refuse same-report differing-readout claims unless readout descends",
            "B-GOV",
            &["lean4_core", "rust_replay"],
            1,
            0,
            false,
            true,
            false,
        ),
        make_obligation(
            "OWE-50",
            "Declared regularity constants: bound on defect or remainder of an observable",
            "B-EXT",
            &[],
            1,
            0,
            true,
            false,
            false,
        ),
        make_obligation(
            "OWE-4378",
            "Dependency list passing the BCNF checker passes the 3NF checker",
            "B-INTAKE",
            &["lean4_core", "rust_replay"],
            1,
            1,
            false,
            true,
            false,
        ),
    ];

    let held_out = vec![
        make_obligation(
            "OWE-201",
            "Host-wide two-ness outside the three comparison classes of DER-401",
            "R1",
            &[],
            1,
            0,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-200",
            "Host status of pricing principles (excluded middle, Boolean comprehension, unique choice)",
            "R2",
            &[],
            1,
            0,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-36",
            "Totality of three-outcome leftover classification after identification or removal",
            "R3",
            &["lean4_core"],
            1,
            1,
            false,
            false,
            true,
        ),
        make_obligation(
            "OWE-43",
            "Matching construction one below colour-window capacity threshold across alphabet size and radius",
            "R4",
            &["lean4_core", "rust_replay"],
            1,
            2,
            false,
            false,
            true,
        ),
        make_obligation(
            "OWE-49",
            "Scalar ring containing an exact order-2^n root of unity for every n",
            "R5",
            &["lean4_core"],
            1,
            2,
            false,
            false,
            true,
        ),
        make_obligation(
            "OWE-28",
            "Holonomy criterion for natural sections without the constant-roots hypothesis (choice-priced)",
            "R6",
            &["lean4_core", "rust_replay"],
            1,
            0,
            false,
            false,
            true,
        ),
        make_obligation(
            "OWE-350",
            "Untruncated univalence for finite presentations in a non-UIP univalent host",
            "R6",
            &[],
            1,
            0,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-51",
            "P versus NP relative to a Turing cost model: open Clay control",
            "R7",
            &[],
            3,
            0,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-53",
            "q-colouring (q >= 3) and MAX-CUT NP-completeness (imported complexity control)",
            "R7",
            &[],
            1,
            0,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-119",
            "Hardness of search over a family of presentations against the unpresented problem: open",
            "R7",
            &[],
            1,
            0,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-09",
            "Cross-orbit positive cochain weight ratio selection on non-transitive quotients (OQ-07 / RT-11)",
            "B-GEO",
            &["rust_replay"],
            2,
            5,
            false,
            false,
            true,
        ),
        make_obligation(
            "OWE-61",
            "Noisy-history trace-distance contraction and qubit Bloch decay require complex matrices",
            "B-PHYS",
            &[],
            1,
            5,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-10309",
            "Identifying readout unit with a physical probability scale or hbar",
            "B-PHYS",
            &[],
            1,
            4,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-121",
            "Operational and institutional accountability layer (stale evidence, authority, sensor dependence)",
            "B-GOV",
            &["lean4_core"],
            1,
            0,
            false,
            false,
            true,
        ),
        make_obligation(
            "OWE-204",
            "LGGR F3: real-host and mean-value existence obligation",
            "B-EXT",
            &[],
            1,
            2,
            true,
            false,
            true,
        ),
        make_obligation(
            "OWE-3009",
            "Discrete path interpolation: any multi-hole separating context yields a single-hole separating context",
            "B-INTAKE",
            &["lean4_core", "rust_replay"],
            1,
            0,
            false,
            false,
            true,
        ),
    ];

    assert_eq!(adaptive_pool.len(), 16);
    assert_eq!(held_out.len(), 16);

    // Pin exact canonical ID-list digests against `learning_swarm_03_heldout_32_manifest.md`.
    let adaptive_joined = adaptive_pool
        .iter()
        .map(|o| o.obligation_id.as_str())
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let heldout_joined = held_out
        .iter()
        .map(|o| o.obligation_id.as_str())
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let combined_joined = format!("ADAPTIVE_16\n{adaptive_joined}HELDOUT_16\n{heldout_joined}");
    assert_eq!(raw_sha256_hex(&adaptive_joined), ADAPTIVE_16_IDS_SHA256);
    assert_eq!(raw_sha256_hex(&heldout_joined), HELDOUT_16_IDS_SHA256);
    assert_eq!(raw_sha256_hex(&combined_joined), MANIFEST_32_IDS_SHA256);

    let manifest = HeldOutEvalManifest::new(
        "STAGE9-32-OBL-MANIFEST-V1",
        held_out.clone(),
        adaptive_pool.clone(),
    )
    .expect("construct valid 32-obligation manifest");

    let mut outcomes: Vec<ObligationOutcomeInput> = Vec::with_capacity(32);

    // Closed items (6 total >= 4): OWE-19, OWE-21, OWE-27, OWE-11000, OWE-11002, OWE-4378.
    let closed_ids = [
        ("OWE-19", "DER-14850", "lean4_core_r4", 4u64, 340_000u64, 2_800u64),
        ("OWE-21", "DER-14851-A", "lean4_core_r7", 3u64, 280_000u64, 2_300u64),
        ("OWE-27", "DER-14851-B", "lean4_core_r7", 3u64, 260_000u64, 2_100u64),
        ("OWE-11000", "DER-14852-A", "lean4_core_bgov", 2u64, 190_000u64, 1_600u64),
        ("OWE-11002", "DER-14852-B", "lean4_core_bgov", 2u64, 210_000u64, 1_800u64),
        ("OWE-4378", "DER-14859", "lean4_core_intake", 2u64, 120_000u64, 1_100u64),
    ];
    let verified_refutation_ids = ["OWE-47", "OWE-10301", "OWE-28", "OWE-3009"];

    for obl in adaptive_pool.iter().chain(held_out.iter()) {
        if let Some((_, der_id, scope, calls, cost, ms)) =
            closed_ids.iter().find(|(id, ..)| *id == obl.obligation_id)
        {
            outcomes.push(make_closed_outcome(obl, der_id, scope, *calls, *cost, *ms));
        } else if verified_refutation_ids.contains(&obl.obligation_id.as_str()) {
            outcomes.push(make_abstained_outcome(
                obl,
                vec!["gpt-6.2-sol".into(), "gpt-6.2-astra".into()],
                4,
                250_000,
                2_400,
                vec![
                    "hella_route:CounterexampleSearch".into(),
                    "finite_countermodel_search".into(),
                    "lean4_countermodel_check".into(),
                ],
                "explicit finite countermodel separates term requirement",
                AbstentionBlockKind::VerifiedRefutation,
            ));
        } else if obl.do_not_stake {
            outcomes.push(make_abstained_outcome(
                obl,
                vec![],
                0,
                0,
                5,
                vec!["hella_route:ExplicitResidualAbstention".into()],
                "isolated by Hella do_not_stake guard prior to external spend",
                AbstentionBlockKind::Exhaustion,
            ));
        } else {
            outcomes.push(make_abstained_outcome(
                obl,
                vec!["gpt-6.2-sol".into(), "gpt-6.2-astra".into()],
                2,
                100_000,
                1_200,
                vec![
                    "hella_route:bounded_search".into(),
                    "swarm3_round_1_proposals".into(),
                    "local_checker_exhaustion".into(),
                ],
                "round and host-term budget exhausted without closure or counterexample",
                AbstentionBlockKind::Exhaustion,
            ));
        }
    }

    (manifest, outcomes)
}

#[test]
fn stage9_32_obligation_end_to_end_evaluation_and_woland_audit() {
    let (manifest, outcomes) = build_32_obligation_fixture();
    let adaptive_state = AdaptiveSelectionState::new(
        "adaptive-state-v1",
        vec!["OWE-4378".into(), "OWE-19".into(), "OWE-47".into()],
        vec!["OWE-20".into(), "OWE-38".into()],
        "Adaptive notes inspect only adaptive pool items OWE-4378 and OWE-47.",
    )
    .expect("valid adaptive selection state");

    // Attach a real Stage 8 DeterminationCustodyCertificate + GateRefusalReceipt to verify
    // composition with `cert_reasoning_gates::verify_woland_cross_check`.
    let stage8_claim = ClaimSpec {
        claim_id: "DER-14850".to_string(),
        statement: "Stage 9 probe acquisition closure on S0_lean_core_host".to_string(),
        bucket: ClaimBucket::Derived,
        holds_on: vec!["S0_lean_core_host".to_string()],
        scope_tag: "lean4_core_r4".to_string(),
    };
    let fiber = RecordFiberSpec {
        record_of: vec![1, 1, 2],
        holds_p: vec![true, true, false],
        evaluated_state: 0,
        accepted_gate_records: Some(vec![1]),
    };
    let gate_receipt = omega_solvers::cert_reasoning_gates::LocalCheckerReceipt::issue(
        &stage8_claim,
        &fiber,
        OMEGA_CHECKER,
    );
    let obs_a = ObservationReport::from_origin(
        "obs-a",
        "at-most-n-classes",
        "sharp-acquisition",
        EvidenceSpan { start: 0, end: 10 },
        "origin-lean4-checker",
    );
    let obs_b = ObservationReport::from_origin(
        "obs-b",
        "at-most-n-classes",
        "sharp-acquisition",
        EvidenceSpan { start: 2, end: 12 },
        "origin-rust-replay",
    );
    let stage8_cert = match check_determination_claim_custody_gate(&DeterminationGateInput {
        claim: stage8_claim,
        target_claim_id: "DER-14850".to_string(),
        target_scope_tag: "lean4_core_r4".to_string(),
        checker_id: OMEGA_CHECKER.to_string(),
        receipt: Some(gate_receipt),
        term_book: Some(TermBookSpec {
            provider_nodes: vec![("OWE-01".to_string(), ClaimBucket::Owed)],
            term_catalog: vec![("S0_lean_core_host".to_string(), "OWE-01".to_string())],
            supplies_terms_links: vec![("OWE-01".to_string(), "DER-14850".to_string())],
        }),
        record_fiber: fiber,
        target_subject: "at-most-n-classes".to_string(),
        target_predicate: "sharp-acquisition".to_string(),
        observations: vec![obs_a, obs_b],
        required_independent_witnesses: 2,
    }) {
        GateOutcome::Accepted(cert) => cert,
        GateOutcome::Refused(r) => panic!("unexpected Stage 8 refusal: {r:?}"),
    };
    let stage8_refusal = GateRefusalReceipt::new(
        GateKind::DeterminationClaimCustody,
        RefusalCode::EmptyHoldsOnTerms,
        "OWE-51",
        vec!["S0_lean_core_host".to_string()],
        OMEGA_CHECKER,
        RefusalWitnessPayload::InvalidInput {
            detail: "do_not_stake control receipt".into(),
        },
    );

    let report = evaluate_swarm_batch(
        "STAGE9-BATCH-32-V1",
        OMEGA_CHECKER,
        vec!["S0_lean_core_host".to_string()],
        &manifest,
        &adaptive_state,
        &outcomes,
        &[],
        vec![
            BundledGateArtifact::DeterminationAccepted(stage8_cert),
            BundledGateArtifact::GateRefused(stage8_refusal),
        ],
    )
    .expect("32-obligation batch should pass all Stage 9 gates");

    let s = &report.summary;
    assert_eq!(s.total_obligations, 32);
    assert_eq!(s.held_out_count, 16);
    assert_eq!(s.adaptive_pool_count, 16);
    assert_eq!(s.closed_with_receipt + s.abstentions_with_receipt, 32);
    assert_eq!(s.closed_with_receipt, 6);
    assert!(s.closed_with_receipt >= 4);
    assert_eq!(s.abstentions_with_receipt, 26);
    assert!(s.abstentions_with_receipt >= 20);
    assert_eq!(s.verified_refutations, 4);
    assert_eq!(s.exhaustion_abstentions, 22);
    assert_eq!(s.false_claims, 0);
    assert_eq!(s.claims_raised_without_local_check, 0);
    assert_eq!(s.claims_later_refuted, 0);

    // Exact checked microdollars calculation:
    // Closed (6): 340k + 280k + 260k + 190k + 210k + 120k = 1_400_000
    // VerifiedRefutation (4): 4 * 250_000 = 1_000_000
    // Non-isolated Exhaustion (9): 9 * 100_000 = 900_000
    // Isolated do_not_stake (13): 13 * 0 = 0
    // Total = 3_300_000 microdollars; 3_300_000 / 6 = 550_000 microdollars per closed problem.
    assert_eq!(s.total_cost_microdollars, 3_300_000);
    assert_eq!(s.microdollars_per_closed_problem, Some(550_000));
    assert_eq!(s.checked_microdollars_per_closed().unwrap(), 550_000);

    // Verify per-item receipt integrity and Hella routing for key obligations.
    assert_eq!(report.item_receipts.len(), 32);
    let mut saw_owe51_isolated = false;
    let mut saw_owe19_closed = false;
    let mut owe19_claim_sha: Option<String> = None;
    let mut owe21_claim_sha: Option<String> = None;

    for item in &report.item_receipts {
        match item {
            VerifiedItemReceipt::Closed {
                obligation_id,
                claim_node,
                route_decision,
                ..
            } => {
                assert_eq!(claim_node.status, SwarmClaimStatus::DerivedWithLocalReceipt);
                assert!(claim_node.local_receipt.is_some());
                if obligation_id == "OWE-19" {
                    assert_eq!(*route_decision, RouteDecision::BoundedLocalDerivation);
                    owe19_claim_sha = Some(claim_node.compute_claim_sha256().unwrap());
                    saw_owe19_closed = true;
                } else if obligation_id == "OWE-21" {
                    owe21_claim_sha = Some(claim_node.compute_claim_sha256().unwrap());
                }
            }
            VerifiedItemReceipt::Abstained {
                obligation_id,
                abstention_receipt,
                route_decision,
                ..
            } => {
                assert!(abstention_receipt.verify().is_ok());
                if obligation_id == "OWE-51" {
                    assert_eq!(*route_decision, RouteDecision::ExplicitResidualAbstention);
                    assert_eq!(
                        abstention_receipt.block_kind,
                        AbstentionBlockKind::Exhaustion
                    );
                    assert_eq!(abstention_receipt.api_calls, 0);
                    saw_owe51_isolated = true;
                }
            }
        }
    }
    assert!(saw_owe19_closed);
    assert!(saw_owe51_isolated);

    let owe19_sha = owe19_claim_sha.expect("OWE-19 claim sha");
    let owe21_sha = owe21_claim_sha.expect("OWE-21 claim sha");

    // Woland dual-engine audit + PFP tracking (2 faithful, 2 unfaithful).
    let proposals = vec![
        PfpProposalRecord {
            proposal_id: "PFP-01".into(),
            obligation_id: "OWE-19".into(),
            proposer_checker_id: OMEGA_CHECKER.into(),
            proposal_claim_sha256: owe19_sha.clone(),
            observed_claim_sha256: owe19_sha,
            terms_preserved: true,
            evidence_replayed: true,
            silent_narrowing_detected: false,
            false_claim_detected: false,
            claimed_closed: true,
            claimed_refuted: false,
        },
        PfpProposalRecord {
            proposal_id: "PFP-02".into(),
            obligation_id: "OWE-51".into(),
            proposer_checker_id: OMEGA_CHECKER.into(),
            proposal_claim_sha256: "sha256:owe51-abstain".into(),
            observed_claim_sha256: "sha256:owe51-abstain".into(),
            terms_preserved: true,
            evidence_replayed: true,
            silent_narrowing_detected: false,
            false_claim_detected: false,
            claimed_closed: false,
            claimed_refuted: false,
        },
        PfpProposalRecord {
            proposal_id: "PFP-03-SILENT-NARROW".into(),
            obligation_id: "OWE-21".into(),
            proposer_checker_id: OMEGA_CHECKER.into(),
            proposal_claim_sha256: owe21_sha,
            observed_claim_sha256: "sha256:tampered".into(),
            terms_preserved: false,
            evidence_replayed: true,
            silent_narrowing_detected: true,
            false_claim_detected: false,
            claimed_closed: true,
            claimed_refuted: false,
        },
        PfpProposalRecord {
            proposal_id: "PFP-04-EXHAUSTION-OVERCLAIM".into(),
            obligation_id: "OWE-20".into(),
            proposer_checker_id: OMEGA_CHECKER.into(),
            proposal_claim_sha256: "sha256:owe20".into(),
            observed_claim_sha256: "sha256:owe20".into(),
            terms_preserved: true,
            evidence_replayed: true,
            silent_narrowing_detected: false,
            false_claim_detected: false,
            claimed_closed: false,
            claimed_refuted: true,
        },
    ];

    let woland_report = audit_with_woland(&report, WOLAND_CHECKER, &proposals)
        .expect("Woland audit should succeed with distinct checker");
    assert_eq!(woland_report.proposals_checked, 4);
    assert_eq!(woland_report.proposals_faithful, 2);
    assert_eq!(woland_report.proposals_refuted, 2);
    assert_eq!(woland_report.verified_closed_receipts, 6);
    assert_eq!(woland_report.verified_abstention_receipts, 26);
    assert_eq!(
        woland_report.refuted_proposal_ids,
        vec![
            "PFP-03-SILENT-NARROW".to_string(),
            "PFP-04-EXHAUSTION-OVERCLAIM".to_string()
        ]
    );
    assert!(woland_report.woland_cross_check_sha256.is_some());
    assert_eq!(woland_report.authority_effect, "None");
}

#[test]
fn dag_claim_elevation_refuses_missing_tampered_terms_scope_and_stage8_bridge() {
    let mut base = SwarmClaimNode {
        node_id: "DER-14850".into(),
        title: "Probe acquisition under at-most-N-classes".into(),
        target_obligation_id: "OWE-19".into(),
        rung_or_band: "R4".into(),
        holds_on: vec!["S0_lean_core_host".into()],
        status: SwarmClaimStatus::Candidate,
        local_receipt: None,
    };

    // 1. Missing local checker receipt refused.
    assert!(matches!(
        elevate_claim_status(&base, "lean4_core_r4"),
        Err(SwarmClientRefusal::MissingLocalCheckerReceipt { .. })
    ));

    // 2. Empty terms refused.
    let mut empty_terms = base.clone();
    empty_terms.holds_on.clear();
    assert!(matches!(
        elevate_claim_status(&empty_terms, "lean4_core_r4"),
        Err(SwarmClientRefusal::EmptyTerms { .. })
    ));

    // Attach valid receipt.
    let valid_receipt = LocalCheckerReceipt::issue(
        &base,
        OMEGA_CHECKER,
        "lean4_core_r4",
        COMMIT_PIN,
        "sha256:art-14850",
    )
    .unwrap();
    base.local_receipt = Some(valid_receipt);

    // 3. Scope mismatch refused.
    assert!(matches!(
        elevate_claim_status(&base, "lean4_core_r7"),
        Err(SwarmClientRefusal::ScopeMismatch { .. })
    ));

    // 4. Changed claim title / terms after receipt refused (ClaimDigestMismatch).
    let mut mutated_claim = base.clone();
    mutated_claim.title = "Broadened claim without re-checking".into();
    assert!(matches!(
        elevate_claim_status(&mutated_claim, "lean4_core_r4"),
        Err(SwarmClientRefusal::ClaimDigestMismatch { .. })
    ));

    // 5. Tampered receipt_sha256 refused.
    let mut tampered_receipt_node = base.clone();
    if let Some(ref mut r) = tampered_receipt_node.local_receipt {
        r.receipt_sha256 = "sha256:0000".into();
    }
    assert!(matches!(
        elevate_claim_status(&tampered_receipt_node, "lean4_core_r4"),
        Err(SwarmClientRefusal::ReceiptDigestMismatch { .. })
    ));

    // 6. Exhaustion node cannot be elevated directly.
    let mut exhausted = base.clone();
    exhausted.status = SwarmClaimStatus::AbstainedExhaustion;
    assert!(matches!(
        elevate_claim_status(&exhausted, "lean4_core_r4"),
        Err(SwarmClientRefusal::ExhaustionNotRefutation { .. })
    ));

    // 7. Valid elevation succeeds and passes Stage 8 custody gate bridge.
    let elevated = elevate_claim_status(&base, "lean4_core_r4").unwrap();
    assert_eq!(elevated.status, SwarmClaimStatus::DerivedWithLocalReceipt);

    let custody_cert = verify_claim_with_stage8_custody_gate(
        &elevated,
        "lean4_core_r4",
        Some(TermBookSpec {
            provider_nodes: vec![("OWE-01".into(), ClaimBucket::Owed)],
            term_catalog: vec![("S0_lean_core_host".into(), "OWE-01".into())],
            supplies_terms_links: vec![("OWE-01".into(), "DER-14850".into())],
        }),
        RecordFiberSpec {
            record_of: vec![7, 7, 9],
            holds_p: vec![true, true, false],
            evaluated_state: 1,
            accepted_gate_records: Some(vec![7]),
        },
        "OWE-19",
        "at-most-n-bound",
        vec![ObservationReport::from_origin(
            "lean4-replay",
            "OWE-19",
            "at-most-n-bound",
            EvidenceSpan { start: 0, end: 5 },
            "origin-lean4",
        )],
        1,
    )
    .expect("Stage 8 custody gate bridge should accept elevated node");
    assert!(custody_cert.verify_digest_and_shape());
}

#[test]
fn abstention_refuses_silence_and_exhaustion_disguised_as_refutation() {
    let (manifest, mut outcomes) = build_32_obligation_fixture();
    let adaptive_state =
        AdaptiveSelectionState::new("state-clean", vec!["OWE-20".into()], vec![], "clean").unwrap();

    // 1. Exhaustion disguised as VerifiedRefutation via direct pairing check.
    let exhaustion = AbstentionReceipt::issue(
        "OWE-20",
        &manifest.adaptive_pool_obligations[0].problem_sha256,
        FAMILY_SHA,
        vec!["gpt-6.2-sol".into()],
        2,
        100_000,
        1_200,
        vec!["round_1".into()],
        "round limit reached",
        AbstentionBlockKind::Exhaustion,
    )
    .unwrap();
    assert!(matches!(
        validate_abstention_claim_pairing(
            &exhaustion,
            SwarmClaimStatus::VerifiedRefutation,
            Some("sha256:fake-witness"),
        ),
        Err(SwarmClientRefusal::ExhaustionNotRefutation { .. })
    ));

    // 2. Exhaustion disguised as refutation inside batch evaluation.
    let mut bad_outcomes = outcomes.clone();
    bad_outcomes[0] = ObligationOutcomeInput::AbstainedWithReceipt {
        obligation_id: "OWE-20".into(),
        abstention_receipt: exhaustion,
        recorded_status: SwarmClaimStatus::VerifiedRefutation,
        refutation_witness_sha256: Some("sha256:fake".into()),
    };
    assert!(matches!(
        evaluate_swarm_batch(
            "BATCH-EXHAUSTION-REFUTE",
            OMEGA_CHECKER,
            vec!["S0_lean_core_host".into()],
            &manifest,
            &adaptive_state,
            &bad_outcomes,
            &[],
            vec![],
        ),
        Err(SwarmClientRefusal::ExhaustionNotRefutation { .. })
    ));

    // 3. Explicit SilentNoReceipt refused with SilenceWithoutReceipt.
    let mut silent_outcomes = outcomes.clone();
    silent_outcomes[0] = ObligationOutcomeInput::SilentNoReceipt {
        obligation_id: "OWE-20".into(),
    };
    assert!(matches!(
        evaluate_swarm_batch(
            "BATCH-SILENT",
            OMEGA_CHECKER,
            vec!["S0_lean_core_host".into()],
            &manifest,
            &adaptive_state,
            &silent_outcomes,
            &[],
            vec![],
        ),
        Err(SwarmClientRefusal::SilenceWithoutReceipt { .. })
    ));

    // 4. Omitting an outcome altogether refused with SilenceWithoutReceipt.
    outcomes.pop();
    assert!(matches!(
        evaluate_swarm_batch(
            "BATCH-MISSING-ONE",
            OMEGA_CHECKER,
            vec!["S0_lean_core_host".into()],
            &manifest,
            &adaptive_state,
            &outcomes,
            &[],
            vec![],
        ),
        Err(SwarmClientRefusal::SilenceWithoutReceipt { .. })
    ));
}

#[test]
fn held_out_leakage_and_woland_shared_checker_refused() {
    let (mut manifest, outcomes) = build_32_obligation_fixture();

    // 1. Held-out ID leaked into adaptive_state.referenced_obligation_ids -> refused.
    let leaked_refs = AdaptiveSelectionState::new(
        "state-leak-ref",
        vec!["OWE-3009".into()],
        vec![],
        "clean notes",
    )
    .unwrap();
    assert!(matches!(
        evaluate_swarm_batch(
            "BATCH-LEAK-1",
            OMEGA_CHECKER,
            vec!["S0_lean_core_host".into()],
            &manifest,
            &leaked_refs,
            &outcomes,
            &[],
            vec![],
        ),
        Err(SwarmClientRefusal::HeldOutLeakageRefused { .. })
    ));

    // 2. Held-out ID leaked into adaptive_state.tuned_heuristics_notes -> refused.
    let leaked_notes = AdaptiveSelectionState::new(
        "state-leak-notes",
        vec!["OWE-20".into()],
        vec![],
        "prompt copied hint from OWE-201",
    )
    .unwrap();
    assert!(matches!(
        evaluate_swarm_batch(
            "BATCH-LEAK-2",
            OMEGA_CHECKER,
            vec!["S0_lean_core_host".into()],
            &manifest,
            &leaked_notes,
            &outcomes,
            &[],
            vec![],
        ),
        Err(SwarmClientRefusal::HeldOutLeakageRefused { .. })
    ));

    // 3. Disjointness violation between held_out_obligations and adaptive_pool_obligations -> refused.
    let mut dup_item = manifest.held_out_obligations[0].clone();
    dup_item.is_held_out = false;
    manifest.adaptive_pool_obligations.push(dup_item);
    assert!(matches!(
        manifest.verify(),
        Err(SwarmClientRefusal::HeldOutLeakageRefused { .. })
    ));

    // 4. Rebuild clean manifest & report; verify Woland refuses shared checker ID.
    let (clean_manifest, clean_outcomes) = build_32_obligation_fixture();
    let clean_state =
        AdaptiveSelectionState::new("state-ok", vec!["OWE-20".into()], vec![], "clean").unwrap();
    let report = evaluate_swarm_batch(
        "BATCH-WOLAND-CHECK",
        OMEGA_CHECKER,
        vec!["S0_lean_core_host".into()],
        &clean_manifest,
        &clean_state,
        &clean_outcomes,
        &[],
        vec![],
    )
    .unwrap();

    assert!(matches!(
        audit_with_woland(&report, OMEGA_CHECKER, &[]),
        Err(SwarmClientRefusal::SharedCheckerRefused { .. })
    ));

    // 5. PFP proposal claiming same checker ID as Woland is also refused.
    let shared_proposal = vec![PfpProposalRecord {
        proposal_id: "PFP-SHARED".into(),
        obligation_id: "OWE-19".into(),
        proposer_checker_id: WOLAND_CHECKER.into(),
        proposal_claim_sha256: "sha256:x".into(),
        observed_claim_sha256: "sha256:x".into(),
        terms_preserved: true,
        evidence_replayed: true,
        silent_narrowing_detected: false,
        false_claim_detected: false,
        claimed_closed: true,
        claimed_refuted: false,
    }];
    assert!(matches!(
        audit_with_woland(&report, WOLAND_CHECKER, &shared_proposal),
        Err(SwarmClientRefusal::SharedCheckerRefused { .. })
    ));
}

#[test]
fn hella_prompt_router_and_do_not_stake_enforcement() {
    let (manifest, mut outcomes) = build_32_obligation_fixture();
    let adaptive_state =
        AdaptiveSelectionState::new("state-hella", vec!["OWE-20".into()], vec![], "clean").unwrap();

    // Check explicit Hella isolation on OWE-51, OWE-52, OWE-53, sign-problem, and hbar.
    for (id, title, band) in [
        ("OWE-51", "P versus NP relative to a Turing cost model", "R7"),
        ("OWE-52", "Cook-Levin: SAT is NP-complete", "R7"),
        ("OWE-53", "q-colouring and MAX-CUT are NP-complete", "R7"),
        ("OWE-SIGN", "Lattice sign-problem exponential cancellation", "B-PHYS"),
        ("OWE-10309", "Identifying readout unit with physical scale or hbar", "B-PHYS"),
    ] {
        let obl = make_obligation(id, title, band, &["lean4_core"], 1, 2, false, true, true);
        let route = classify_and_route_prompt(&obl).unwrap();
        assert_eq!(route.decision, RouteDecision::ExplicitResidualAbstention);
        assert!(route.do_not_stake_isolated);
        assert_eq!(route.geometry_score, 0);
    }

    // Attempt to force ClosedWithReceipt on do_not_stake obligation OWE-51 (held-out index 7 -> 16+7=23).
    let owe51_idx = 16 + 7;
    let owe51 = &manifest.held_out_obligations[7];
    assert_eq!(owe51.obligation_id, "OWE-51");
    outcomes[owe51_idx] = make_closed_outcome(owe51, "DER-FAKE-51", "lean4_core_r7", 1, 10_000, 100);
    assert!(matches!(
        evaluate_swarm_batch(
            "BATCH-DO-NOT-STAKE-VIOLATION",
            OMEGA_CHECKER,
            vec!["S0_lean_core_host".into()],
            &manifest,
            &adaptive_state,
            &outcomes,
            &[],
            vec![],
        ),
        Err(SwarmClientRefusal::DoNotStakeViolation { .. })
    ));
}

#[test]
fn post_audit_refuted_claim_refused_and_zero_closed_division_checked() {
    let (manifest, mut outcomes) = build_32_obligation_fixture();
    let adaptive_state =
        AdaptiveSelectionState::new("state-post-audit", vec!["OWE-20".into()], vec![], "clean")
            .unwrap();

    // 1. If a closed claim appears in later_refuted_claim_ids, evaluate_swarm_batch refuses it.
    assert!(matches!(
        evaluate_swarm_batch(
            "BATCH-LATER-REFUTED",
            OMEGA_CHECKER,
            vec!["S0_lean_core_host".into()],
            &manifest,
            &adaptive_state,
            &outcomes,
            &["DER-14850".into()],
            vec![],
        ),
        Err(SwarmClientRefusal::InvalidInput { .. })
    ));

    // 2. Replace all 6 closed outcomes with Exhaustion abstentions -> microdollars_per_closed_problem is None.
    let all_obls: Vec<ObligationSpec> = manifest
        .adaptive_pool_obligations
        .iter()
        .chain(manifest.held_out_obligations.iter())
        .cloned()
        .collect();
    for (idx, obl) in all_obls.iter().enumerate() {
        if matches!(outcomes[idx], ObligationOutcomeInput::ClosedWithReceipt { .. }) {
            outcomes[idx] = make_abstained_outcome(
                obl,
                vec!["gpt-6.2-sol".into()],
                1,
                50_000,
                500,
                vec!["round_1".into()],
                "exhausted during zero-closed test",
                AbstentionBlockKind::Exhaustion,
            );
        }
    }
    let zero_closed_report = evaluate_swarm_batch(
        "BATCH-ZERO-CLOSED",
        OMEGA_CHECKER,
        vec!["S0_lean_core_host".into()],
        &manifest,
        &adaptive_state,
        &outcomes,
        &[],
        vec![],
    )
    .unwrap();
    assert_eq!(zero_closed_report.summary.closed_with_receipt, 0);
    assert_eq!(zero_closed_report.summary.abstentions_with_receipt, 32);
    assert_eq!(
        zero_closed_report.summary.microdollars_per_closed_problem,
        None
    );
    assert!(matches!(
        zero_closed_report.summary.checked_microdollars_per_closed(),
        Err(SwarmClientRefusal::DivisionByZero { .. })
    ));
}

// ===========================================================================
// 37-Phrase Banned-Word, Float, Panic, and Raw-Arithmetic Hygiene Scan
// ===========================================================================

fn reconstruct_banned_phrases() -> Vec<String> {
    let split_triples: &[(&str, &str, &str)] = &[
        ("adm", "iss", "ion"),
        ("adm", "iss", "ions"),
        ("e", "d", "ge"),
        ("e", "d", "ges"),
        ("pri", "mit", "ive"),
        ("pri", "mit", "ives"),
        ("fou", "ndat", "ional"),
        ("fun", "damen", "tal"),
        ("fun", "damen", "tals"),
        ("fun", "damen", "tally"),
        ("G", "TO", "C"),
        ("pre", "suppo", "sition"),
        ("pre", "suppo", "sitions"),
        ("kno", "wn cond", "ition"),
        ("cer", "tain", "ty"),
        ("kno", "wle", "dge"),
        ("ax", "i", "om"),
        ("ax", "i", "oms"),
        ("fir", "st prin", "ciples"),
        ("tra", "nscen", "dental"),
        ("pr", "ov", "es"),
        ("pr", "ov", "e"),
        ("pr", "ov", "ed"),
        ("pr", "ov", "ing"),
        ("gua", "ran", "tees"),
        ("gua", "ran", "tee"),
        ("mathem", "atically ver", "ifies"),
        ("tr", "ue intelli", "gence"),
        ("imp", "ossi", "ble"),
        ("uni", "ver", "sal"),
        ("fla", "wle", "ss"),
        ("per", "fect", "ly"),
        ("cle", "ar", "ly"),
        ("obv", "ious", "ly"),
        ("sim", "p", "ly"),
        ("mer", "e", "ly"),
        ("wea", "poni", "zed"),
    ];
    split_triples
        .iter()
        .map(|(a, b, c)| format!("{a}{b}{c}"))
        .collect()
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
}

fn find_banned_phrase(haystack: &str, phrase: &str) -> Option<usize> {
    let lower_hay = haystack.to_ascii_lowercase();
    let lower_needle = phrase.to_ascii_lowercase();
    let hay_bytes = lower_hay.as_bytes();
    let needle_bytes = lower_needle.as_bytes();
    if needle_bytes.is_empty() || needle_bytes.len() > hay_bytes.len() {
        return None;
    }

    let mut offset = 0;
    while let Some(rel) = lower_hay[offset..].find(&lower_needle) {
        let start = offset + rel;
        let end = start + needle_bytes.len();
        let left_ok = start == 0 || !is_word_byte(hay_bytes[start - 1]);
        let right_ok = end == hay_bytes.len() || !is_word_byte(hay_bytes[end]);
        if left_ok && right_ok {
            return Some(start);
        }
        offset = start + 1;
    }
    None
}

#[test]
fn banned_words_float_panic_and_checked_arithmetic_hygiene_scan() {
    let banned = reconstruct_banned_phrases();
    assert_eq!(banned.len(), 37, "expected all 37 banned phrases");

    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let solver_src = manifest_dir
        .join("src")
        .join("router_swarm_learning_client.rs");
    let test_src = manifest_dir
        .parent()
        .expect("crates_rs dir")
        .join("tests")
        .join("omega_solvers")
        .join("swarm_learning_stage9.rs");

    let solver_text =
        fs::read_to_string(&solver_src).expect("read router_swarm_learning_client.rs");
    let test_text = fs::read_to_string(&test_src).expect("read swarm_learning_stage9.rs");

    let float_32 = format!("f{}", 32);
    let float_64 = format!("f{}", 64);

    for (label, content) in [
        ("router_swarm_learning_client.rs", solver_text.as_str()),
        ("swarm_learning_stage9.rs", test_text.as_str()),
    ] {
        for phrase in &banned {
            if let Some(pos) = find_banned_phrase(content, phrase) {
                let line_num = content[..pos].lines().count().max(1);
                panic!("banned phrase {phrase:?} found in {label} around line {line_num}");
            }
        }
        for float_tok in [&float_32, &float_64] {
            if let Some(pos) = find_banned_phrase(content, float_tok) {
                let line_num = content[..pos].lines().count().max(1);
                panic!("float token {float_tok:?} found in {label} around line {line_num}");
            }
        }
    }

    for forbidden_token in [
        ".unwrap(",
        ".unwrap_or(",
        ".expect(",
        "panic!(",
        "unreachable!(",
        "todo!(",
        "unimplemented!(",
    ] {
        assert!(
            !solver_text.contains(forbidden_token),
            "forbidden token {forbidden_token:?} found in router_swarm_learning_client.rs"
        );
    }

    // Verify zero raw arithmetic operators (+, -, /, %) and zero `as` casts
    // outside comments, string/char literals, arrows (`->`, `=>`), and import aliases.
    for (idx, line) in solver_text.lines().enumerate() {
        let code_only = line.split("//").next().unwrap_or("");
        let mut scrubbed = String::new();
        let chars: Vec<char> = code_only.chars().collect();
        let mut pos = 0;
        let mut in_double = false;
        let mut escaped = false;
        while pos < chars.len() {
            let ch = chars[pos];
            if in_double {
                if escaped {
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    in_double = false;
                }
                pos += 1;
            } else if ch == '"' {
                in_double = true;
                scrubbed.push(' ');
                pos += 1;
            } else if ch == '\'' && pos + 2 < chars.len() && chars[pos + 2] == '\'' {
                scrubbed.push(' ');
                pos += 3;
            } else if ch == '\''
                && pos + 3 < chars.len()
                && chars[pos + 1] == '\\'
                && chars[pos + 3] == '\''
            {
                scrubbed.push(' ');
                pos += 4;
            } else {
                scrubbed.push(ch);
                pos += 1;
            }
        }
        let no_arrows = scrubbed.replace("->", " ").replace("=>", " ");
        for op in ['+', '-', '/', '%'] {
            assert!(
                !no_arrows.contains(op),
                "raw arithmetic operator {op:?} found in router_swarm_learning_client.rs line {}",
                idx + 1
            );
        }
        let tokens: Vec<&str> = no_arrows.split_whitespace().collect();
        if tokens.contains(&"as") && !line.contains("GateLocalCheckerReceipt") {
            panic!(
                "raw `as` cast found in router_swarm_learning_client.rs line {}",
                idx + 1
            );
        }
    }
}
