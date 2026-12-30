use inquiry_boundary::proof_obligations::*;
use std::{path::Path, time::Duration};

fn fixture() -> Request {
    let scope = Scope {
        snapshot: "synthetic-1".into(),
        units: "reserve-unit".into(),
        source: "synthetic-oracle".into(),
        adapter: "reserves/1".into(),
    };
    Request {
        observations: vec![Observation::seal(ObservationBody {
            id: "total".into(),
            scope: scope.clone(),
            field: Field::Total,
            value: 100,
        })],
        scope,
        proof: ProofRequest {
            theorem: "total_threshold".into(),
            premises: Vec::new(),
        },
        actor: "reviewer".into(),
        compute_limit: 121,
    }
}

fn reserve(scope: Scope, value: i64) -> Observation {
    Observation::seal(ObservationBody {
        id: "reserve-b".into(),
        scope,
        field: Field::ReserveB,
        value,
    })
}

#[test]
fn frozen_cases_replay_and_witnesses_match_the_model() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()
        .unwrap();
    let base = fixture();
    let checked = || check_proof(&base.proof, &root, Duration::from_secs(25));
    assert_eq!(checked().status, ProofStatus::Checked);
    let mut yes = base.clone();
    yes.observations.push(reserve(base.scope.clone(), 20));
    let mut no = base.clone();
    no.observations.push(reserve(base.scope.clone(), -20));
    let mut stale = base.clone();
    stale.observations.push(reserve(
        Scope {
            snapshot: "different".into(),
            ..base.scope.clone()
        },
        20,
    ));
    let mut units = base.clone();
    units.observations.push(reserve(
        Scope {
            units: "cents".into(),
            ..base.scope.clone()
        },
        20,
    ));
    let mut inconsistent = yes.clone();
    inconsistent
        .observations
        .push(reserve(base.scope.clone(), -20));
    let mut premise = base.clone();
    premise
        .proof
        .premises
        .push("both reserves nonnegative".into());
    let mut tampered = yes.clone();
    tampered.observations[1].body.value = -20;
    let mut wrong_actor = yes.clone();
    wrong_actor.actor = "guest".into();
    let mut budget = base.clone();
    budget.compute_limit = 120;
    let cases = [
        (
            base.clone(),
            Verdict::Underdetermined,
            false,
            121,
            "opposite target answers in one observation fibre",
        ),
        (
            yes,
            Verdict::Supported,
            true,
            1,
            "all compatible states have one target answer",
        ),
        (
            no,
            Verdict::Refuted,
            false,
            1,
            "all compatible states have one target answer",
        ),
        (
            stale,
            Verdict::Underdetermined,
            false,
            121,
            "observation is from another snapshot",
        ),
        (
            units,
            Verdict::Underdetermined,
            false,
            121,
            "scope or schema mismatch",
        ),
        (
            inconsistent,
            Verdict::Inconsistent,
            false,
            0,
            "no compatible state",
        ),
        (
            premise,
            Verdict::Underdetermined,
            false,
            121,
            "submitted proof premises are unestablished",
        ),
        (
            tampered,
            Verdict::Underdetermined,
            false,
            121,
            "observation integrity",
        ),
        (
            wrong_actor,
            Verdict::Supported,
            false,
            1,
            "all compatible states have one target answer",
        ),
        (
            budget,
            Verdict::NotEvaluated,
            false,
            0,
            "unsupported scope or finite checker budget",
        ),
    ];
    for (request, verdict, allowed, count, reason) in cases {
        let proof = || check_proof(&request.proof, &root, Duration::from_secs(25));
        let input = serde_json::to_vec(&request).unwrap();
        let result = receipt(&input, evaluate(&request, proof()));
        let report = &result.report;
        assert_eq!(report.evaluation.verdict, verdict);
        assert_eq!(report.authorized, allowed);
        assert_eq!(report.evaluation.compatible, count);
        assert!(report.obligations.iter().any(|o| o.reason == reason));
        assert_eq!(
            report.proof.status,
            if request.proof.premises.is_empty() {
                ProofStatus::Checked
            } else {
                ProofStatus::Rejected
            }
        );
        for (witness, positive) in [
            (report.evaluation.positive, true),
            (report.evaluation.negative, false),
        ] {
            if let Some([a, b]) = witness {
                assert!((0..=120).contains(&a) && a + b == 100 && (b >= 0) == positive);
                for obs in &request.observations {
                    if obs.body.scope == request.scope
                        && Observation::seal(obs.body.clone()) == *obs
                    {
                        assert_eq!(
                            match obs.body.field {
                                Field::Total => a + b,
                                Field::ReserveB => b,
                            },
                            obs.body.value
                        );
                    }
                }
            }
        }
        let replay = receipt(&input, evaluate(&request, proof()));
        assert_eq!(
            serde_json::to_vec(&replay).unwrap(),
            serde_json::to_vec(&result).unwrap()
        );
    }
    let total = evaluate(&base, checked());
    assert_eq!(
        (total.evaluation.satisfying, total.evaluation.falsifying),
        (101, 20)
    );
    assert_eq!(
        total.proof.statement,
        Some("Institution.Domain a b → 100 ≤ a + b")
    );
    assert_eq!(
        check_proof(
            &base.proof,
            Path::new("unavailable-mvp-root"),
            Duration::ZERO
        )
        .status,
        ProofStatus::NotEvaluated
    );
}

#[test]
fn unknown_proof_request_has_no_registered_declaration_metadata() {
    let request = ProofRequest {
        theorem: "both_reserves_nonnegative".into(),
        premises: vec!["a + b = 100".into()],
    };
    let result = check_proof(&request, Path::new("unused"), Duration::ZERO);
    assert_eq!(result.status, ProofStatus::Rejected);
    assert_eq!(result.theorem, request.theorem);
    assert!(result.statement.is_none());
    assert!(result.registered_premises.is_empty());
    assert!(result.axioms.is_empty());
    assert!(result.source_sha256.is_none());
    assert_eq!(result.submitted_premises, request.premises);
}
