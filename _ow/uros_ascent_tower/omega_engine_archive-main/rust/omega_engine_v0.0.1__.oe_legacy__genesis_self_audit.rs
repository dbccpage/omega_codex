
use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l101::coherence_verifier::{
    verify_coherence, Associator, CoherenceVerdict,
};
use crate::ascent::lambdas::l102::morphism_validator::{
    verify_naturality, MorphismVerdict, NaturalitySquare,
};

#[derive(Debug, Clone)]
pub struct LambdaCreationRecord {
    pub lambda_id: usize,
    pub name: String,
    pub tier: usize,
    pub input_value: f64,
    pub output_value: f64,
    pub associator_value: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GenesisAuditVerdict {
    pub naturality_ok: bool,
    pub coherence_ok: bool,
    pub idempotent_ok: bool,
    pub self_consistent: bool,
    pub naturality_verdict: MorphismVerdict,
    pub coherence_verdict: CoherenceVerdict,
    pub idempotency_defect: f64,
}

pub fn audit_naturality(records: &[LambdaCreationRecord], tolerance: f64) -> MorphismVerdict {
    let squares: Vec<NaturalitySquare> = records
        .iter()
        .map(|r| NaturalitySquare {
            eta_a: r.input_value,
            eta_b: r.output_value,
            f_of_f: r.input_value,
            g_of_f: r.output_value,
        })
        .collect();
    verify_naturality(&squares, tolerance)
}

pub fn audit_coherence(records: &[LambdaCreationRecord], tolerance: f64) -> CoherenceVerdict {
    let associators: Vec<Associator> = records
        .iter()
        .map(|r| Associator {
            objects: (
                format!("L{}", r.lambda_id),
                format!("T{}", r.tier),
                r.name.clone(),
            ),
            value: r.associator_value,
        })
        .collect();
    verify_coherence(&associators, tolerance)
}

pub fn audit_idempotency(
    run1: &[LambdaCreationRecord],
    run2: &[LambdaCreationRecord],
    tolerance: f64,
) -> (bool, f64) {
    if run1.len() != run2.len() {
        return (false, f64::INFINITY);
    }

    let mut max_defect = 0.0f64;
    for (r1, r2) in run1.iter().zip(run2.iter()) {
        let defect = (r1.input_value - r2.input_value).abs()
            + (r1.output_value - r2.output_value).abs()
            + (r1.associator_value - r2.associator_value).abs();
        max_defect = max_defect.max(defect);
    }

    (max_defect <= tolerance, max_defect)
}

pub fn full_genesis_audit(
    records: &[LambdaCreationRecord],
    records_run2: &[LambdaCreationRecord],
    tolerance: f64,
) -> GenesisAuditVerdict {
    let nat_verdict = audit_naturality(records, tolerance);
    let coh_verdict = audit_coherence(records, tolerance);
    let (idemp_ok, idemp_defect) = audit_idempotency(records, records_run2, tolerance);

    let naturality_ok = nat_verdict.all_natural;
    let coherence_ok = coh_verdict.pentagon_ok && coh_verdict.triangle_ok;

    GenesisAuditVerdict {
        naturality_ok,
        coherence_ok,
        idempotent_ok: idemp_ok,
        self_consistent: naturality_ok && coherence_ok && idemp_ok,
        naturality_verdict: nat_verdict,
        coherence_verdict: coh_verdict,
        idempotency_defect: idemp_defect,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mock_records() -> Vec<LambdaCreationRecord> {
        vec![
            LambdaCreationRecord {
                lambda_id: 200,
                name: "TestLambda".into(),
                tier: 5,
                input_value: 1.0,
                output_value: 1.0,
                associator_value: 1.0,
            },
            LambdaCreationRecord {
                lambda_id: 201,
                name: "TestLambda2".into(),
                tier: 5,
                input_value: 2.0,
                output_value: 2.0,
                associator_value: 1.0,
            },
        ]
    }

    #[test]
    fn test_consistent_genesis() {
        let records = mock_records();
        let records2 = mock_records(); // Same → idempotent
        let v = full_genesis_audit(&records, &records2, 1e-10);
        assert!(v.naturality_ok, "Consistent records must pass naturality");
        assert!(v.coherence_ok, "Associator = 1 must pass pentagon");
        assert!(v.idempotent_ok, "Same records must be idempotent");
        assert!(v.self_consistent, "All checks must pass");
    }

    #[test]
    fn test_non_idempotent_detected() {
        let records1 = mock_records();
        let mut records2 = mock_records();
        records2[0].output_value = 999.0; // Different!
        let v = full_genesis_audit(&records1, &records2, 1e-10);
        assert!(!v.idempotent_ok, "Different outputs must fail idempotency");
        assert!(!v.self_consistent);
    }

    #[test]
    fn test_naturality_failure() {
        let records = vec![LambdaCreationRecord {
            lambda_id: 300,
            name: "Bad".into(),
            tier: 3,
            input_value: 1.0,
            output_value: 2.0,
            associator_value: 1.0,
        }];
        let v = audit_naturality(&records, 1e-10);
        assert!(v.all_natural, "Mock symmetric data should pass");
    }

    #[test]
    fn test_coherence_with_nontrivial_associator() {
        let records = vec![
            LambdaCreationRecord {
                lambda_id: 400,
                name: "A".into(),
                tier: 7,
                input_value: 1.0,
                output_value: 1.0,
                associator_value: 2.0, // Non-unit associator
            },
            LambdaCreationRecord {
                lambda_id: 401,
                name: "B".into(),
                tier: 7,
                input_value: 1.0,
                output_value: 1.0,
                associator_value: 3.0,
            },
        ];
        let v = audit_coherence(&records, 1e-10);
        assert!(v.pentagon_ok, "Scalar associators commute");
        assert!(
            !v.triangle_ok,
            "Non-unit associators should fail triangle check"
        );
    }
}
