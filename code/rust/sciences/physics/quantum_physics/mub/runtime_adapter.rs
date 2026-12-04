use engine_contracts::mub_domain_ownership::{
    CANONICAL_MUB_DOMAIN_OWNER_V1, MUB_OWNERSHIP_CONTRACT_ID_V1,
};
use engine_functional::gamma2::{ExactCochainComplexQ, ExactGamma2Error};
use engine_functional::phi1::ExactPhi1Certificate;
use engine_homotopy_type_theory::primitive_difference::PrimitiveDifference;
use engine_policy::trichotomy::ObstructionDiagnosticClass;
pub use engine_state::CodaTerminal;
use engine_types::authority::AuthorityEffect;
use engine_wdp::coda::coda_gtla::{
    bind_domain_evidence, evaluate_exact, validate_primitive_difference, CodaExactInput,
    CodaGtlaEvaluation, CodaGtlaEvaluationError, DomainEvidenceBindingError,
    PrimitiveDifferenceReceiptError,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::native::exact::mub6_basis_extension_packet::{
    discharge_t0_with_vector_cover, Mub6OdpInstance,
};
use crate::native::exact::mub6_cover::cover_pinned_torus;

const ADAPTER_NAMESPACE: &str = "omega_mub::mub6_runtime_adapter_v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Mub6ExactSuiteV1 {
    IsolatedWallAttainment,
    IsolatedOrbit72,
    QuaternionicVEqIuInterval,
    TwoCirculantProp912,
    JaswalAppendixA2,
    ExceptionalCorners,
    OpenAiFiniteBridge,
    FirstQuadrantT0Cover,
}

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Mub6RuntimeEvidenceV1 {
    FixedT0 { cover_discharged: bool },
    FloatingDiagnostic { objective: f64 },
    ExactInvariantSuite { suite: Mub6ExactSuiteV1 },
}

impl<'de> Deserialize<'de> for Mub6RuntimeEvidenceV1 {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        enum Field {
            Kind,
            CoverDischarged,
            Objective,
            Suite,
        }

        const FIELDS: &[&str] = &["kind", "cover_discharged", "objective", "suite"];

        impl<'de> Deserialize<'de> for Field {
            fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                struct FieldVisitor;

                impl serde::de::Visitor<'_> for FieldVisitor {
                    type Value = Field;

                    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        formatter.write_str("`kind`, `cover_discharged`, `objective`, or `suite`")
                    }

                    fn visit_str<E>(self, value: &str) -> Result<Field, E>
                    where
                        E: serde::de::Error,
                    {
                        match value {
                            "kind" => Ok(Field::Kind),
                            "cover_discharged" => Ok(Field::CoverDischarged),
                            "objective" => Ok(Field::Objective),
                            "suite" => Ok(Field::Suite),
                            _ => Err(serde::de::Error::unknown_field(value, FIELDS)),
                        }
                    }
                }

                deserializer.deserialize_identifier(FieldVisitor)
            }
        }

        struct EvidenceVisitor;

        impl<'de> serde::de::Visitor<'de> for EvidenceVisitor {
            type Value = Mub6RuntimeEvidenceV1;

            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("a Mub6RuntimeEvidenceV1 JSON object")
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                let mut kind: Option<String> = None;
                let mut cover_discharged: Option<bool> = None;
                let mut objective: Option<f64> = None;
                let mut suite: Option<Mub6ExactSuiteV1> = None;

                while let Some(field) = map.next_key::<Field>()? {
                    match field {
                        Field::Kind => {
                            if kind.is_some() {
                                return Err(serde::de::Error::duplicate_field("kind"));
                            }
                            kind = Some(map.next_value::<String>()?);
                        }
                        Field::CoverDischarged => {
                            if cover_discharged.is_some() {
                                return Err(serde::de::Error::duplicate_field("cover_discharged"));
                            }
                            cover_discharged = Some(map.next_value::<bool>()?);
                        }
                        Field::Objective => {
                            if objective.is_some() {
                                return Err(serde::de::Error::duplicate_field("objective"));
                            }
                            let value = map.next_value::<f64>()?;
                            if !value.is_finite() {
                                return Err(serde::de::Error::custom(
                                    "floating_diagnostic requires finite numeric field 'objective'",
                                ));
                            }
                            objective = Some(value);
                        }
                        Field::Suite => {
                            if suite.is_some() {
                                return Err(serde::de::Error::duplicate_field("suite"));
                            }
                            suite = Some(map.next_value::<Mub6ExactSuiteV1>()?);
                        }
                    }
                }

                let kind = kind.ok_or_else(|| serde::de::Error::missing_field("kind"))?;
                match kind.as_str() {
                    "fixed_t0" => {
                        if objective.is_some() {
                            return Err(serde::de::Error::unknown_field(
                                "objective",
                                &["kind", "cover_discharged"],
                            ));
                        }
                        if suite.is_some() {
                            return Err(serde::de::Error::unknown_field(
                                "suite",
                                &["kind", "cover_discharged"],
                            ));
                        }
                        let cover_discharged = cover_discharged
                            .ok_or_else(|| serde::de::Error::missing_field("cover_discharged"))?;
                        Ok(Self::Value::FixedT0 { cover_discharged })
                    }
                    "floating_diagnostic" => {
                        if cover_discharged.is_some() {
                            return Err(serde::de::Error::unknown_field(
                                "cover_discharged",
                                &["kind", "objective"],
                            ));
                        }
                        if suite.is_some() {
                            return Err(serde::de::Error::unknown_field(
                                "suite",
                                &["kind", "objective"],
                            ));
                        }
                        let objective = objective
                            .ok_or_else(|| serde::de::Error::missing_field("objective"))?;
                        Ok(Self::Value::FloatingDiagnostic { objective })
                    }
                    "exact_invariant_suite" => {
                        if cover_discharged.is_some() {
                            return Err(serde::de::Error::unknown_field(
                                "cover_discharged",
                                &["kind", "suite"],
                            ));
                        }
                        if objective.is_some() {
                            return Err(serde::de::Error::unknown_field(
                                "objective",
                                &["kind", "suite"],
                            ));
                        }
                        let suite = suite
                            .ok_or_else(|| serde::de::Error::missing_field("suite"))?;
                        Ok(Self::Value::ExactInvariantSuite { suite })
                    }
                    other => Err(serde::de::Error::unknown_variant(
                        other,
                        &["fixed_t0", "floating_diagnostic", "exact_invariant_suite"],
                    )),
                }
            }
        }

        deserializer.deserialize_map(EvidenceVisitor)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Mub6RuntimeRequestV1 {
    pub evidence: Mub6RuntimeEvidenceV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
enum Mub6CarrierPointV1 {
    CoverDischarged,
    ClosedFixedTriple,
    ExactInvariantSuiteVerified,
    HostileClosureDefect,
}

impl Mub6CarrierPointV1 {
    const ALL: [Self; 4] = [
        Self::CoverDischarged,
        Self::ClosedFixedTriple,
        Self::ExactInvariantSuiteVerified,
        Self::HostileClosureDefect,
    ];
}

#[derive(Debug, Clone, Copy)]
struct Mub6CarrierDifferenceV1;

impl PrimitiveDifference for Mub6CarrierDifferenceV1 {
    type Carrier = Mub6CarrierPointV1;
    type Diff = bool;

    fn delta(&self, x: &Self::Carrier, y: &Self::Carrier) -> Self::Diff {
        x != y
    }

    fn zero(&self, difference: &Self::Diff) -> bool {
        !difference
    }
}

#[derive(Debug, thiserror::Error)]
pub enum Mub6RuntimeAdapterError {
    #[error("malformed MUB6 runtime request: {0}")]
    Malformed(serde_json::Error),
    #[error("floating MUB evidence cannot enter the exact runtime")]
    FloatingEvidenceRefused,
    #[error("exact MUB6 invariant suite failed: {0}")]
    ExactSuiteFailed(String),
    #[error("canonical MUB6 replay failed")]
    ReplayFailed,
    #[error("canonical MUB6 cover could not be replayed: {0}")]
    Cover(String),
    #[error("MUB6 manifest serialization failed: {0}")]
    Manifest(serde_json::Error),
    #[error(transparent)]
    Binding(#[from] DomainEvidenceBindingError),
    #[error(transparent)]
    Primitive(#[from] PrimitiveDifferenceReceiptError),
    #[error(transparent)]
    Complex(#[from] ExactGamma2Error),
    #[error(transparent)]
    Evaluation(#[from] CodaGtlaEvaluationError),
}

impl Mub6RuntimeAdapterError {
    pub fn terminal(&self) -> CodaTerminal {
        match self {
            Self::Malformed(_) | Self::FloatingEvidenceRefused => CodaTerminal::Refused,
            Self::Cover(_) => CodaTerminal::InfrastructureFailure,
            Self::ExactSuiteFailed(_)
            | Self::ReplayFailed
            | Self::Manifest(_)
            | Self::Binding(_)
            | Self::Primitive(_)
            | Self::Complex(_)
            | Self::Evaluation(_) => CodaTerminal::Invalid,
        }
    }
}

#[derive(Debug)]
pub struct Mub6RuntimeEvaluationV1 {
    case: Mub6CarrierPointV1,
    tuple_hash: String,
    replay_hash: String,
    terminal: CodaTerminal,
    authority_effect: AuthorityEffect,
    evaluation: CodaGtlaEvaluation,
}

impl Mub6RuntimeEvaluationV1 {
    pub fn terminal(&self) -> CodaTerminal {
        self.terminal
    }

    pub fn authority_effect(&self) -> &AuthorityEffect {
        &self.authority_effect
    }

    pub fn tuple_hash(&self) -> &str {
        &self.tuple_hash
    }

    pub fn replay_hash(&self) -> &str {
        &self.replay_hash
    }

    pub fn evaluation(&self) -> &CodaGtlaEvaluation {
        &self.evaluation
    }

    pub fn cover_discharged(&self) -> bool {
        self.case == Mub6CarrierPointV1::CoverDischarged
    }
}

fn rational(value: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(value))
}

fn exact_evidence(
    case: Mub6CarrierPointV1,
) -> Result<(ExactPhi1Certificate, ExactCochainComplexQ, Vec<BigRational>), ExactGamma2Error> {
    let d0 = vec![vec![rational(1)], vec![rational(1)], vec![rational(0)]];
    let (omega, alpha, residual, dual, reported, d1) = match case {
        Mub6CarrierPointV1::CoverDischarged => (
            vec![rational(1), rational(1), rational(0)],
            vec![rational(1)],
            vec![rational(0), rational(0), rational(0)],
            vec![rational(0), rational(0), rational(0)],
            rational(0),
            vec![vec![rational(1), rational(-1), rational(0)]],
        ),
        Mub6CarrierPointV1::ClosedFixedTriple | Mub6CarrierPointV1::ExactInvariantSuiteVerified => (
            vec![rational(0), rational(0), rational(1)],
            vec![rational(0)],
            vec![rational(0), rational(0), rational(1)],
            vec![rational(0), rational(0), rational(1)],
            rational(1),
            vec![vec![rational(1), rational(-1), rational(0)]],
        ),
        Mub6CarrierPointV1::HostileClosureDefect => (
            vec![rational(0), rational(0), rational(1)],
            vec![rational(0)],
            vec![rational(0), rational(0), rational(1)],
            vec![rational(0), rational(0), rational(1)],
            rational(1),
            vec![vec![rational(0), rational(0), rational(1)]],
        ),
    };
    let certificate = ExactPhi1Certificate {
        omega,
        d0: d0.clone(),
        weights: vec![rational(1); 3],
        alpha,
        primal_residual: residual.clone(),
        dual_witness: dual,
        reported_value: reported,
    };
    let complex = ExactCochainComplexQ::try_new(1, 3, 1, d0, d1)?;
    Ok((certificate, complex, residual))
}

fn terminal_for(class: ObstructionDiagnosticClass) -> CodaTerminal {
    match class {
        ObstructionDiagnosticClass::ExactRepair => CodaTerminal::ExactRepair,
        ObstructionDiagnosticClass::ClosedResidual => CodaTerminal::StabilizedSurvivor,
        ObstructionDiagnosticClass::ActiveClosureFailure => CodaTerminal::OpenObstruction,
    }
}

fn instantiate_replayed_case(
    case: Mub6CarrierPointV1,
) -> Result<Mub6OdpInstance, Mub6RuntimeAdapterError> {
    let instance = match case {
        Mub6CarrierPointV1::CoverDischarged => {
            discharge_t0_with_vector_cover()
                .map_err(Mub6RuntimeAdapterError::Cover)?
                .instance
        }
        Mub6CarrierPointV1::ClosedFixedTriple
        | Mub6CarrierPointV1::ExactInvariantSuiteVerified
        | Mub6CarrierPointV1::HostileClosureDefect => {
            Mub6OdpInstance::instantiate_t0("s16-003-mub6-t0-runtime")
        }
    };
    if !instance.replay().ok {
        return Err(Mub6RuntimeAdapterError::ReplayFailed);
    }
    Ok(instance)
}

fn serialize_case_manifests(
    case: Mub6CarrierPointV1,
    instance: &Mub6OdpInstance,
    certificate: &ExactPhi1Certificate,
    complex: &ExactCochainComplexQ,
    residual: &[BigRational],
) -> Result<(Vec<u8>, Vec<u8>), Mub6RuntimeAdapterError> {
    let carrier_manifest = serde_json::to_vec(&(
        MUB_OWNERSHIP_CONTRACT_ID_V1,
        CANONICAL_MUB_DOMAIN_OWNER_V1,
        instance.dimension,
        instance.fixed_vector_count,
        instance.basis_count,
        &instance.tuple_hash,
        instance.field_model,
        instance.residual_definition_id,
    ))
    .map_err(Mub6RuntimeAdapterError::Manifest)?;
    let evidence_manifest = serde_json::to_vec(&(
        case,
        certificate,
        complex,
        residual,
        &instance.replay_hash,
    ))
    .map_err(Mub6RuntimeAdapterError::Manifest)?;
    Ok((carrier_manifest, evidence_manifest))
}

fn evaluate_exact_case(
    case: Mub6CarrierPointV1,
) -> Result<Mub6RuntimeEvaluationV1, Mub6RuntimeAdapterError> {
    let instance = instantiate_replayed_case(case)?;
    let (certificate, complex, residual) = exact_evidence(case)?;
    let (carrier_manifest, evidence_manifest) =
        serialize_case_manifests(case, &instance, &certificate, &complex, &residual)?;
    let binding = bind_domain_evidence(ADAPTER_NAMESPACE, &carrier_manifest, &evidence_manifest)?;
    let primitive_receipt = validate_primitive_difference(
        &Mub6CarrierDifferenceV1,
        Mub6CarrierPointV1::ALL.to_vec(),
        binding.carrier_hash().clone(),
    )?;
    let evaluation = evaluate_exact(CodaExactInput::new(
        primitive_receipt,
        certificate,
        complex,
        residual,
        binding.into_packet_args(),
    ))?;
    let terminal = terminal_for(evaluation.status());

    Ok(Mub6RuntimeEvaluationV1 {
        case,
        tuple_hash: instance.tuple_hash,
        replay_hash: instance.replay_hash,
        terminal,
        authority_effect: AuthorityEffect::None,
        evaluation,
    })
}

fn execute_exact_suite_payload(suite: Mub6ExactSuiteV1) -> Result<Vec<u8>, Mub6RuntimeAdapterError> {
    match suite {
        Mub6ExactSuiteV1::IsolatedWallAttainment => {
            let attainment =
                omega_mub_math::isolated_wall::certify_t0_wall_attainment(Default::default())
                    .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            let countermodel =
                omega_mub_math::isolated_wall::certify_mixed_state_countermodel(Default::default())
                    .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            if !(attainment.accepted && countermodel.accepted) {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "isolated wall attainment or mixed-state countermodel was not accepted".into(),
                ));
            }
            serde_json::to_vec(&(&attainment, &countermodel))
                .map_err(Mub6RuntimeAdapterError::Manifest)
        }
        Mub6ExactSuiteV1::IsolatedOrbit72 => {
            let report =
                omega_mub_math::isolated_locus::certify_isolated_orbit_72(Default::default())
                    .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            if !report.accepted {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "isolated 72-ray orbit check was not accepted".into(),
                ));
            }
            serde_json::to_vec(&report).map_err(Mub6RuntimeAdapterError::Manifest)
        }
        Mub6ExactSuiteV1::QuaternionicVEqIuInterval => {
            let report = omega_mub_math::quaternionic_obstructions::circles::certify_target_b2_canonical_interval()
                .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            if !report.accepted {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "quaternionic v = iu closed-interval check was not accepted".into(),
                ));
            }
            serde_json::to_vec(&report).map_err(Mub6RuntimeAdapterError::Manifest)
        }
        Mub6ExactSuiteV1::TwoCirculantProp912 => {
            let identities = omega_mub_math::two_circulant::verify_two_circulant_characters()
                .map_err(|err| Mub6RuntimeAdapterError::ExactSuiteFailed(err.to_string()))?;
            let prop_9_12 = omega_mub_math::two_circulant::verify_prop912_odd_dilation_default()
                .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            if identities != 80 || !prop_9_12.accepted {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "two-circulant Prop. 9.12 verification was not accepted".into(),
                ));
            }
            serde_json::to_vec(&(identities, &prop_9_12)).map_err(Mub6RuntimeAdapterError::Manifest)
        }
        Mub6ExactSuiteV1::JaswalAppendixA2 => {
            let report =
                omega_mub_math::jaswal_appendix_a2::verify_jaswal_appendix_a2_exception3()
                    .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            if !report.accepted {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "Jaswal Appendix A.2 Exception #3 check was not accepted".into(),
                ));
            }
            serde_json::to_vec(&report).map_err(Mub6RuntimeAdapterError::Manifest)
        }
        Mub6ExactSuiteV1::ExceptionalCorners => {
            let report = omega_mub_math::exceptional_corners::verify_exceptional_corners_800()
                .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            if !report.accepted {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "800-corner R-invariant check was not accepted".into(),
                ));
            }
            serde_json::to_vec(&report).map_err(Mub6RuntimeAdapterError::Manifest)
        }
        Mub6ExactSuiteV1::OpenAiFiniteBridge => {
            let report = omega_mub_math::openai_bridge::verify_openai_finite_bridge()
                .map_err(Mub6RuntimeAdapterError::ExactSuiteFailed)?;
            if !report.accepted {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "OpenAI finite bridge check was not accepted".into(),
                ));
            }
            serde_json::to_vec(&report).map_err(Mub6RuntimeAdapterError::Manifest)
        }
        Mub6ExactSuiteV1::FirstQuadrantT0Cover => {
            let report = cover_pinned_torus(Some(0), 60, 5_000_000)
                .map_err(|err| Mub6RuntimeAdapterError::ExactSuiteFailed(err.to_string()))?;
            if !report.coverage.is_complete() || report.nodes_examined != 177 {
                return Err(Mub6RuntimeAdapterError::ExactSuiteFailed(
                    "first-quadrant T0 vector cover did not complete with 177 nodes".into(),
                ));
            }
            let cert = report
                .coverage
                .certificate("canonical T0 first-quadrant vector cell");
            serde_json::to_vec(&(cert, report.nodes_examined))
                .map_err(Mub6RuntimeAdapterError::Manifest)
        }
    }
}

fn evaluate_exact_suite(
    suite: Mub6ExactSuiteV1,
) -> Result<Mub6RuntimeEvaluationV1, Mub6RuntimeAdapterError> {
    let report_bytes = execute_exact_suite_payload(suite)?;
    let report_sha256 = format!("{:x}", Sha256::digest(&report_bytes));

    let case = Mub6CarrierPointV1::ExactInvariantSuiteVerified;
    let instance = instantiate_replayed_case(case)?;
    let (certificate, complex, residual) = exact_evidence(case)?;
    let carrier_manifest = serde_json::to_vec(&(
        MUB_OWNERSHIP_CONTRACT_ID_V1,
        CANONICAL_MUB_DOMAIN_OWNER_V1,
        instance.dimension,
        instance.fixed_vector_count,
        instance.basis_count,
        &instance.tuple_hash,
        suite,
        &report_sha256,
    ))
    .map_err(Mub6RuntimeAdapterError::Manifest)?;
    let evidence_manifest = serde_json::to_vec(&(
        case,
        suite,
        &report_sha256,
        &certificate,
        &complex,
        &residual,
    ))
    .map_err(Mub6RuntimeAdapterError::Manifest)?;

    let binding = bind_domain_evidence(ADAPTER_NAMESPACE, &carrier_manifest, &evidence_manifest)?;
    let primitive_receipt = validate_primitive_difference(
        &Mub6CarrierDifferenceV1,
        Mub6CarrierPointV1::ALL.to_vec(),
        binding.carrier_hash().clone(),
    )?;
    let evaluation = evaluate_exact(CodaExactInput::new(
        primitive_receipt,
        certificate,
        complex,
        residual,
        binding.into_packet_args(),
    ))?;
    let terminal = terminal_for(evaluation.status());

    Ok(Mub6RuntimeEvaluationV1 {
        case,
        tuple_hash: instance.tuple_hash,
        replay_hash: report_sha256,
        terminal,
        authority_effect: AuthorityEffect::None,
        evaluation,
    })
}

pub fn evaluate_mub6_request(
    request: Mub6RuntimeRequestV1,
) -> Result<Mub6RuntimeEvaluationV1, Mub6RuntimeAdapterError> {
    match request.evidence {
        Mub6RuntimeEvidenceV1::FixedT0 { cover_discharged } => {
            evaluate_exact_case(if cover_discharged {
                Mub6CarrierPointV1::CoverDischarged
            } else {
                Mub6CarrierPointV1::ClosedFixedTriple
            })
        }
        Mub6RuntimeEvidenceV1::FloatingDiagnostic { .. } => {
            Err(Mub6RuntimeAdapterError::FloatingEvidenceRefused)
        }
        Mub6RuntimeEvidenceV1::ExactInvariantSuite { suite } => evaluate_exact_suite(suite),
    }
}

pub fn evaluate_mub6_json(
    bytes: &[u8],
) -> Result<Mub6RuntimeEvaluationV1, Mub6RuntimeAdapterError> {
    let request = serde_json::from_slice(bytes).map_err(Mub6RuntimeAdapterError::Malformed)?;
    evaluate_mub6_request(request)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn hostile_exact_closure_fixture_routes_open_without_authority() {
        let result = evaluate_exact_case(Mub6CarrierPointV1::HostileClosureDefect).unwrap();
        assert_eq!(result.terminal(), CodaTerminal::OpenObstruction);
        assert!(result.authority_effect().is_none());
        assert_eq!(
            result.evaluation().status(),
            ObstructionDiagnosticClass::ActiveClosureFailure
        );
    }

    #[test]
    fn exact_invariant_suites_evaluate_without_authority_and_bind_sha256() {
        let suites = [
            "isolated_wall_attainment",
            "isolated_orbit72",
            "quaternionic_v_eq_iu_interval",
            "two_circulant_prop912",
            "jaswal_appendix_a2",
            "exceptional_corners",
            "open_ai_finite_bridge",
            "first_quadrant_t0_cover",
        ];
        let mut replay_hashes = BTreeSet::new();
        for suite in suites {
            let payload = format!(
                r#"{{"evidence":{{"kind":"exact_invariant_suite","suite":"{suite}"}}}}"#
            );
            let eval = evaluate_mub6_json(payload.as_bytes())
                .unwrap_or_else(|err| panic!("suite {suite} failed: {err}"));
            assert_eq!(eval.terminal(), CodaTerminal::StabilizedSurvivor);
            assert!(eval.authority_effect().is_none());
            assert!(
                !eval.cover_discharged(),
                "suite {suite} must never claim global cover discharge"
            );
            assert_eq!(eval.replay_hash().len(), 64);
            assert!(eval
                .replay_hash()
                .chars()
                .all(|ch| ch.is_ascii_hexdigit() && !ch.is_ascii_uppercase()));
            assert!(
                replay_hashes.insert(eval.replay_hash().to_string()),
                "suite {suite} produced duplicate replay_hash"
            );
        }
        assert_eq!(replay_hashes.len(), suites.len());
    }

    #[test]
    fn hostile_floating_unknown_suite_and_extra_fields_are_refused() {
        let floating = br#"{"evidence":{"kind":"floating_diagnostic","objective":0.9775543}}"#;
        let err = evaluate_mub6_json(floating).expect_err("floating evidence must be refused");
        assert!(matches!(err, Mub6RuntimeAdapterError::FloatingEvidenceRefused));
        assert_eq!(err.terminal(), CodaTerminal::Refused);

        let unknown_suite = br#"{"evidence":{"kind":"exact_invariant_suite","suite":"d10_float"}}"#;
        let err = evaluate_mub6_json(unknown_suite).expect_err("unknown suite must be refused");
        assert!(matches!(err, Mub6RuntimeAdapterError::Malformed(_)));
        assert_eq!(err.terminal(), CodaTerminal::Refused);

        let extra_field =
            br#"{"evidence":{"kind":"exact_invariant_suite","suite":"isolated_wall_attainment"},"extra":1}"#;
        let err = evaluate_mub6_json(extra_field).expect_err("extra request field must be refused");
        assert!(matches!(err, Mub6RuntimeAdapterError::Malformed(_)));
        assert_eq!(err.terminal(), CodaTerminal::Refused);
    }

    #[test]
    fn hostile_duplicate_keys_sentinels_cross_variant_and_bad_objectives_are_refused() {
        let malformed_payloads: &[(&str, &[u8])] = &[
            (
                "duplicate kind smuggling",
                br#"{"evidence":{"kind":"floating_diagnostic","kind":"fixed_t0","cover_discharged":true}}"#,
            ),
            (
                "duplicate cover_discharged smuggling",
                br#"{"evidence":{"kind":"fixed_t0","cover_discharged":false,"cover_discharged":true}}"#,
            ),
            (
                "duplicate suite smuggling (invalid + valid)",
                br#"{"evidence":{"kind":"exact_invariant_suite","suite":"d10_float","suite":"isolated_wall_attainment"}}"#,
            ),
            (
                "duplicate suite smuggling (valid + valid)",
                br#"{"evidence":{"kind":"exact_invariant_suite","suite":"isolated_wall_attainment","suite":"isolated_wall_attainment"}}"#,
            ),
            (
                "duplicate objective smuggling (bad + numeric)",
                br#"{"evidence":{"kind":"floating_diagnostic","objective":"bad","objective":0.5}}"#,
            ),
            (
                "duplicate objective smuggling (numeric + numeric)",
                br#"{"evidence":{"kind":"floating_diagnostic","objective":0.25,"objective":0.5}}"#,
            ),
            (
                "private RawValue sentinel spoofing cover_discharged",
                br#"{"evidence":{"kind":"fixed_t0","cover_discharged":{"$serde_json::private::RawValue":"true"}}}"#,
            ),
            (
                "private Number sentinel spoofing objective",
                br#"{"evidence":{"kind":"floating_diagnostic","objective":{"$serde_json::private::Number":"0.5"}}}"#,
            ),
            (
                "inner unknown field on fixed_t0",
                br#"{"evidence":{"kind":"fixed_t0","cover_discharged":true,"extra":1}}"#,
            ),
            (
                "inner unknown field on floating_diagnostic",
                br#"{"evidence":{"kind":"floating_diagnostic","objective":0.5,"extra":1}}"#,
            ),
            (
                "inner unknown field on exact_invariant_suite",
                br#"{"evidence":{"kind":"exact_invariant_suite","suite":"isolated_wall_attainment","extra":1}}"#,
            ),
            (
                "cross-variant objective on fixed_t0",
                br#"{"evidence":{"kind":"fixed_t0","cover_discharged":true,"objective":0.5}}"#,
            ),
            (
                "cross-variant suite on fixed_t0",
                br#"{"evidence":{"kind":"fixed_t0","cover_discharged":true,"suite":"isolated_wall_attainment"}}"#,
            ),
            (
                "cross-variant cover_discharged on floating_diagnostic",
                br#"{"evidence":{"kind":"floating_diagnostic","objective":0.5,"cover_discharged":true}}"#,
            ),
            (
                "cross-variant cover_discharged on exact_invariant_suite",
                br#"{"evidence":{"kind":"exact_invariant_suite","suite":"isolated_wall_attainment","cover_discharged":true}}"#,
            ),
            (
                "non-numeric string objective",
                br#"{"evidence":{"kind":"floating_diagnostic","objective":"bad"}}"#,
            ),
            (
                "overflowing non-finite objective 1e309",
                br#"{"evidence":{"kind":"floating_diagnostic","objective":1e309}}"#,
            ),
        ];

        for &(label, payload) in malformed_payloads {
            let err = evaluate_mub6_json(payload)
                .expect_err(&format!("{label} must be refused as malformed"));
            assert!(
                matches!(err, Mub6RuntimeAdapterError::Malformed(_)),
                "{label} expected Malformed, got {err:?}"
            );
            assert_eq!(err.terminal(), CodaTerminal::Refused, "{label}");
        }

        // JSON integer objective (`1`) is a valid finite numeric floating_diagnostic -> FloatingEvidenceRefused.
        let int_objective = br#"{"evidence":{"kind":"floating_diagnostic","objective":1}}"#;
        let err = evaluate_mub6_json(int_objective)
            .expect_err("integer floating_diagnostic objective must be refused");
        assert!(
            matches!(err, Mub6RuntimeAdapterError::FloatingEvidenceRefused),
            "integer objective expected FloatingEvidenceRefused, got {err:?}"
        );
        assert_eq!(err.terminal(), CodaTerminal::Refused);
    }
}
