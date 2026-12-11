//! Woland checker over the v2 action-set owner. The request is host-supplied and trusted;
//! only the certificate comes from the candidate. AuthorityEffect: None.
//!
//! The request is host-supplied. A checker verdict is not authority. `ACCEPTED` enables
//! Act VII to report `CHECK_PASSED` (`authorization.rs:473` on anomalon `604da6b3`; the
//! plan cited `:446` at `10089f17d`), never a mandate.
use crate::checker_ports::{CandidateCheckRequest, CandidateCheckerPort};
use crate::evidence::{sha256_ref, CandidateCheck, CandidateCheckInput, CheckerVerdict};
use crate::stage::ports::Refusal;
use omega_wdp::action_observation::{self, Certificate, Request};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const CHECKER_ID: &str = "omega_wdp.action_observation.v2";

const OWNER_SOURCE: &[u8] = include_bytes!("../../omega_wdp/src/action_observation.rs");

pub struct ActionObservationChecker {
    request: Request,
}

impl ActionObservationChecker {
    pub fn new(request: Request) -> Self {
        Self { request }
    }
}

fn owner_source_sha256() -> String {
    format!("{:x}", Sha256::digest(OWNER_SOURCE))
}

fn receipt_bytes(value: &Value) -> Result<Vec<u8>, Refusal> {
    serde_json::to_vec(value).map_err(|error| Refusal::new("CHECKER_RECEIPT", error.to_string()))
}

fn finish(
    request: &CandidateCheckRequest<'_>,
    verdict: CheckerVerdict,
    receipt: Vec<u8>,
    reason: &str,
) -> Result<CandidateCheck, Refusal> {
    let measured = verdict != CheckerVerdict::NotMeasured;
    CandidateCheck::new(CandidateCheckInput {
        verdict,
        candidate_id: request.candidate_id.into(),
        candidate_content_sha256: sha256_ref(request.candidate_bytes),
        checker_id: CHECKER_ID.into(),
        checker_receipt_sha256: measured.then(|| sha256_ref(&receipt)),
        checker_receipt_bytes: if measured { receipt } else { Vec::new() },
        reason: reason.into(),
    })
}

fn status_receipt(request: &Request, certificate: &Certificate) -> Value {
    json!({
        "authority_effect": "None",
        "certificate_sha256": action_observation::digest(certificate),
        "checker_id": CHECKER_ID,
        "owner_source_sha256": owner_source_sha256(),
        "request_sha256": action_observation::digest(request),
        "status": certificate.status,
    })
}

impl CandidateCheckerPort for ActionObservationChecker {
    /// Unparseable certificate (incl. any float) -> REJECTED, receipt {"refusal":"CERTIFICATE_UNPARSEABLE"}.
    /// verify Err(code) -> REJECTED, receipt {"refusal": code}.
    /// verified + certified_actionable -> ACCEPTED; verified + impossible_witness_family -> REJECTED;
    /// verified + unresolved_budget -> NOT_MEASURED, reason "ACTION_OBSERVATION_UNRESOLVED_BUDGET".
    /// Receipt (canonical JSON): authority_effect, certificate_sha256, checker_id, owner_source_sha256,
    /// request_sha256, status. owner_source_sha256 = sha256 of include_bytes!("../../omega_wdp/src/action_observation.rs").
    fn check_candidate(
        &mut self,
        request: &CandidateCheckRequest<'_>,
    ) -> Result<CandidateCheck, Refusal> {
        let certificate = match serde_json::from_slice::<Certificate>(request.candidate_bytes) {
            Ok(certificate) => certificate,
            Err(_) => {
                let receipt = receipt_bytes(&json!({"refusal": "CERTIFICATE_UNPARSEABLE"}))?;
                return finish(
                    request,
                    CheckerVerdict::Rejected,
                    receipt,
                    "CERTIFICATE_UNPARSEABLE",
                );
            }
        };
        if let Err(code) = action_observation::verify(&self.request, &certificate) {
            let receipt = receipt_bytes(&json!({"refusal": &code}))?;
            return finish(request, CheckerVerdict::Rejected, receipt, &code);
        }
        match certificate.status.as_str() {
            "certified_actionable" => {
                let receipt = receipt_bytes(&status_receipt(&self.request, &certificate))?;
                finish(request, CheckerVerdict::Accepted, receipt, "certified_actionable")
            }
            "impossible_witness_family" => {
                let receipt = receipt_bytes(&status_receipt(&self.request, &certificate))?;
                finish(
                    request,
                    CheckerVerdict::Rejected,
                    receipt,
                    "impossible_witness_family",
                )
            }
            "unresolved_budget" => finish(
                request,
                CheckerVerdict::NotMeasured,
                Vec::new(),
                "ACTION_OBSERVATION_UNRESOLVED_BUDGET",
            ),
            _ => {
                let receipt = receipt_bytes(&json!({"refusal": "CERTIFICATE_STATUS_UNEXPECTED"}))?;
                finish(
                    request,
                    CheckerVerdict::Rejected,
                    receipt,
                    "CERTIFICATE_STATUS_UNEXPECTED",
                )
            }
        }
    }
}
