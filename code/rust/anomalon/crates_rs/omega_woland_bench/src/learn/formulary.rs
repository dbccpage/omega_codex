//! The bench formulary under admission rule A. AuthorityEffect: None.
use super::mine::CandidateItem;
use crate::arms::OperandText;
use crate::manifest::ADMISSION_RULE_A_SHA256;
use crate::BenchError;
use omega_epistemic_immune_system::anti_skill::AntiSkillStatus;
use omega_epistemic_immune_system::formulary::{AdmissionReceiptV1, Formulary};

pub const ADMISSION_ISSUER: &str = "bench-admission-rule-A";

pub struct BenchFormulary {
    inner: Formulary,
    admitted: Vec<OperandText>,
    rule_digest: Option<String>,
}

impl Default for BenchFormulary {
    fn default() -> Self {
        Self::new()
    }
}

impl BenchFormulary {
    /// The shipped formulary: admission opens only when Jeremy pins the rule digest.
    pub fn new() -> Self {
        Self { inner: Formulary::new(), admitted: Vec::new(), rule_digest: ADMISSION_RULE_A_SHA256.map(str::to_string) }
    }

    /// Test-only: a formulary whose rule digest is supplied by the test.
    #[cfg(feature = "bench-test-rule")]
    pub fn with_rule_digest_for_test(digest: &str) -> Self {
        Self { inner: Formulary::new(), admitted: Vec::new(), rule_digest: Some(digest.to_string()) }
    }

    /// Admit a screened, reproduced candidate under rule A. `rule_sha256` is
    /// the digest of the rule bytes frozen into the manifest.
    pub fn admit_rule_a(
        &mut self,
        item: &CandidateItem,
        rule_sha256: Option<&str>,
        issuer: &str,
        epoch: u64,
    ) -> Result<AdmissionReceiptV1, BenchError> {
        let signed = self.rule_digest.as_deref();
        if signed.is_none() || signed != rule_sha256 {
            return Err(BenchError::new("RULE_A_UNSIGNED", "rule A digest is not pinned, or differs from the frozen rule"));
        }
        if issuer == item.producer {
            return Err(BenchError::new("ISSUER_IS_PRODUCER", issuer.to_string()));
        }
        if item.spec.status != AntiSkillStatus::Candidate {
            return Err(BenchError::new("SCREEN_NOT_SURVIVED", item.spec.id.clone()));
        }
        if !item.reproduced {
            return Err(BenchError::new("NOT_REPRODUCED", item.spec.id.clone()));
        }
        if self.admitted.iter().any(|o| o.id == item.operand.id) {
            return Err(BenchError::new("ALREADY_ADMITTED", item.operand.id.clone()));
        }
        self.inner
            .register_candidate(item.spec.clone())
            .map_err(|e| BenchError::new("FORMULARY_REFUSED", e))?;
        let digest = format!("sha256:{}", rule_sha256.unwrap_or_default());
        let receipt = self
            .inner
            .admit_with_receipt(&item.spec.id, issuer, epoch, &digest)
            .map_err(|e| BenchError::new("FORMULARY_REFUSED", e))?;
        self.admitted.push(item.operand.clone());
        Ok(receipt)
    }

    /// Admitted operands, oldest first.
    pub fn admitted(&self) -> &[OperandText] {
        &self.admitted
    }

    pub fn select_operands(&self, text: &str, max: usize, max_tokens: usize) -> Vec<OperandText> {
        select_from(&self.admitted, text, max, max_tokens)
    }
}

/// Operands whose cue matches the instance text, oldest first, at most `max`
/// of them and at most `max_tokens` (bytes / 4, rounded up) in total.
pub fn select_from(operands: &[OperandText], text: &str, max: usize, max_tokens: usize) -> Vec<OperandText> {
    let mut out = Vec::new();
    let mut tokens = 0usize;
    for op in operands {
        if out.len() >= max {
            break;
        }
        let Ok(re) = regex::Regex::new(&op.cue_pattern) else { continue };
        if !re.is_match(text) {
            continue;
        }
        let cost = op.text.len().div_ceil(4);
        if tokens + cost > max_tokens {
            continue;
        }
        tokens += cost;
        out.push(op.clone());
    }
    out
}
