//! Exact rational residual contractivity tracking (`DeltaPhi <= 0`) and
//! Treg autoimmune supervision (`tau = 2/5`, sample floor `N >= 3`).
//!
//! Zero floating-point arithmetic anywhere.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use crate::colours::{OpError, RefusalCode, AUTHORITY_EFFECT_NONE};
use crate::json::JsonValue;
pub use crate::ratio::{Ratio, RatioError};
use crate::sha256::sha256_hex;

/// Audit window length required before an operation can be classified `ContractiveObserved`.
pub const CONTRACTIVITY_WINDOW: usize = 3;

/// Default Treg toxicity threshold `tau = 2/5` (40%).
pub const DEFAULT_TAU_NUM: i64 = 2;
pub const DEFAULT_TAU_DEN: u64 = 5;

/// Default Treg sample floor `N >= 3`.
pub const DEFAULT_MIN_SUPPRESSIONS: u64 = 3;

/// Residual contractivity status across a bounded observation window.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ContractivityStatus {
    ContractiveObserved,
    Provisional,
    NonContractive,
}

impl ContractivityStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ContractiveObserved => "CONTRACTIVE_OBSERVED",
            Self::Provisional => "PROVISIONAL",
            Self::NonContractive => "NON_CONTRACTIVE",
        }
    }
}

/// One exact rational residual observation (`DeltaPhi = phi_after - phi_before`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidualObservation {
    pub op_id: String,
    pub phi_before: Ratio,
    pub phi_after: Ratio,
}

impl ResidualObservation {
    pub fn new(
        op_id: impl Into<String>,
        phi_before: Ratio,
        phi_after: Ratio,
    ) -> Result<Self, OpError> {
        let id = op_id.into();
        if id.trim().is_empty() {
            return Err(OpError::new(
                RefusalCode::EmptyOpId,
                "observation op_id must be non-empty",
            ));
        }
        if phi_before < Ratio::ZERO || phi_after < Ratio::ZERO {
            return Err(OpError::new(
                RefusalCode::InvalidRational,
                "residual energy Phi must be non-negative",
            ));
        }
        Ok(Self {
            op_id: id,
            phi_before,
            phi_after,
        })
    }

    pub fn delta_phi(&self) -> Result<Ratio, OpError> {
        self.phi_after.checked_sub(self.phi_before).map_err(|e| {
            OpError::new(
                RefusalCode::InvalidRational,
                format!("delta_phi overflow: {e}"),
            )
        })
    }
}

/// Exact rational residual contractivity tracker (`DeltaPhi <= 0` over 3-run audit window).
#[derive(Debug, Clone, Default)]
pub struct ResidualTracker {
    history: BTreeMap<String, Vec<ResidualObservation>>,
}

impl ResidualTracker {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn record(&mut self, obs: ResidualObservation) -> Result<Ratio, OpError> {
        let delta = obs.delta_phi()?;
        self.history.entry(obs.op_id.clone()).or_default().push(obs);
        Ok(delta)
    }

    pub fn observations(&self, op_id: &str) -> &[ResidualObservation] {
        self.history.get(op_id).map(Vec::as_slice).unwrap_or(&[])
    }

    /// Classifies an operation using its most recent `CONTRACTIVITY_WINDOW` (3) runs:
    /// - Any `DeltaPhi > 0` in the window -> `NonContractive`
    /// - Fewer than 3 runs -> `Provisional`
    /// - Full 3 runs all with `DeltaPhi <= 0` -> `ContractiveObserved`
    pub fn classify(&self, op_id: &str) -> Result<ContractivityStatus, OpError> {
        let obs = self.observations(op_id);
        if obs.is_empty() {
            return Ok(ContractivityStatus::Provisional);
        }
        let start = obs.len().saturating_sub(CONTRACTIVITY_WINDOW);
        let window = &obs[start..];
        for item in window {
            let d = item.delta_phi()?;
            if d > Ratio::ZERO {
                return Ok(ContractivityStatus::NonContractive);
            }
        }
        if window.len() < CONTRACTIVITY_WINDOW {
            return Ok(ContractivityStatus::Provisional);
        }
        Ok(ContractivityStatus::ContractiveObserved)
    }

    /// Sums exact `DeltaPhi` across a sequence of observations and verifies `total <= 0`.
    pub fn verify_composed_contractive(deltas: &[Ratio]) -> Result<Ratio, OpError> {
        let mut total = Ratio::ZERO;
        for &d in deltas {
            total = total.checked_add(d).map_err(|e| {
                OpError::new(
                    RefusalCode::InvalidRational,
                    format!("composed delta_phi overflow: {e}"),
                )
            })?;
        }
        if total > Ratio::ZERO {
            return Err(OpError::new(
                RefusalCode::NonContractive,
                format!("composed residual change {total} is strictly positive"),
            ));
        }
        Ok(total)
    }
}

/// Authority level assigned to a detector under Treg supervision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AuthorityLevel {
    BlockingGate,
    DiagnosticOnly,
}

impl AuthorityLevel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BlockingGate => "BLOCKING_GATE",
            Self::DiagnosticOnly => "DIAGNOSTIC_ONLY",
        }
    }
}

/// Checked false-positive witness with independent checker and 64-hex SHA-256 digests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedFalsePositive {
    target_operation: String,
    subject_sha256: String,
    checker_id: String,
    evidence_sha256: String,
}

fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

impl CheckedFalsePositive {
    pub fn new(
        target_operation: impl Into<String>,
        subject_sha256: impl Into<String>,
        checker_id: impl Into<String>,
        evidence_sha256: impl Into<String>,
    ) -> Result<Self, OpError> {
        let candidate = Self {
            target_operation: target_operation.into(),
            subject_sha256: subject_sha256.into(),
            checker_id: checker_id.into(),
            evidence_sha256: evidence_sha256.into(),
        };
        candidate.validate()?;
        Ok(candidate)
    }

    pub fn validate(&self) -> Result<(), OpError> {
        if self.target_operation.trim().is_empty() {
            return Err(OpError::new(
                RefusalCode::InvalidFalsePositive,
                "target_operation must be non-empty",
            ));
        }
        if self.checker_id.trim().is_empty() || self.checker_id == self.target_operation {
            return Err(OpError::new(
                RefusalCode::InvalidFalsePositive,
                format!(
                    "INDEPENDENT_CHECKER_REQUIRED: checker '{}' must be non-empty and distinct from target '{}'",
                    self.checker_id, self.target_operation
                ),
            ));
        }
        if !is_valid_sha256_hex(&self.subject_sha256) || !is_valid_sha256_hex(&self.evidence_sha256) {
            return Err(OpError::new(
                RefusalCode::InvalidFalsePositive,
                "CHECKED_EVIDENCE_REQUIRED: subject_sha256 and evidence_sha256 must be 64-char lowercase hex digests",
            ));
        }
        Ok(())
    }

    pub fn target_operation(&self) -> &str {
        &self.target_operation
    }

    pub fn subject_sha256(&self) -> &str {
        &self.subject_sha256
    }

    pub fn checker_id(&self) -> &str {
        &self.checker_id
    }

    pub fn evidence_sha256(&self) -> &str {
        &self.evidence_sha256
    }
}

/// Deterministic receipt emitted when Treg downgrades an autoimmune anti-op
/// (byte-identical canonical JSON and SHA-256 to Python `TregReceipt`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TregReceipt {
    pub treg_id: String,
    pub target_operation: String,
    pub downgraded_authority: AuthorityLevel,
    pub toxicity_index: Ratio,
    pub tau_threshold: Ratio,
    pub sample_count: u64,
    pub false_positive_count: u64,
    pub reason: String,
    pub receipt_hash: String,
    pub authority_effect: &'static str,
}

impl TregReceipt {
    pub fn build_downgrade(
        operation_name: &str,
        false_positive_count: u64,
        sample_count: u64,
        toxicity: Ratio,
        tau_threshold: Ratio,
        min_suppressions: u64,
    ) -> Self {
        let tox_str = toxicity.to_fraction_string();
        let tau_str = tau_threshold.to_fraction_string();
        let id_digest = sha256_hex(format!("{operation_name}:{tox_str}").as_bytes());
        let treg_id = format!("TREG-OP-{}", &id_digest[..12]);
        let reason = format!(
            "Operad anti-op {operation_name} toxicity {tox_str} strictly exceeds threshold {tau_str} with sample_count={sample_count} >= {min_suppressions}. Downgraded from BLOCKING_GATE to DIAGNOSTIC_ONLY."
        );
        let mut payload = BTreeMap::new();
        payload.insert(
            "authority_effect".to_string(),
            JsonValue::Str(AUTHORITY_EFFECT_NONE.to_string()),
        );
        payload.insert(
            "downgraded_authority".to_string(),
            JsonValue::Str(AuthorityLevel::DiagnosticOnly.as_str().to_string()),
        );
        payload.insert(
            "false_positive_count".to_string(),
            JsonValue::Int(false_positive_count as i64),
        );
        payload.insert("reason".to_string(), JsonValue::Str(reason.clone()));
        payload.insert(
            "sample_count".to_string(),
            JsonValue::Int(sample_count as i64),
        );
        payload.insert(
            "target_operation".to_string(),
            JsonValue::Str(operation_name.to_string()),
        );
        payload.insert("tau_threshold".to_string(), JsonValue::Str(tau_str));
        payload.insert("toxicity_index".to_string(), JsonValue::Str(tox_str));
        payload.insert("treg_id".to_string(), JsonValue::Str(treg_id.clone()));

        let canonical = JsonValue::Object(payload).to_canonical_json_ascii();
        let receipt_hash = sha256_hex(canonical.as_bytes());

        Self {
            treg_id,
            target_operation: operation_name.to_string(),
            downgraded_authority: AuthorityLevel::DiagnosticOnly,
            toxicity_index: toxicity,
            tau_threshold,
            sample_count,
            false_positive_count,
            reason,
            receipt_hash,
            authority_effect: AUTHORITY_EFFECT_NONE,
        }
    }
}

/// One suppression observation fed to `TregSupervisor`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuppressionEvent {
    pub target_operation: String,
    pub suppressed: bool,
    pub danger_confirmed: bool,
    pub false_positive: Option<CheckedFalsePositive>,
    pub learned_detector: bool,
    pub protected: bool,
}

/// Deterministic Treg supervision verdict (`AuthorityEffect: None`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TregVerdict {
    pub target_operation: String,
    pub authority_level: AuthorityLevel,
    pub downgraded: bool,
    pub downgraded_now: bool,
    pub total_suppressed: u64,
    pub false_positives: u64,
    pub toxicity: Ratio,
    pub tau_threshold: Ratio,
    pub min_suppressions: u64,
    pub receipt: Option<TregReceipt>,
    pub authority_effect: &'static str,
}

#[derive(Debug, Clone, Default)]
struct OpTregState {
    total_suppressed: u64,
    fp_subjects: BTreeSet<String>,
    learned_detector: Option<bool>,
    downgraded: bool,
}

/// Regulatory T-cell (Treg) autoimmune supervisor (`tau = 2/5`, sample floor `N >= 3`).
#[derive(Debug, Clone)]
pub struct TregSupervisor {
    pub tau_threshold: Ratio,
    pub min_suppressions: u64,
    states: BTreeMap<String, OpTregState>,
}

impl Default for TregSupervisor {
    fn default() -> Self {
        Self {
            tau_threshold: Ratio {
                num: DEFAULT_TAU_NUM,
                den: DEFAULT_TAU_DEN,
            },
            min_suppressions: DEFAULT_MIN_SUPPRESSIONS,
            states: BTreeMap::new(),
        }
    }
}

impl TregSupervisor {
    pub fn new(tau_threshold: Ratio, min_suppressions: u64) -> Result<Self, OpError> {
        if tau_threshold <= Ratio::ZERO || tau_threshold > Ratio::ONE {
            return Err(OpError::new(
                RefusalCode::InvalidRational,
                format!("tau_threshold must lie in (0, 1], got {tau_threshold}"),
            ));
        }
        if min_suppressions == 0 {
            return Err(OpError::new(
                RefusalCode::InvalidRational,
                "min_suppressions must be >= 1",
            ));
        }
        Ok(Self {
            tau_threshold,
            min_suppressions,
            states: BTreeMap::new(),
        })
    }

    /// Evaluates a direct count pair `(false_positives, total_suppressed)` against
    /// `tau_threshold` and `min_suppressions` using exact rational arithmetic.
    pub fn evaluate_counts(
        &self,
        target_operation: impl Into<String>,
        false_positives: u64,
        total_suppressed: u64,
        learned_detector: bool,
        protected: bool,
    ) -> Result<TregVerdict, OpError> {
        let target = target_operation.into();
        if protected {
            return Err(OpError::new(
                RefusalCode::ProtectedGate,
                format!("operation '{target}' is protected from Treg downgrade"),
            ));
        }
        if false_positives > total_suppressed {
            return Err(OpError::new(
                RefusalCode::InvalidRational,
                format!(
                    "false_positives ({false_positives}) cannot exceed total_suppressed ({total_suppressed})"
                ),
            ));
        }
        let toxicity = if total_suppressed == 0 {
            Ratio::ZERO
        } else {
            let fp_i64 = i64::try_from(false_positives).map_err(|_| {
                OpError::new(RefusalCode::InvalidRational, "false_positives overflow")
            })?;
            Ratio::new(fp_i64, total_suppressed).map_err(|e| {
                OpError::new(RefusalCode::InvalidRational, format!("toxicity error: {e}"))
            })?
        };
        let downgraded = learned_detector
            && total_suppressed >= self.min_suppressions
            && toxicity > self.tau_threshold;
        let authority_level = if downgraded {
            AuthorityLevel::DiagnosticOnly
        } else {
            AuthorityLevel::BlockingGate
        };
        let receipt = if downgraded {
            Some(TregReceipt::build_downgrade(
                &target,
                false_positives,
                total_suppressed,
                toxicity,
                self.tau_threshold,
                self.min_suppressions,
            ))
        } else {
            None
        };
        Ok(TregVerdict {
            target_operation: target,
            authority_level,
            downgraded,
            downgraded_now: downgraded,
            total_suppressed,
            false_positives,
            toxicity,
            tau_threshold: self.tau_threshold,
            min_suppressions: self.min_suppressions,
            receipt,
            authority_effect: AUTHORITY_EFFECT_NONE,
        })
    }

    /// Records a corroborated suppression event, deduplicating false positives by
    /// `(target_operation, subject_sha256)`, ignoring uncorroborated steps, and
    /// returning the updated `TregVerdict` (with `TregReceipt` on the transition step).
    pub fn record_event(&mut self, event: SuppressionEvent) -> Result<TregVerdict, OpError> {
        if event.target_operation.trim().is_empty() {
            return Err(OpError::new(
                RefusalCode::InvalidFalsePositive,
                "target_operation must be non-empty",
            ));
        }
        if event.protected {
            return Err(OpError::new(
                RefusalCode::ProtectedGate,
                format!(
                    "operation '{}' is protected from Treg regulation",
                    event.target_operation
                ),
            ));
        }
        if let Some(fp) = &event.false_positive {
            fp.validate()?;
            if !event.learned_detector {
                return Err(OpError::new(
                    RefusalCode::InvalidFalsePositive,
                    "LEARNED_CHECKED_DETECTOR_REQUIRED",
                ));
            }
            if fp.target_operation() != event.target_operation {
                return Err(OpError::new(
                    RefusalCode::InvalidFalsePositive,
                    "FALSE_POSITIVE_TARGET_MISMATCH",
                ));
            }
            if !event.suppressed || event.danger_confirmed {
                return Err(OpError::new(
                    RefusalCode::InvalidFalsePositive,
                    "CONTRADICTORY_FALSE_POSITIVE",
                ));
            }
        }

        if let Some(existing) = self.states.get(&event.target_operation) {
            if let Some(prev) = existing.learned_detector {
                if prev != event.learned_detector {
                    return Err(OpError::new(
                        RefusalCode::InvalidFalsePositive,
                        format!(
                            "INCONSISTENT_DETECTOR_STATUS: learned_detector={} conflicts with prior status {} for '{}'",
                            event.learned_detector, prev, event.target_operation
                        ),
                    ));
                }
            }
        }

        self.states
            .entry(event.target_operation.clone())
            .or_default()
            .learned_detector = Some(event.learned_detector);

        if !event.suppressed || (!event.danger_confirmed && event.false_positive.is_none()) {
            return self.current_verdict(&event.target_operation, false, None);
        }

        let state = self
            .states
            .entry(event.target_operation.clone())
            .or_default();

        if let Some(fp) = event.false_positive {
            if !state.fp_subjects.insert(fp.subject_sha256) {
                return self.current_verdict(&event.target_operation, false, None);
            }
            state.total_suppressed = state.total_suppressed.saturating_add(1);
        } else if event.danger_confirmed {
            state.total_suppressed = state.total_suppressed.saturating_add(1);
        }

        let fp_count = state.fp_subjects.len() as u64;
        let total = state.total_suppressed;
        let toxicity = Ratio::new(fp_count as i64, total).map_err(|e| {
            OpError::new(RefusalCode::InvalidRational, format!("toxicity error: {e}"))
        })?;

        let mut downgraded_now = false;
        let mut receipt = None;
        if state.learned_detector == Some(true)
            && total >= self.min_suppressions
            && toxicity > self.tau_threshold
            && !state.downgraded
        {
            state.downgraded = true;
            downgraded_now = true;
            receipt = Some(TregReceipt::build_downgrade(
                &event.target_operation,
                fp_count,
                total,
                toxicity,
                self.tau_threshold,
                self.min_suppressions,
            ));
        }

        self.current_verdict(&event.target_operation, downgraded_now, receipt)
    }

    fn current_verdict(
        &self,
        target_operation: &str,
        downgraded_now: bool,
        receipt: Option<TregReceipt>,
    ) -> Result<TregVerdict, OpError> {
        let state = self.states.get(target_operation).cloned().unwrap_or_default();
        let fp_count = state.fp_subjects.len() as u64;
        let total = state.total_suppressed;
        let toxicity = if total == 0 {
            Ratio::ZERO
        } else {
            Ratio::new(fp_count as i64, total).map_err(|e| {
                OpError::new(RefusalCode::InvalidRational, format!("toxicity error: {e}"))
            })?
        };
        let authority_level = if state.downgraded {
            AuthorityLevel::DiagnosticOnly
        } else {
            AuthorityLevel::BlockingGate
        };
        Ok(TregVerdict {
            target_operation: target_operation.to_string(),
            authority_level,
            downgraded: state.downgraded,
            downgraded_now,
            total_suppressed: total,
            false_positives: fp_count,
            toxicity,
            tau_threshold: self.tau_threshold,
            min_suppressions: self.min_suppressions,
            receipt,
            authority_effect: AUTHORITY_EFFECT_NONE,
        })
    }

    /// Evaluates accumulated corroborated state for `target_operation`.
    pub fn evaluate(&self, target_operation: &str) -> Result<TregVerdict, OpError> {
        self.current_verdict(target_operation, false, None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_struct_literal_malformed_false_positives_are_rejected_at_intake() {
        let mut sup = TregSupervisor::default();
        for i in 0..3 {
            let forged = CheckedFalsePositive {
                target_operation: "gate".to_string(),
                subject_sha256: format!("not-a-hash-{i}"),
                checker_id: "gate".to_string(),
                evidence_sha256: "no-evidence".to_string(),
            };
            let err = sup
                .record_event(SuppressionEvent {
                    target_operation: "gate".to_string(),
                    suppressed: true,
                    danger_confirmed: false,
                    false_positive: Some(forged),
                    learned_detector: true,
                    protected: false,
                })
                .unwrap_err();
            assert_eq!(err.code, RefusalCode::InvalidFalsePositive);
        }

        let verdict = sup.evaluate("gate").unwrap();
        assert_eq!(verdict.authority_level, AuthorityLevel::BlockingGate);
        assert_eq!(verdict.total_suppressed, 0);
        assert_eq!(verdict.false_positives, 0);
        assert!(!verdict.downgraded);
    }
}
