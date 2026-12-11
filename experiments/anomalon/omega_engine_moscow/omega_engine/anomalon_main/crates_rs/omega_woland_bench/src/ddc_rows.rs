//! DDC rows for one bench attempt: C (model reads the carrier), E or M (host
//! solves or refuses), T (host terminalizes). AuthorityEffect: None.
use crate::BenchError;
use omega_types::ddc_op::DdcOp;
use omega_wdp::ddc::{compute_ddc_row_hash, DdcStepRowV1};

#[derive(Debug, Clone, Default)]
pub struct DdcEmitter {
    rows: Vec<DdcStepRowV1>,
}

impl DdcEmitter {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn emit(
        &mut self,
        op: DdcOp,
        actor: &str,
        before: &str,
        after: &str,
        witness: &str,
        refusal: Option<&str>,
    ) -> &DdcStepRowV1 {
        let seq = self.rows.len() as u64;
        let prev = self.rows.last().map(|r| r.step_hash.clone());
        let letter = op.letter();
        let step_hash = compute_ddc_row_hash(seq, letter, actor, before, after, witness, refusal, prev.as_deref());
        self.rows.push(DdcStepRowV1 {
            seq,
            letter: letter.to_string(),
            actor: actor.to_string(),
            before_state: before.to_string(),
            after_state: after.to_string(),
            witness: witness.to_string(),
            refusal_reason: refusal.map(str::to_string),
            prev_step_hash: prev,
            step_hash,
            authority_effect: "None".to_string(),
        });
        &self.rows[self.rows.len() - 1]
    }

    pub fn rows(&self) -> &[DdcStepRowV1] {
        &self.rows
    }

    pub fn letters(&self) -> String {
        self.rows.iter().map(|r| r.letter.as_str()).collect()
    }
}

/// Recompute every row hash and link; refuse the first that differs.
pub fn verify_rows(rows: &[DdcStepRowV1]) -> Result<(), BenchError> {
    let mut prev: Option<&str> = None;
    for (i, row) in rows.iter().enumerate() {
        let want = compute_ddc_row_hash(
            i as u64,
            &row.letter,
            &row.actor,
            &row.before_state,
            &row.after_state,
            &row.witness,
            row.refusal_reason.as_deref(),
            prev,
        );
        if row.seq != i as u64 || row.prev_step_hash.as_deref() != prev || row.step_hash != want {
            return Err(BenchError::new("DDC_ROW_INVALID", format!("row {i} does not recompute")));
        }
        if row.authority_effect != "None" {
            return Err(BenchError::new("DDC_ROW_INVALID", format!("row {i} claims authority")));
        }
        prev = Some(&row.step_hash);
    }
    Ok(())
}
