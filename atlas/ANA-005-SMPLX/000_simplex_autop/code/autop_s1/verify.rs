//! Independent of the parity planner: enumerate vertex labels and compare each edge.
use crate::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verification {
    AnswerChecked,
    ResidualChecked,
    NoAcceptedEvidence,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError(pub &'static str);
impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
impl std::error::Error for VerifyError {}

fn require(ok: bool, reason: &'static str) -> Result<(), VerifyError> {
    if ok {
        Ok(())
    } else {
        Err(VerifyError(reason))
    }
}

fn direct_minimum(outer: [bool; 4], chord: bool, editable: u8) -> Option<(u32, u8)> {
    let bits = [outer[0], outer[1], outer[2], outer[3], chord];
    (0u8..16)
        .map(|labels| {
            EDGES.iter().enumerate().fold(0u8, |mask, (e, &(a, b))| {
                let mismatch = bits[e] != (((labels >> a) ^ (labels >> b)) & 1 == 1);
                mask | (u8::from(mismatch) << e)
            })
        })
        .filter(|edit| edit & !editable == 0)
        .map(|edit| (edit.count_ones(), edit))
        .min()
}

/// Rechecking the same evidence is idempotent; this does not commit a state change.
/// Live origin is supplied by authority. A saved digest cannot replace that authority.
pub fn verify(
    program: &Program,
    request_id: u64,
    record: &Record,
    authority: &impl ObservationAuthority,
) -> Result<Verification, VerifyError> {
    let p = &record.payload;
    require(p.schema == RECEIPT_SCHEMA, "receipt schema")?;
    require(
        p.binding == program.binding(request_id),
        "source/contract/version/request binding",
    )?;
    require(
        Record::seal(p.clone()).sha256 == record.sha256,
        "receipt digest",
    )?;
    let minima = [false, true].map(|b| direct_minimum(program.outer(), b, program.editable()));
    let missing = u8::from(minima[0].is_none()) | (u8::from(minima[1].is_none()) << 1);
    let expected_offer = program
        .offers()
        .iter()
        .copied()
        .filter(|o| o.instrument != Instrument::OuterParity)
        .min_by_key(|o| (o.price, o.instrument));

    if let Outcome::Unresolved { reason } = &p.outcome {
        require(
            p.selected.is_none()
                && p.reading.is_none()
                && p.work
                    == Work {
                        planner_candidates: 64,
                        ..Work::default()
                    },
            "residual work/evidence",
        )?;
        match reason {
            UnresolvedReason::UnrepairableCompletions { completion_mask } => require(
                missing != 0 && missing == *completion_mask,
                "infeasible completion claim",
            )?,
            UnresolvedReason::MissingSeparatingInstrument => require(
                missing == 0 && expected_offer.is_none(),
                "missing instrument claim",
            )?,
        }
        return Ok(Verification::ResidualChecked);
    }
    require(missing == 0, "execution outside both-feasible domain")?;
    require(
        expected_offer.is_some() && p.selected == expected_offer,
        "instrument selection/price",
    )?;
    let offer = expected_offer.unwrap();
    if p.reading.is_none() {
        require(
            p.work
                == Work {
                    planner_candidates: 64,
                    ..Work::default()
                },
            "unread work",
        )?;
        match p.outcome {
            Outcome::Stopped {
                reason: StopReason::ReadBudget,
            } => require(offer.price > program.budget(), "read budget claim")?,
            Outcome::Refused { .. } => require(offer.price <= program.budget(), "refusal stage")?,
            _ => return Err(VerifyError("answer without admitted reading")),
        }
        // Refusal labels are not a proof of external transport history.
        return Ok(Verification::NoAcceptedEvidence);
    }
    require(offer.price <= program.budget(), "read exceeded budget")?;
    let reading = p.reading.as_ref().unwrap();
    require(
        reading.request
            == ReadRequest {
                binding: p.binding.clone(),
                offer,
            },
        "reading binding",
    )?;
    require(
        authority.evidence_is_issued(reading),
        "reading not issued by observation authority",
    )?;
    let chord = match offer.instrument {
        Instrument::Chord => reading.value,
        Instrument::LeftFace => reading.value ^ program.outer()[0] ^ program.outer()[1],
        Instrument::RightFace => reading.value ^ program.outer()[2] ^ program.outer()[3],
        Instrument::OuterParity => return Err(VerifyError("nonseparating reading")),
    };
    let (cost, edit) =
        minima[usize::from(chord)].ok_or(VerifyError("unrepairable decoded state"))?;
    let mut work = Work {
        planner_candidates: 96,
        read_count: 1,
        read_price_spent: offer.price,
        edit_price_reserved: 0,
    };
    let total = offer.price.checked_add(u64::from(cost));
    match &p.outcome {
        Outcome::Checked { certificate } => {
            require(total.is_some_and(|n| n <= program.budget()), "total budget")?;
            require(
                certificate.edit_mask == edit && certificate.minimum_flips == cost,
                "minimum permitted edit",
            )?;
            require(certificate.vertex_labels < 16, "vertex label width")?;
            let bits = [
                program.outer()[0],
                program.outer()[1],
                program.outer()[2],
                program.outer()[3],
                chord,
            ];
            for (e, &(a, b)) in EDGES.iter().enumerate() {
                let desired = bits[e] ^ ((edit >> e) & 1 == 1);
                require(
                    desired
                        == (((certificate.vertex_labels >> a) ^ (certificate.vertex_labels >> b))
                            & 1
                            == 1),
                    "vertex certificate",
                )?;
            }
            work.edit_price_reserved = u64::from(cost);
            require(p.work == work, "answer accounting")?;
            Ok(Verification::AnswerChecked)
        }
        Outcome::Stopped { reason } => {
            require(p.work == work, "stopped accounting")?;
            match reason {
                StopReason::CostOverflow => require(total.is_none(), "overflow claim")?,
                StopReason::EditBudget => require(
                    total.is_some_and(|n| n > program.budget()),
                    "edit budget claim",
                )?,
                StopReason::ReadBudget => return Err(VerifyError("read already issued")),
            }
            Ok(Verification::NoAcceptedEvidence)
        }
        _ => Err(VerifyError("unexpected outcome after reading")),
    }
}
