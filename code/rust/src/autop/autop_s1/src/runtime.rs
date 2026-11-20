use crate::kernel::complete;
use crate::*;
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObservationError {
    ContextMismatch,
    OfferNotAdmitted,
    ReplayedRequest,
    Unavailable,
    InvalidReading,
}

/// Trust boundary: evidence_is_issued must validate origin/value, not just a digest.
/// This interface assumes truthful, non-mutating instruments. S1's implementation is a fixture.
pub trait ObservationAuthority {
    fn observe(&mut self, request: &ReadRequest) -> Result<Reading, ObservationError>;
    fn evidence_is_issued(&self, reading: &Reading) -> bool;
}

/// Hidden state is private and has no getter. The compiler/planner receives only Program.
/// This is in-process encapsulation, not isolation from hostile native code.
pub struct FixtureAuthority {
    program: Program,
    chord: bool,
    issued: BTreeMap<u64, Reading>,
}
impl FixtureAuthority {
    pub fn new(program: &Program, chord: bool) -> Self {
        Self {
            program: program.clone(),
            chord,
            issued: BTreeMap::new(),
        }
    }
    pub fn issued_count(&self) -> usize {
        self.issued.len()
    }
}
impl ObservationAuthority for FixtureAuthority {
    fn observe(&mut self, request: &ReadRequest) -> Result<Reading, ObservationError> {
        if request.binding != self.program.binding(request.binding.request_id) {
            return Err(ObservationError::ContextMismatch);
        }
        if !self.program.offers().contains(&request.offer) {
            return Err(ObservationError::OfferNotAdmitted);
        }
        if self.issued.contains_key(&request.binding.request_id) {
            return Err(ObservationError::ReplayedRequest);
        }
        let reading = Reading {
            request: request.clone(),
            value: request
                .offer
                .instrument
                .read(self.program.outer(), self.chord),
        };
        self.issued
            .insert(request.binding.request_id, reading.clone());
        Ok(reading)
    }
    fn evidence_is_issued(&self, reading: &Reading) -> bool {
        self.issued.get(&reading.request.binding.request_id) == Some(reading)
    }
}

fn finish(mut payload: Payload, outcome: Outcome) -> Record {
    payload.outcome = outcome;
    Record::seal(payload)
}

pub fn execute(
    program: &Program,
    request_id: u64,
    authority: &mut impl ObservationAuthority,
) -> Record {
    let mut payload = Payload {
        schema: RECEIPT_SCHEMA.into(),
        binding: program.binding(request_id),
        selected: None,
        reading: None,
        outcome: Outcome::Stopped {
            reason: StopReason::ReadBudget,
        },
        work: Work::default(),
    };
    let mut unrepairable = 0u8;
    for chord in [false, true] {
        payload.work.planner_candidates += 32;
        if minimum_edit(complete(program.outer(), chord), program.editable()).is_none() {
            unrepairable |= 1 << u8::from(chord);
        }
    }
    if unrepairable != 0 {
        return finish(
            payload,
            Outcome::Unresolved {
                reason: UnresolvedReason::UnrepairableCompletions {
                    completion_mask: unrepairable,
                },
            },
        );
    }
    let selected = program
        .offers()
        .iter()
        .copied()
        .filter(|offer| {
            offer.instrument.read(program.outer(), false)
                != offer.instrument.read(program.outer(), true)
        })
        .min_by_key(|offer| (offer.price, offer.instrument));
    let Some(offer) = selected else {
        return finish(
            payload,
            Outcome::Unresolved {
                reason: UnresolvedReason::MissingSeparatingInstrument,
            },
        );
    };
    payload.selected = Some(offer);
    if offer.price > program.budget() {
        return finish(
            payload,
            Outcome::Stopped {
                reason: StopReason::ReadBudget,
            },
        );
    }
    let request = ReadRequest {
        binding: payload.binding.clone(),
        offer,
    };
    let reading = match authority.observe(&request) {
        Ok(reading) if reading.request == request && authority.evidence_is_issued(&reading) => {
            reading
        }
        Ok(_) => {
            return finish(
                payload,
                Outcome::Refused {
                    reason: ObservationError::InvalidReading,
                },
            )
        }
        Err(reason) => return finish(payload, Outcome::Refused { reason }),
    };
    payload.work.read_count = 1;
    payload.work.read_price_spent = offer.price;
    let chord = offer
        .instrument
        .decode(program.outer(), reading.value)
        .expect("separating instrument");
    payload.reading = Some(reading);
    payload.work.planner_candidates += 32;
    let certificate = minimum_edit(complete(program.outer(), chord), program.editable())
        .expect("preflight checked both completions");
    let Some(total) = offer
        .price
        .checked_add(u64::from(certificate.minimum_flips))
    else {
        return finish(
            payload,
            Outcome::Stopped {
                reason: StopReason::CostOverflow,
            },
        );
    };
    if total > program.budget() {
        return finish(
            payload,
            Outcome::Stopped {
                reason: StopReason::EditBudget,
            },
        );
    }
    payload.work.edit_price_reserved = u64::from(certificate.minimum_flips);
    finish(payload, Outcome::Checked { certificate })
}
