
use crate::genesis_passage::{replay, PassageEvent, PassageState};
use crate::genesis_questions::GluingRequest;
use engine_category_theory::finite_continuation::{
    ContinuationError, DistinguishingWord, PartialDynamics,
};
use engine_category_theory::finite_moore::MooreQuotient;
use engine_category_theory::finite_question_family::{
    factor_tables, FiniteQuestionFamily, QuestionFamilyError,
};
use engine_category_theory::finite_report_descent::DescentFiber;
use engine_category_theory::finite_report_query::ReportQueryDecision;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PassageQuestion {
    OccurrenceCount,
    HasToken(usize),
    Retained(usize, usize),
    Protected(usize, usize),
    ObservationDeclared,
    Separated(usize, usize),
    Obstructed(usize, usize),
    Budget,
    Licensed,
    RefusalRecorded(usize, usize),
    Halted,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PassageAnswer {
    Bool(bool),
    Count(usize),
    Undeclared,
}

impl PassageQuestion {
    pub fn answer(&self, s: &PassageState) -> PassageAnswer {
        use PassageAnswer::*;
        match self {
            Self::OccurrenceCount => Count(s.occ.len()),
            Self::HasToken(t) => Bool(s.occ.contains(t)),
            Self::Retained(i, j) => Bool(s.wit.contains(&(*i, *j))),
            Self::Protected(i, j) => Bool(s.prot.contains(&(*i, *j))),
            Self::ObservationDeclared => Bool(s.obs.is_some()),
            Self::Separated(i, j) => s.obs.as_ref().map_or(Undeclared, |cols| {
                Bool(crate::genesis_passage::separated(cols, *i, *j))
            }),
            Self::Obstructed(i, j) => Bool(s.obstructed(*i, *j)),
            Self::Budget => Count(s.budget),
            Self::Licensed => Bool(s.licensed),
            Self::Halted => Bool(s.halted),
            Self::RefusalRecorded(i, j) => Bool(s.refusals.contains(&(*i, *j))),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CarrierLimits {
    pub max_states: usize,
    pub max_transitions: usize,
    pub max_history_events: usize,
    pub max_state_cells: usize,
    pub max_refinement_cells: usize,
}

impl Default for CarrierLimits {
    fn default() -> Self {
        Self {
            max_states: 256,
            max_transitions: 16_384,
            max_history_events: 512,
            max_state_cells: 4096,
            max_refinement_cells: 20_000_000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CarrierRequest {
    pub seeds: Vec<Vec<PassageEvent>>,
    pub alphabet: Vec<PassageEvent>,
    pub questions: Vec<PassageQuestion>,
    pub limits: CarrierLimits,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CarrierError {
    InvalidGrammar,
    ResourceLimit,
    OutsideCarrier,
    CertificateMismatch,
    Dynamics(ContinuationError),
    Family(QuestionFamilyError),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CarrierCertificate {
    pub source: CarrierRequest,
    pub states: Vec<PassageState>,
    pub histories: Vec<Vec<PassageEvent>>,
    pub seed_states: Vec<usize>,
    pub transitions: Vec<Vec<Option<usize>>>,
    pub answers: Vec<Vec<PassageAnswer>>,
    pub refinement: MooreQuotient,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PassageCarrier {
    certificate: CarrierCertificate,
    family: FiniteQuestionFamily<PassageAnswer>,
    dynamics: PartialDynamics,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PassageDistinction {
    pub source: CarrierRequest,
    pub witness: DistinguishingWord,
    pub left_history: Vec<PassageEvent>,
    pub right_history: Vec<PassageEvent>,
    pub suffix: Vec<PassageEvent>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PassageGluing {
    pub source: CarrierRequest,
    pub histories: Vec<Vec<PassageEvent>>,
    pub request: GluingRequest,
    pub fiber: DescentFiber,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SequentialComposition {
    pub source: CarrierRequest,
    pub words: Vec<Vec<usize>>,
    pub right_reports: Vec<usize>,
    pub decision: ReportQueryDecision<usize, (usize, usize), Option<usize>>,
}

impl PassageCarrier {
    pub fn build(request: &CarrierRequest) -> Result<Self, CarrierError> {
        let l = request.limits;
        if request.seeds.is_empty()
            || request.alphabet.iter().collect::<BTreeSet<_>>().len() != request.alphabet.len()
        {
            return Err(CarrierError::InvalidGrammar);
        }
        if request.seeds.len() > l.max_states || request.questions.len() > 64
            || request.alphabet.len() > 64 || request.alphabet.iter().any(|e|
                matches!(e, PassageEvent::AddCol(c) | PassageEvent::RefineCol(c,_) if c.len() > l.max_state_cells)) {
            return Err(CarrierError::ResourceLimit);
        }
        let mut states = Vec::new();
        let mut histories = Vec::new();
        let mut ids = BTreeMap::new();
        let mut seed_states = Vec::new();
        for history in &request.seeds {
            let state = replay(history, l.max_history_events, l.max_state_cells)
                .map_err(|_| CarrierError::ResourceLimit)?;
            let next = states.len();
            let id = *ids.entry(state.clone()).or_insert_with(|| {
                states.push(state);
                histories.push(history.clone());
                next
            });
            seed_states.push(id);
        }
        if states.len() > l.max_states {
            return Err(CarrierError::ResourceLimit);
        }
        let mut transitions = Vec::new();
        let mut cursor = 0;
        while cursor < states.len() {
            if (cursor + 1)
                .checked_mul(request.alphabet.len())
                .is_none_or(|n| n > l.max_transitions)
            {
                return Err(CarrierError::ResourceLimit);
            }
            let mut row = Vec::new();
            for event in &request.alphabet {
                if !states[cursor].enabled(event) {
                    row.push(None);
                    continue;
                }
                let next = states[cursor].step(event);
                if !next.within_cells(l.max_state_cells) {
                    return Err(CarrierError::ResourceLimit);
                }
                let id = if let Some(&id) = ids.get(&next) {
                    id
                } else {
                    if states.len() >= l.max_states
                        || histories[cursor].len() >= l.max_history_events
                    {
                        return Err(CarrierError::ResourceLimit);
                    }
                    let id = states.len();
                    let mut path = histories[cursor].clone();
                    path.push(event.clone());
                    histories.push(path);
                    states.push(next.clone());
                    ids.insert(next, id);
                    id
                };
                row.push(Some(id));
            }
            transitions.push(row);
            cursor += 1;
        }
        let n = states
            .len()
            .checked_add(1)
            .ok_or(CarrierError::ResourceLimit)?;
        if n.checked_mul(n)
            .and_then(|m| m.checked_mul(request.alphabet.len() + request.questions.len() + 1))
            .is_none_or(|m| m > l.max_refinement_cells)
        {
            return Err(CarrierError::ResourceLimit);
        }
        let answers = states
            .iter()
            .map(|s| request.questions.iter().map(|q| q.answer(s)).collect())
            .collect();
        let family = FiniteQuestionFamily::new(request.questions.len(), answers)
            .map_err(CarrierError::Family)?;
        let dynamics = PartialDynamics::new(
            family.quotient().class_of,
            transitions.clone(),
            request.alphabet.len(),
        )
        .map_err(CarrierError::Dynamics)?;
        let certificate = CarrierCertificate {
            source: request.clone(),
            states,
            histories,
            seed_states,
            transitions,
            answers: family.answers().to_vec(),
            refinement: dynamics.quotient(),
        };
        Ok(Self {
            certificate,
            family,
            dynamics,
        })
    }

    pub fn certificate(&self) -> &CarrierCertificate {
        &self.certificate
    }
    pub fn dynamics(&self) -> &PartialDynamics {
        &self.dynamics
    }
    pub fn verify(request: &CarrierRequest, c: &CarrierCertificate) -> Result<(), CarrierError> {
        if Self::build(request)?.certificate != *c {
            return Err(CarrierError::CertificateMismatch);
        }
        Ok(())
    }

    pub fn distinguish(
        &self,
        left: usize,
        right: usize,
        max_pairs: usize,
    ) -> Result<Option<PassageDistinction>, CarrierError> {
        self.dynamics
            .distinguish(left, right, max_pairs)
            .map_err(CarrierError::Dynamics)
            .map(|c| {
                c.map(|w| PassageDistinction {
                    source: self.certificate.source.clone(),
                    left_history: self.certificate.histories[left].clone(),
                    right_history: self.certificate.histories[right].clone(),
                    suffix: w
                        .word
                        .iter()
                        .map(|&a| self.certificate.source.alphabet[a].clone())
                        .collect(),
                    witness: w,
                })
            })
    }

    pub fn verify_distinction(&self, c: &PassageDistinction) -> Result<(), CarrierError> {
        self.dynamics
            .verify_distinction(&c.witness)
            .map_err(CarrierError::Dynamics)?;
        if c.source != self.certificate.source
            || c.left_history != self.certificate.histories[c.witness.left]
            || c.right_history != self.certificate.histories[c.witness.right]
            || c.suffix
                != c.witness
                    .word
                    .iter()
                    .map(|&a| self.certificate.source.alphabet[a].clone())
                    .collect::<Vec<_>>()
        {
            return Err(CarrierError::CertificateMismatch);
        }
        Ok(())
    }

    pub fn compose(
        &self,
        words: &[Vec<usize>],
        right_reports: &[usize],
        max_cells: usize,
    ) -> Result<SequentialComposition, CarrierError> {
        let n = self.certificate.states.len();
        if words.len() != right_reports.len() {
            return Err(CarrierError::InvalidGrammar);
        }
        let work = words.iter().try_fold(0usize, |n, w| {
            n.checked_add(w.len()).and_then(|n| n.checked_add(1))
        });
        if work
            .and_then(|m| m.checked_mul(n))
            .is_none_or(|m| m > max_cells)
        {
            return Err(CarrierError::ResourceLimit);
        }
        let classes = &self.certificate.refinement.state_to_block;
        let mut reports = Vec::new();
        let mut outputs = Vec::new();
        for left in 0..n {
            for (i, word) in words.iter().enumerate() {
                reports.push((classes[left], right_reports[i]));
                outputs.push(
                    self.dynamics
                        .run(left, word)
                        .map_err(CarrierError::Dynamics)?
                        .map(|s| classes[s]),
                );
            }
        }
        let decision = factor_tables(&reports, &outputs)
            .map_err(CarrierError::Family)?
            .decide();
        Ok(SequentialComposition {
            source: self.certificate.source.clone(),
            words: words.to_vec(),
            right_reports: right_reports.to_vec(),
            decision,
        })
    }

    pub fn verify_composition(
        &self,
        words: &[Vec<usize>],
        reports: &[usize],
        max_cells: usize,
        c: &SequentialComposition,
    ) -> Result<(), CarrierError> {
        if *c != self.compose(words, reports, max_cells)? {
            return Err(CarrierError::CertificateMismatch);
        }
        Ok(())
    }

    pub fn glue(
        &self,
        histories: &[Vec<PassageEvent>],
        request: &GluingRequest,
    ) -> Result<PassageGluing, CarrierError> {
        let l = self.certificate.source.limits;
        if histories.len() > l.max_states {
            return Err(CarrierError::ResourceLimit);
        }
        if histories.iter().collect::<BTreeSet<_>>().len() != histories.len() {
            return Err(CarrierError::InvalidGrammar);
        }
        let c = request.cover.len();
        if c.checked_mul(c)
            .and_then(|m| {
                c.checked_mul(histories.len())
                    .and_then(|n| n.checked_add(m))
            })
            .is_none_or(|m| m > request.work_limit)
        {
            return Err(CarrierError::ResourceLimit);
        }
        let mut answers = Vec::new();
        for h in histories {
            let s = replay(h, l.max_history_events, l.max_state_cells)
                .map_err(|_| CarrierError::ResourceLimit)?;
            let i = self
                .certificate
                .states
                .iter()
                .position(|state| *state == s)
                .ok_or(CarrierError::OutsideCarrier)?;
            answers.push(self.family.answers()[i].clone());
        }
        let family = FiniteQuestionFamily::new(self.family.question_count(), answers)
            .map_err(CarrierError::Family)?;
        let site = family
            .report_site(&request.contexts, request.work_limit)
            .map_err(CarrierError::Family)?;
        let fiber = site
            .presheaf()
            .descent_fiber(request.target, &request.cover, &request.locals)
            .map_err(|e| CarrierError::Family(QuestionFamilyError::Descent(e)))?;
        Ok(PassageGluing {
            source: self.certificate.source.clone(),
            histories: histories.to_vec(),
            request: request.clone(),
            fiber,
        })
    }

    pub fn verify_gluing(
        &self,
        histories: &[Vec<PassageEvent>],
        request: &GluingRequest,
        c: &PassageGluing,
    ) -> Result<(), CarrierError> {
        if *c != self.glue(histories, request)? {
            return Err(CarrierError::CertificateMismatch);
        }
        Ok(())
    }
}
