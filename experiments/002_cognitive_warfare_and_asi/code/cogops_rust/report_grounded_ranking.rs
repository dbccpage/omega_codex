use std::collections::{hash_map::Entry, HashMap};
use std::hash::Hash;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReportCollision {
    pub earlier: usize,
    pub later: usize,
}

/// Rank each report by its position, or return a pair of equal reports at
/// different positions. The returned map is defined on the observed reports.
pub fn rank_trace<R: Eq + Hash>(reports: &[R]) -> Result<HashMap<&R, usize>, ReportCollision> {
    let mut rank = HashMap::new();
    for (later, report) in reports.iter().enumerate() {
        match rank.entry(report) {
            Entry::Occupied(first) => {
                return Err(ReportCollision {
                    earlier: *first.get(),
                    later,
                });
            }
            Entry::Vacant(slot) => {
                slot.insert(later);
            }
        }
    }
    Ok(rank)
}

/// Check that a supplied report ranking covers the trace and rises at each step.
pub fn verify_trace_rank<R: Eq + Hash>(reports: &[R], rank: &HashMap<&R, usize>) -> bool {
    let mut previous = None;
    for report in reports {
        let Some(&current) = rank.get(report) else {
            return false;
        };
        if previous.is_some_and(|before| before >= current) {
            return false;
        }
        previous = Some(current);
    }
    true
}

/// Equal reports at strictly ordered positions refute every strict report ranking.
pub fn verify_collision<R: Eq>(reports: &[R], collision: ReportCollision) -> bool {
    collision.earlier < collision.later
        && reports
            .get(collision.later)
            .is_some_and(|later| &reports[collision.earlier] == later)
}

#[derive(Debug, Eq, PartialEq)]
pub enum ReportOrderError {
    MatrixShape,
    Ungrounded {
        pair: (usize, usize),
        representatives: (usize, usize),
    },
    Reflexive {
        state: usize,
    },
    NonTransitive {
        states: [usize; 3],
    },
}

/// A strict dominance table on the occupied image of the report map.
pub struct ReportOrder<'a, R> {
    index: HashMap<&'a R, usize>,
    table: Vec<Vec<bool>>,
}

impl<'a, R: Eq + Hash> ReportOrder<'a, R> {
    /// Factor the state table, whose row state dominates its column state.
    /// Errors give state indices witnessing failure of a required premise.
    pub fn from_state_table(
        reports: &'a [R],
        dominates: &[Vec<bool>],
    ) -> Result<Self, ReportOrderError> {
        if dominates.len() != reports.len()
            || dominates.iter().any(|row| row.len() != reports.len())
        {
            return Err(ReportOrderError::MatrixShape);
        }
        let mut index = HashMap::new();
        let mut representatives = Vec::new();
        let classes: Vec<_> = reports
            .iter()
            .enumerate()
            .map(|(state, report)| {
                *index.entry(report).or_insert_with(|| {
                    let id = representatives.len();
                    representatives.push(state);
                    id
                })
            })
            .collect();
        let table: Vec<Vec<_>> = representatives
            .iter()
            .map(|&x| representatives.iter().map(|&y| dominates[x][y]).collect())
            .collect();
        for (x, row) in dominates.iter().enumerate() {
            for (y, &edge) in row.iter().enumerate() {
                if edge != table[classes[x]][classes[y]] {
                    return Err(ReportOrderError::Ungrounded {
                        pair: (x, y),
                        representatives: (representatives[classes[x]], representatives[classes[y]]),
                    });
                }
            }
        }
        for (a, row) in table.iter().enumerate() {
            if row[a] {
                return Err(ReportOrderError::Reflexive {
                    state: representatives[a],
                });
            }
            for (b, &first) in row.iter().enumerate() {
                if first {
                    for (c, &second) in table[b].iter().enumerate() {
                        if second && !row[c] {
                            return Err(ReportOrderError::NonTransitive {
                                states: [
                                    representatives[a],
                                    representatives[b],
                                    representatives[c],
                                ],
                            });
                        }
                    }
                }
            }
        }
        Ok(Self { index, table })
    }

    /// Reports outside the occupied image have no table entry.
    pub fn dominates(&self, later: &R, earlier: &R) -> Option<bool> {
        let (&later, &earlier) = (self.index.get(later)?, self.index.get(earlier)?);
        Some(self.table[later][earlier])
    }

    pub fn report_count(&self) -> usize {
        self.index.len()
    }

    /// Return the first failed comparison, indexed by its source tick.
    /// An unknown report before this comparison can be determined returns its tick.
    pub fn first_failed_step(&self, trace: &[R]) -> Result<Option<usize>, UnknownReport> {
        let mut previous: Option<usize> = None;
        for (tick, report) in trace.iter().enumerate() {
            let &current = self.index.get(report).ok_or(UnknownReport { tick })?;
            if let Some(last) = previous {
                if !self.table[current][last] {
                    return Ok(Some(tick - 1));
                }
            }
            previous = Some(current);
        }
        Ok(None)
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct UnknownReport {
    pub tick: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HoldSyncError {
    UnknownReport { tick: usize },
    InvalidWindow { attempt: usize },
    TickOverflow,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HoldSyncRefusal {
    pub attempt: usize,
    pub decision_tick: usize,
    pub improves: bool,
    pub stable: bool,
}

impl<R: Eq + Hash> ReportOrder<'_, R> {
    /// Replay consecutive completed attempt windows after the report at tick zero.
    /// Each window starts with a candidate and contains at most `hold` additional
    /// samples. Its last sample is the decision tick. A passing candidate becomes
    /// the baseline for the next attempt. A finite trace may end before refusal.
    pub fn first_hold_sync_refusal(
        &self,
        initial: &R,
        hold: usize,
        attempts: &[&[R]],
    ) -> Result<Option<HoldSyncRefusal>, HoldSyncError> {
        let mut prior = *self
            .index
            .get(initial)
            .ok_or(HoldSyncError::UnknownReport { tick: 0 })?;
        let mut tick = 0_usize;
        for (attempt, window) in attempts.iter().enumerate() {
            let Some((candidate, samples)) = window.split_first() else {
                return Err(HoldSyncError::InvalidWindow { attempt });
            };
            if samples.len() > hold {
                return Err(HoldSyncError::InvalidWindow { attempt });
            }
            let decision_tick = tick
                .checked_add(window.len())
                .ok_or(HoldSyncError::TickOverflow)?;
            let &current = self
                .index
                .get(candidate)
                .ok_or(HoldSyncError::UnknownReport { tick: tick + 1 })?;
            let mut stable = true;
            for (offset, report) in samples.iter().enumerate() {
                if !self.index.contains_key(report) {
                    return Err(HoldSyncError::UnknownReport {
                        tick: tick + offset + 2,
                    });
                }
                stable &= report == candidate;
            }
            let improves = self.table[current][prior];
            if !improves || !stable {
                return Ok(Some(HoldSyncRefusal {
                    attempt,
                    decision_tick,
                    improves,
                    stable,
                }));
            }
            prior = current;
            tick = decision_tick;
        }
        Ok(None)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AdmissionFailure {
    Comparison,
    Budget,
    Both,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FailedAdmission {
    pub source_tick: usize,
    pub reason: AdmissionFailure,
}

#[derive(Clone, Copy, Debug)]
pub struct AdmissionStep<'a, R> {
    pub report: &'a R,
    pub remaining_budget: usize,
    pub charged: bool,
}

impl<R: Eq + Hash> ReportOrder<'_, R> {
    /// Count only transitions that improve and strictly decrease the remaining
    /// budget. Snapshots contain the report and budget at the same tick.
    /// An incomplete prefix can end before any failed transition.
    pub fn first_failed_admission(
        &self,
        snapshots: &[(&R, usize)],
    ) -> Result<Option<FailedAdmission>, UnknownReport> {
        let Some((&initial, rest)) = snapshots.split_first() else {
            return Ok(None);
        };
        self.first_failed_mixed_admission(
            initial,
            0,
            rest.iter()
                .map(|&(report, remaining_budget)| AdmissionStep {
                    report,
                    remaining_budget,
                    charged: true,
                }),
        )
    }

    /// Count strict improvements that keep the budget nonincreasing. A charged
    /// step must decrease it, while an uncharged step uses one free allowance.
    /// Each step supplies its destination report and budget.
    pub fn first_failed_mixed_admission<'a>(
        &self,
        initial: (&R, usize),
        mut free_left: usize,
        steps: impl IntoIterator<Item = AdmissionStep<'a, R>>,
    ) -> Result<Option<FailedAdmission>, UnknownReport>
    where
        R: 'a,
    {
        let (initial_report, mut prior_budget) = initial;
        let mut prior_report = *self
            .index
            .get(initial_report)
            .ok_or(UnknownReport { tick: 0 })?;
        for (source_tick, step) in steps.into_iter().enumerate() {
            let &current = self.index.get(step.report).ok_or(UnknownReport {
                tick: source_tick + 1,
            })?;
            let within = if step.charged {
                step.remaining_budget < prior_budget
            } else {
                step.remaining_budget <= prior_budget && free_left > 0
            };
            let reason = match (self.table[current][prior_report], within) {
                (false, true) => AdmissionFailure::Comparison,
                (true, false) => AdmissionFailure::Budget,
                (false, false) => AdmissionFailure::Both,
                (true, true) => {
                    if !step.charged {
                        free_left -= 1;
                    }
                    prior_report = current;
                    prior_budget = step.remaining_budget;
                    continue;
                }
            };
            return Ok(Some(FailedAdmission {
                source_tick,
                reason,
            }));
        }
        Ok(None)
    }
}
