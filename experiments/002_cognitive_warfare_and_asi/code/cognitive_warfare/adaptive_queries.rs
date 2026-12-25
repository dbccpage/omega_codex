use crate::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QueryError {
    InvalidTable,
    NegativeTolerance,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Plan {
    Answer(BigInt),
    Ask {
        query: usize,
        no: Box<Plan>,
        yes: Box<Plan>,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub struct QuerySolution {
    pub depth: usize,
    pub plan: Plan,
}

/// Two world indices whose permitted observations agree and whose values
/// cannot share a valid answer at the supplied tolerance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct QueryObstruction {
    pub lower: usize,
    pub upper: usize,
}

/// Return a permanent obstruction in the fixed-world query model, if one exists.
/// Each entry in `allowed` enables or disables the corresponding query.
pub fn query_obstruction(
    values: &[BigInt],
    queries: &[Vec<bool>],
    twice_tolerance: &BigInt,
    allowed: &[bool],
) -> Result<Option<QueryObstruction>, QueryError> {
    validate_table(values, queries, twice_tolerance)?;
    if allowed.len() != queries.len() {
        return Err(QueryError::InvalidTable);
    }
    Ok(find_obstruction(values, queries, twice_tolerance, |q| {
        allowed[q]
    }))
}

impl QueryObstruction {
    /// Replay the pair against the supplied table and permissions.
    pub fn verify(
        &self,
        values: &[BigInt],
        queries: &[Vec<bool>],
        twice_tolerance: &BigInt,
        allowed: &[bool],
    ) -> Result<bool, QueryError> {
        validate_table(values, queries, twice_tolerance)?;
        if allowed.len() != queries.len() {
            return Err(QueryError::InvalidTable);
        }
        let (Some(low), Some(high)) = (values.get(self.lower), values.get(self.upper)) else {
            return Ok(false);
        };
        Ok(high - low > *twice_tolerance
            && agrees_on_allowed_queries(queries, self.lower, self.upper, |q| allowed[q]))
    }
}

fn find_obstruction(
    values: &[BigInt],
    queries: &[Vec<bool>],
    twice_tolerance: &BigInt,
    allowed: impl Fn(usize) -> bool,
) -> Option<QueryObstruction> {
    for (first, a) in values.iter().enumerate() {
        for (second, b) in values.iter().enumerate().skip(first + 1) {
            let (lower, upper) = if a <= b {
                (first, second)
            } else {
                (second, first)
            };
            if (a - b).magnitude() > twice_tolerance.magnitude()
                && agrees_on_allowed_queries(queries, first, second, &allowed)
            {
                return Some(QueryObstruction { lower, upper });
            }
        }
    }
    None
}

fn agrees_on_allowed_queries(
    queries: &[Vec<bool>],
    first: usize,
    second: usize,
    allowed: impl Fn(usize) -> bool,
) -> bool {
    queries
        .iter()
        .enumerate()
        .all(|(q, row)| !allowed(q) || row[first] == row[second])
}

/// Error enclosure in common nonnegative integer units, valid through the horizon.
/// At tick t the supplied observable error bound is initial + growth * t.
pub struct CorrectionWindow<'a> {
    pub initial: &'a BigInt,
    pub growth: &'a BigInt,
    pub margin: &'a BigInt,
    pub horizon: usize,
}

pub(crate) struct NegativeEnclosure;

impl CorrectionWindow<'_> {
    pub(crate) fn last_tick(&self) -> Result<Option<usize>, NegativeEnclosure> {
        if [self.initial, self.growth, self.margin]
            .iter()
            .any(|n| **n < BigInt::ZERO)
        {
            return Err(NegativeEnclosure);
        }
        if self.initial >= self.margin {
            return Ok(None);
        }
        let last = if *self.growth == BigInt::ZERO {
            self.horizon
        } else {
            let last = (self.margin - self.initial - 1_u8) / self.growth;
            if last >= self.horizon.into() {
                self.horizon
            } else {
                usize::try_from(last).expect("nonnegative last tick below the horizon")
            }
        };
        Ok(Some(last))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CorrectionPlanError {
    Query(QueryError),
    NegativeEnclosure,
}

#[derive(Debug, Eq, PartialEq)]
pub enum CorrectionPlan {
    MarginExhaustedAtStart,
    NoPlanWithinWindow {
        last_tick: usize,
    },
    Feasible {
        last_tick: usize,
        completion_tick: usize,
        plan: Plan,
    },
}

#[derive(Clone, Copy)]
struct Choice {
    cost: usize,
    query: Option<usize>,
}

struct Search<'a> {
    values: &'a [BigInt],
    queries: Vec<usize>,
    durations: &'a [Option<usize>],
    deadline: usize,
    twice_tolerance: &'a BigInt,
    choices: Vec<Option<Option<Choice>>>,
}

impl Search<'_> {
    fn extrema(&self, states: usize) -> (&BigInt, &BigInt) {
        let first = &self.values[states.trailing_zeros() as usize];
        let (mut low, mut high) = (first, first);
        for (index, value) in self.values.iter().enumerate() {
            if states & (1 << index) != 0 {
                low = low.min(value);
                high = high.max(value);
            }
        }
        (low, high)
    }

    fn solve(&mut self, states: usize) -> Option<Choice> {
        if let Some(cached) = self.choices[states] {
            return cached;
        }
        let (low, high) = self.extrema(states);
        let best = if high - low <= *self.twice_tolerance {
            Some(Choice {
                cost: 0,
                query: None,
            })
        } else {
            let mut best = None;
            for query in 0..self.queries.len() {
                let Some(duration) = self.durations[query] else {
                    continue;
                };
                let yes = states & self.queries[query];
                let no = states ^ yes;
                if no == 0 || yes == 0 {
                    continue;
                }
                if let (Some(no_plan), Some(yes_plan)) = (self.solve(no), self.solve(yes)) {
                    let Some(cost) = duration.checked_add(no_plan.cost.max(yes_plan.cost)) else {
                        continue;
                    };
                    if cost <= self.deadline
                        && best.is_none_or(|previous: Choice| cost < previous.cost)
                    {
                        best = Some(Choice {
                            cost,
                            query: Some(query),
                        });
                    }
                }
            }
            best
        };
        self.choices[states] = Some(best);
        best
    }

    fn plan(&self, states: usize, choice: Choice) -> Plan {
        if let Some(query) = choice.query {
            let yes = states & self.queries[query];
            let no = states ^ yes;
            // A chosen query has a recorded solution for both nonempty branches.
            Plan::Ask {
                query,
                no: Box::new(self.plan(no, self.choices[no].flatten().unwrap())),
                yes: Box::new(self.plan(yes, self.choices[yes].flatten().unwrap())),
            }
        } else {
            let (low, high) = self.extrema(states);
            Plan::Answer(low + high)
        }
    }
}

/// Find a minimum worst-case-depth plan for 1–12 worlds and up to 16 binary queries.
/// Tolerance and leaf predictions are given in doubled units. A valid table
/// yields `None` if no plan can solve the declared task.
pub fn optimal_queries(
    values: &[BigInt],
    queries: &[Vec<bool>],
    twice_tolerance: &BigInt,
) -> Result<Option<QuerySolution>, QueryError> {
    validate_table(values, queries, twice_tolerance)?;
    let durations = [Some(1); 16];
    Ok(
        optimize(values, queries, twice_tolerance, &durations, usize::MAX)
            .map(|(depth, plan)| QuerySolution { depth, plan }),
    )
}

/// Minimize worst-case elapsed query time within the supplied enclosure.
/// A duration of None forbids the query. Time starts at zero.
pub fn optimal_correction_plan(
    values: &[BigInt],
    queries: &[Vec<bool>],
    twice_tolerance: &BigInt,
    durations: &[Option<usize>],
    window: CorrectionWindow<'_>,
) -> Result<CorrectionPlan, CorrectionPlanError> {
    validate_table(values, queries, twice_tolerance).map_err(CorrectionPlanError::Query)?;
    if durations.len() != queries.len() {
        return Err(CorrectionPlanError::Query(QueryError::InvalidTable));
    }
    let Some(last_tick) = window
        .last_tick()
        .map_err(|_| CorrectionPlanError::NegativeEnclosure)?
    else {
        return Ok(CorrectionPlan::MarginExhaustedAtStart);
    };
    Ok(
        match optimize(values, queries, twice_tolerance, durations, last_tick) {
            Some((completion_tick, plan)) => CorrectionPlan::Feasible {
                last_tick,
                completion_tick,
                plan,
            },
            None => CorrectionPlan::NoPlanWithinWindow { last_tick },
        },
    )
}

fn validate_table(
    values: &[BigInt],
    queries: &[Vec<bool>],
    twice_tolerance: &BigInt,
) -> Result<(), QueryError> {
    if values.is_empty()
        || values.len() > 12
        || queries.len() > 16
        || queries.iter().any(|row| row.len() != values.len())
    {
        return Err(QueryError::InvalidTable);
    }
    if *twice_tolerance < BigInt::ZERO {
        return Err(QueryError::NegativeTolerance);
    }
    Ok(())
}

fn optimize(
    values: &[BigInt],
    queries: &[Vec<bool>],
    twice_tolerance: &BigInt,
    durations: &[Option<usize>],
    deadline: usize,
) -> Option<(usize, Plan)> {
    if find_obstruction(values, queries, twice_tolerance, |q| durations[q].is_some()).is_some() {
        return None;
    }
    let size = 1 << values.len();
    let mut search = Search {
        values,
        queries: queries
            .iter()
            .map(|row| {
                row.iter().enumerate().fold(0, |mask, (index, &answer)| {
                    mask | (usize::from(answer) << index)
                })
            })
            .collect(),
        twice_tolerance,
        durations,
        deadline,
        choices: vec![None; size],
    };
    let all = size - 1;
    search
        .solve(all)
        .map(|choice| (choice.cost, search.plan(all, choice)))
}
